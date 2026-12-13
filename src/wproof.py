# wproof.py -- Pure `Prop` (Mitchell-Bénabou Internal Logic) Proof Checker for Wombat4
#
# Strictly verifies Wombat4 proofs in the internal logic of the Elementary Topos:
#   - Propositions: `⊤`, `⊥`, `=%` (including chained `a =% b =% c`), `Neq%`,
#     `Not%`, `And%`, `Or%`, `Implies%`, `Iff%`, `∀%`, `∃%`, `∃!%`, `Unique%`.
#   - Proof rules: `@⊤`, `@(a =% b)` (reflexivity modulo beta, projection,
#     `{% apply fn %}` unfolding, and Prop proof irrelevance), `.sym`, `.trans`,
#     `.bothSides`, `.subst`, `and%`, `.left`, `.right`, `toOr`, `.elim`,
#     `toImplies%`, `.given`, `contradict` (ex falso), `toForAll%`, `.at`,
#     `toExists%`, `.pickOne`, `.pickIt`, subset `.witness`/`.from`, and
#     embedding `(A <=>> B).injective(s)`.
#   - Tracks every `$TBS` hole explicitly in `ProofReport.holes` while rejecting
#     any genuine logical mismatch with a detailed `ProofError`.

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

import wast as A


# ---------------------------------------------------------------------------
# Errors & Reports
# ---------------------------------------------------------------------------

class ProofError(Exception):
    """Raised when a proof step fails logical verification."""

    def __init__(self, message: str, node: Optional[A.AstNode] = None) -> None:
        loc = ""
        if node is not None and node.filename is not None and node.start_line is not None:
            loc = f"{node.filename}:{node.start_line}: "
        super().__init__(f"{loc}{message}")
        self.raw_message = message
        self.node = node


@dataclass(frozen=True)
class ProofHole:
    theorem: str
    expected: str
    location: str


@dataclass(frozen=True)
class VerifiedTheorem:
    name: str
    proposition: str
    complete: bool  # True iff 0 `$TBS` holes were used inside this theorem


@dataclass
class ProofReport:
    theorems: List[VerifiedTheorem] = field(default_factory=list)
    holes: List[ProofHole] = field(default_factory=list)
    errors: List[ProofError] = field(default_factory=list)

    @property
    def ok(self) -> bool:
        return len(self.errors) == 0

    @property
    def complete(self) -> bool:
        return self.ok and len(self.holes) == 0


# ---------------------------------------------------------------------------
# Symbolic Term Language (`PTerm`) & Proposition Language (`PFormula`)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class PTerm:
    def display(self) -> str:
        return repr(self)

    def __str__(self) -> str:
        return self.display()


@dataclass(frozen=True)
class PVar(PTerm):
    name: str

    def display(self) -> str:
        return self.name


@dataclass(frozen=True)
class PConst(PTerm):
    raw: str

    def display(self) -> str:
        return self.raw


@dataclass(frozen=True)
class PTuple(PTerm):
    items: Tuple[PTerm, ...]

    def display(self) -> str:
        if not self.items:
            return "()"
        return "(" + ", ".join(x.display() for x in self.items) + ")"


@dataclass(frozen=True)
class PApp(PTerm):
    fn: PTerm
    arg: PTerm

    def display(self) -> str:
        return f"{self.fn.display()}({self.arg.display()})"


@dataclass(frozen=True)
class PField(PTerm):
    obj: PTerm
    name: str

    def display(self) -> str:
        return f"{self.obj.display()}.{self.name}"


@dataclass(frozen=True)
class PLam(PTerm):
    params: Tuple[str, ...]
    body: Any  # PTerm or PFormula

    def display(self) -> str:
        ps = ", ".join(self.params)
        return f"(\\{ps} => {self.body})"


@dataclass(frozen=True)
class PStructVal(PTerm):
    struct_type: Optional[PTerm]
    fields: Tuple[Tuple[str, PTerm], ...]

    def get_field(self, name: str) -> Optional[PTerm]:
        for k, v in self.fields:
            if k == name:
                return v
        return None

    def display(self) -> str:
        inner = "; ".join(f"{k}={v.display()}" for k, v in self.fields)
        t = self.struct_type.display() if self.struct_type else ""
        return f"@<{t} : {inner}>"


@dataclass(frozen=True)
class PSubsetType(PTerm):
    base: PTerm
    pred: PTerm  # PLam or PVar

    def display(self) -> str:
        return f"({self.base.display()} // {self.pred.display()})"


@dataclass(frozen=True)
class PArrowType(PTerm):
    dom: PTerm
    cod: PTerm
    kind: str

    def display(self) -> str:
        return f"({self.dom.display()} {self.kind} {self.cod.display()})"


@dataclass(frozen=True)
class PPickIt(PTerm):
    source: PTerm

    def display(self) -> str:
        return f"{self.source.display()}.pickIt"


# --- Propositions (`PFormula`) ---

@dataclass(frozen=True)
class PFormula:
    def display(self) -> str:
        return repr(self)

    def __str__(self) -> str:
        return self.display()


@dataclass(frozen=True)
class PTop(PFormula):
    def display(self) -> str:
        return "⊤"


@dataclass(frozen=True)
class PBottom(PFormula):
    def display(self) -> str:
        return "⊥"


@dataclass(frozen=True)
class PEq(PFormula):
    lhs: PTerm
    rhs: PTerm

    def display(self) -> str:
        return f"({self.lhs.display()} =% {self.rhs.display()})"


@dataclass(frozen=True)
class PNot(PFormula):
    inner: PFormula

    def display(self) -> str:
        return f"Not%({self.inner.display()})"


@dataclass(frozen=True)
class PAnd(PFormula):
    left: PFormula
    right: PFormula

    def display(self) -> str:
        return f"({self.left.display()} And% {self.right.display()})"


@dataclass(frozen=True)
class POr(PFormula):
    left: PFormula
    right: PFormula

    def display(self) -> str:
        return f"({self.left.display()} Or% {self.right.display()})"


@dataclass(frozen=True)
class PImplies(PFormula):
    ant: PFormula
    cons: PFormula

    def display(self) -> str:
        return f"({self.ant.display()} Implies% {self.cons.display()})"


@dataclass(frozen=True)
class PIff(PFormula):
    left: PFormula
    right: PFormula

    def display(self) -> str:
        return f"({self.left.display()} Iff% {self.right.display()})"


@dataclass(frozen=True)
class PForall(PFormula):
    binders: Tuple[Tuple[str, PTerm], ...]
    body: PFormula

    def display(self) -> str:
        bs = " * ".join(f"{t.display()}`{n}" for n, t in self.binders)
        return f"∀%{{{bs} : {self.body.display()}}}"


@dataclass(frozen=True)
class PExists(PFormula):
    binders: Tuple[Tuple[str, PTerm], ...]
    body: PFormula

    def display(self) -> str:
        bs = " * ".join(f"{t.display()}`{n}" for n, t in self.binders)
        return f"∃%{{{bs} : {self.body.display()}}}"


@dataclass(frozen=True)
class PExistsUnique(PFormula):
    binders: Tuple[Tuple[str, PTerm], ...]
    body: PFormula

    def display(self) -> str:
        bs = " * ".join(f"{t.display()}`{n}" for n, t in self.binders)
        return f"∃!%{{{bs} : {self.body.display()}}}"


@dataclass(frozen=True)
class PAlways(PFormula):
    """TLA+ `□% P` / `Always%(P)`."""
    inner: PFormula

    def display(self) -> str:
        return f"□%({self.inner.display()})"


@dataclass(frozen=True)
class PEventually(PFormula):
    """TLA+ `◇% P` / `Eventually%(P)`."""
    inner: PFormula

    def display(self) -> str:
        return f"◇%({self.inner.display()})"


@dataclass(frozen=True)
class PEventuallyAlways(PFormula):
    """TLA+ `◇□% P` / `EventuallyAlways%(P)`."""
    inner: PFormula

    def display(self) -> str:
        return f"◇□%({self.inner.display()})"


@dataclass(frozen=True)
class PAlwaysEventually(PFormula):
    """TLA+ `□◇% P` / `AlwaysEventually%(P)`."""
    inner: PFormula

    def display(self) -> str:
        return f"□◇%({self.inner.display()})"


@dataclass(frozen=True)
class PLeadsTo(PFormula):
    """TLA+ `P ↝% Q` / `LeadsTo%(P, Q)`."""
    left: PFormula
    right: PFormula

    def display(self) -> str:
        return f"({self.left.display()} ↝% {self.right.display()})"


@dataclass(frozen=True)
class PUntil(PFormula):
    """TLA+ `P Until% Q` / `P WeakUntil% Q`."""
    left: PFormula
    right: PFormula
    weak: bool = False

    def display(self) -> str:
        op = "WeakUntil%" if self.weak else "Until%"
        return f"({self.left.display()} {op} {self.right.display()})"


@dataclass(frozen=True)
class PStepStutter(PFormula):
    """TLA+ stuttering step `[A]_v` (`A Or% (v' =% v)`)."""
    action: PTerm
    vars: PTerm

    def display(self) -> str:
        return f"[{self.action.display()}]_{self.vars.display()}"


@dataclass(frozen=True)
class PStepStrict(PFormula):
    """TLA+ non-stuttering step `⟨A⟩_v` (`A And% (v' ≠% v)`)."""
    action: PTerm
    vars: PTerm

    def display(self) -> str:
        return f"⟨{self.action.display()}⟩_{self.vars.display()}"


@dataclass(frozen=True)
class PFairness(PFormula):
    """TLA+ fairness `WF%(v, A)` / `SF%(v, A)`."""
    kind: str  # "WF%" or "SF%"
    vars: PTerm
    action: PTerm

    def display(self) -> str:
        return f"{self.kind}({self.vars.display()}, {self.action.display()})"


@dataclass(frozen=True)
class PAtomProp(PFormula):
    term: PTerm

    def display(self) -> str:
        return self.term.display()


@dataclass(frozen=True)
class PUnknownProp(PFormula):
    """Sentinel for unannotated opaque `Prop` terms (e.g. non-Prop value computations)."""
    label: str = "Prop"

    def display(self) -> str:
        return self.label


# ---------------------------------------------------------------------------
# AST Operator Identifiers
# ---------------------------------------------------------------------------

OP_SPECIFY_TYPE = '{(48)[":," repeating0 prepend]() [":"] (47)}'
OP_PRODUCT = '{(80)["*" repeating1 prepend](80)}'
OP_COMMA = '{(40)["," repeating1 prepend](40)}'
OP_SUBSET = '{(90)["//"](91)}'
OP_AT = '{["@"](95)}'
OP_AND_PROP = '{(55)["And%"](55)}'
OP_AND_PROOF = '{(55)["and%"](55)}'
OP_OR_PROP = '{(54)["Or%"](54)}'
OP_IMPLIES = '{(52)["Implies%"](51)}'
OP_IFF = '{(51)["Iff%"](51)}'
OP_FORALL = '{["∀%"](95)}'
OP_EXISTS = '{["∃%"](95)}'
OP_EXISTS_UNIQUE = '{["∃!%"](95)}'
OP_CMP_PROP = '{(60)["<%"|"<=%"|">%"|">=%"|"=%"|"≠%" repeating1 prepend](60)}'
OP_TOP = '{["⊤"]}'
OP_BOTTOM = '{["⊥"]}'
OP_PIPE = '{(30)["|"](29)}'
OP_ALWAYS = '{["□%"](95)}'
OP_EVENTUALLY = '{["◇%"](95)}'
OP_EVENTUALLY_ALWAYS = '{["◇□%"](95)}'
OP_ALWAYS_EVENTUALLY = '{["□◇%"](95)}'
OP_LEADS_TO = '{(51)["↝%"](50)}'
OP_UNTIL = '{(53)["Until%"](52)}'
OP_WEAK_UNTIL = '{(53)["WeakUntil%"](52)}'
OP_STEP_STUTTER = '{["["] () ["]_"](95)}'
OP_STEP_STRICT = '{["⟨"] () ["⟩_"](95)}'

TLA_PROOF_COMBINATORS: Set[str] = {
    "tlaInv1",
    "tlaAlwaysElim",
    "tlaAlwaysIdemp",
    "tlaAlwaysMono",
    "tlaAlwaysAnd",
    "tlaEventuallyIntro",
    "tlaAlwaysToEventually",
    "tlaAlwaysToEventuallyAlways",
    "tlaEventuallyAlwaysToAlwaysEventually",
    "tlaAlwaysEventuallyToEventually",
    "tlaLeadsToFromImplies",
    "tlaLeadsToTrans",
    "tlaLeadsToDisj",
    "tlaStutterRefine",
}

ARROW_OP_MAP: Dict[str, str] = {
    '{(70)["=>"](69)}': "=>",
    '{(70)["=>>"](69)}': "=>>",
    '{(70)["<=>>"](69)}': "<=>>",
    '{(70)["<<=>>"](69)}': "<<=>>",
    '{(70)["~>"](69)}': "~>",
    '{(70)["~>>"](69)}': "~>>",
}


def _op_id(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstIdentifier):
        return node.funct().identifier
    return None


def _is_op(node: A.AstNode, op: str) -> bool:
    return _op_id(node) == op


def _flatten_tuple_ast(node: A.AstNode) -> List[A.AstNode]:
    if _is_op(node, OP_COMMA) and isinstance(node, A.AstCall):
        p = node.param()
        return list(p.members) if isinstance(p, A.AstTuple) else [p]
    if isinstance(node, A.AstTuple):
        return list(node.members)
    return [node]


# ---------------------------------------------------------------------------
# Substitution, Alpha-Equivalence, Beta-Reduction & Normalization
# ---------------------------------------------------------------------------

def subst_term(t: PTerm, env: Dict[str, PTerm]) -> PTerm:
    if not env:
        return t
    if isinstance(t, PVar):
        return env.get(t.name, t)
    if isinstance(t, PConst):
        return t
    if isinstance(t, PTuple):
        return PTuple(tuple(subst_term(x, env) for x in t.items))
    if isinstance(t, PApp):
        return PApp(subst_term(t.fn, env), subst_term(t.arg, env))
    if isinstance(t, PField):
        return PField(subst_term(t.obj, env), t.name)
    if isinstance(t, PLam):
        inner = {k: v for k, v in env.items() if k not in t.params}
        if isinstance(t.body, PFormula):
            return PLam(t.params, subst_formula(t.body, inner))
        return PLam(t.params, subst_term(t.body, inner))
    if isinstance(t, PStructVal):
        st = subst_term(t.struct_type, env) if t.struct_type else None
        return PStructVal(st, tuple((k, subst_term(v, env)) for k, v in t.fields))
    if isinstance(t, PSubsetType):
        return PSubsetType(subst_term(t.base, env), subst_term(t.pred, env))
    if isinstance(t, PArrowType):
        return PArrowType(subst_term(t.dom, env), subst_term(t.cod, env), t.kind)
    if isinstance(t, PPickIt):
        return PPickIt(subst_term(t.source, env))
    return t


def _free_vars_term(t: PTerm) -> Set[str]:
    if isinstance(t, PVar):
        return {t.name}
    if isinstance(t, PConst):
        return set()
    if isinstance(t, PTuple):
        out: Set[str] = set()
        for x in t.items:
            out |= _free_vars_term(x)
        return out
    if isinstance(t, PApp):
        return _free_vars_term(t.fn) | _free_vars_term(t.arg)
    if isinstance(t, PField):
        return _free_vars_term(t.obj)
    if isinstance(t, PLam):
        fv = _free_vars_formula(t.body) if isinstance(t.body, PFormula) else _free_vars_term(t.body)
        return fv - set(t.params)
    if isinstance(t, PStructVal):
        out2 = _free_vars_term(t.struct_type) if t.struct_type else set()
        for _, v in t.fields:
            out2 |= _free_vars_term(v)
        return out2
    if isinstance(t, PSubsetType):
        return _free_vars_term(t.base) | _free_vars_term(t.pred)
    if isinstance(t, PArrowType):
        return _free_vars_term(t.dom) | _free_vars_term(t.cod)
    if isinstance(t, PPickIt):
        return _free_vars_term(t.source)
    return set()


def _free_vars_formula(f: PFormula) -> Set[str]:
    if isinstance(f, (PTop, PBottom, PUnknownProp)):
        return set()
    if isinstance(f, PEq):
        return _free_vars_term(f.lhs) | _free_vars_term(f.rhs)
    if isinstance(f, PNot):
        return _free_vars_formula(f.inner)
    if isinstance(f, (PAnd, POr, PIff)):
        return _free_vars_formula(f.left) | _free_vars_formula(f.right)
    if isinstance(f, PImplies):
        return _free_vars_formula(f.ant) | _free_vars_formula(f.cons)
    if isinstance(f, (PForall, PExists, PExistsUnique)):
        bound = {n for n, _ in f.binders}
        out = _free_vars_formula(f.body) - bound
        for _, bt in f.binders:
            out |= _free_vars_term(bt)
        return out
    if isinstance(f, (PAlways, PEventually, PEventuallyAlways, PAlwaysEventually)):
        return _free_vars_formula(f.inner)
    if isinstance(f, (PLeadsTo, PUntil)):
        return _free_vars_formula(f.left) | _free_vars_formula(f.right)
    if isinstance(f, (PStepStutter, PStepStrict, PFairness)):
        return _free_vars_term(f.action) | _free_vars_term(f.vars)
    if isinstance(f, PAtomProp):
        return _free_vars_term(f.term)
    return set()


_CA_COUNTER = 0


def subst_formula(f: PFormula, env: Dict[str, PTerm]) -> PFormula:
    global _CA_COUNTER
    if not env:
        return f
    if isinstance(f, (PTop, PBottom, PUnknownProp)):
        return f
    if isinstance(f, PEq):
        return PEq(subst_term(f.lhs, env), subst_term(f.rhs, env))
    if isinstance(f, PNot):
        return PNot(subst_formula(f.inner, env))
    if isinstance(f, PAnd):
        return PAnd(subst_formula(f.left, env), subst_formula(f.right, env))
    if isinstance(f, POr):
        return POr(subst_formula(f.left, env), subst_formula(f.right, env))
    if isinstance(f, PImplies):
        return PImplies(subst_formula(f.ant, env), subst_formula(f.cons, env))
    if isinstance(f, PIff):
        return PIff(subst_formula(f.left, env), subst_formula(f.right, env))
    if isinstance(f, (PForall, PExists, PExistsUnique)):
        bound = {n for n, _ in f.binders}
        inner = {k: v for k, v in env.items() if k not in bound}
        # Capture-avoiding alpha-renaming when any binder collides with free vars in `inner`'s RHS!
        rhs_fvs: Set[str] = set()
        for v in inner.values():
            rhs_fvs |= _free_vars_term(v)
        new_binders = []
        rename_sub: Dict[str, PTerm] = {}
        for n, bt in f.binders:
            nbt = subst_term(bt, env)
            if n in rhs_fvs:
                _CA_COUNTER += 1
                fresh_n = f"{n}$ca{_CA_COUNTER}"
                rename_sub[n] = PVar(fresh_n)
                new_binders.append((fresh_n, nbt))
            else:
                new_binders.append((n, nbt))
        body = subst_formula(f.body, rename_sub) if rename_sub else f.body
        return type(f)(tuple(new_binders), subst_formula(body, inner))
    if isinstance(f, (PAlways, PEventually, PEventuallyAlways, PAlwaysEventually)):
        return type(f)(subst_formula(f.inner, env))
    if isinstance(f, PLeadsTo):
        return PLeadsTo(subst_formula(f.left, env), subst_formula(f.right, env))
    if isinstance(f, PUntil):
        return PUntil(subst_formula(f.left, env), subst_formula(f.right, env), weak=f.weak)
    if isinstance(f, PStepStutter):
        return PStepStutter(subst_term(f.action, env), subst_term(f.vars, env))
    if isinstance(f, PStepStrict):
        return PStepStrict(subst_term(f.action, env), subst_term(f.vars, env))
    if isinstance(f, PFairness):
        return PFairness(f.kind, subst_term(f.vars, env), subst_term(f.action, env))
    if isinstance(f, PAtomProp):
        return PAtomProp(subst_term(f.term, env))
    return f


def _unpack_args(arg: PTerm, n: int) -> List[PTerm]:
    if n == 1:
        return [arg]
    if isinstance(arg, PTuple) and len(arg.items) == n:
        return list(arg.items)
    return [arg]


def apply_term_beta(fn: PTerm, arg: PTerm) -> PTerm:
    """Apply `fn` to `arg`, beta-reducing `PLam` when `fn` is a lambda."""
    if isinstance(fn, PLam) and isinstance(fn.body, PTerm):
        vals = _unpack_args(arg, len(fn.params))
        if len(vals) == len(fn.params):
            return subst_term(fn.body, dict(zip(fn.params, vals)))
    return PApp(fn, arg)


def apply_pred_beta(pred: PTerm, arg: PTerm) -> PFormula:
    """Apply a predicate term (`PLam` returning `PFormula`, or symbolic `PVar`) to `arg`."""
    if isinstance(pred, PLam) and isinstance(pred.body, PFormula):
        vals = _unpack_args(arg, len(pred.params))
        if len(vals) == len(pred.params):
            return subst_formula(pred.body, dict(zip(pred.params, vals)))
    return PAtomProp(PApp(pred, arg))


# ---------------------------------------------------------------------------
# Structure Schema & Proof Context
# ---------------------------------------------------------------------------

@dataclass
class StructSchema:
    name: str
    params: Tuple[str, ...]
    parent: Optional[Tuple[str, Tuple[PTerm, ...]]]
    # field_name -> (field_type_ast_or_term, is_prop_field)
    fields: List[Tuple[str, A.AstNode, bool]]


class ProofContext:
    """Lexical proof context tracking term definitions, predicates, hypotheses, and structure schemas."""

    def __init__(self, parent: Optional[ProofContext] = None) -> None:
        self.parent = parent
        self.term_defs: Dict[str, PTerm] = {}          # Transparent term aliases (`zero = Nat.zero`, `P = { ... }`)
        self.formula_defs: Dict[str, PFormula] = {}    # Transparent formula aliases (`Spec = Init And% □%[Next]_v`)
        self.var_types: Dict[str, PTerm] = {}          # Value types (`x : Nat`, `ns1 : NatSpec`)
        self.hyps: Dict[str, PFormula] = {}            # Proof hypotheses (`ih : P(k)`, `addZeroLeft : ∀%...`)
        self.struct_schemas: Dict[str, StructSchema] = {}
        self.subset_defs: Dict[str, PSubsetType] = {}  # `Qok = Qrel // QokPred`
        self.rewrite_rules: List[Tuple[str, Any]] = [] # Definitional unfolding rules (e.g. `Nat.addNat`)
        self.known_eqs: List[Tuple[PTerm, PTerm]] = [] # Proven equalities in local scope (for `@(other =% theIso)`)

    def child(self) -> ProofContext:
        return ProofContext(parent=self)

    def lookup_term_def(self, name: str) -> Optional[PTerm]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.term_defs:
                return cur.term_defs[name]
            cur = cur.parent
        return None

    def lookup_formula_def(self, name: str) -> Optional[PFormula]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.formula_defs:
                return cur.formula_defs[name]
            cur = cur.parent
        return None

    def lookup_var_type(self, name: str) -> Optional[PTerm]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.var_types:
                return cur.var_types[name]
            cur = cur.parent
        return None

    def lookup_hyp(self, name: str) -> Optional[PFormula]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.hyps:
                return cur.hyps[name]
            cur = cur.parent
        return None

    def lookup_schema(self, name: str) -> Optional[StructSchema]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.struct_schemas:
                return cur.struct_schemas[name]
            cur = cur.parent
        return None

    def lookup_subset(self, name: str) -> Optional[PSubsetType]:
        cur: Optional[ProofContext] = self
        while cur is not None:
            if name in cur.subset_defs:
                return cur.subset_defs[name]
            cur = cur.parent
        return None

    def all_known_eqs(self) -> List[Tuple[PTerm, PTerm]]:
        out: List[Tuple[PTerm, PTerm]] = []
        cur: Optional[ProofContext] = self
        while cur is not None:
            out.extend(cur.known_eqs)
            cur = cur.parent
        return out

    def record_hyp(self, name: str, formula: PFormula) -> None:
        self.hyps[name] = formula
        if isinstance(formula, PEq):
            self.known_eqs.append((formula.lhs, formula.rhs))


# ---------------------------------------------------------------------------
# Normalization & Structural / Alpha Equivalence
# ---------------------------------------------------------------------------

def normalize_term(t: PTerm, ctx: ProofContext, unfold_defs: bool = True, depth: int = 0) -> PTerm:
    """Normalize a term via alias unfolding, structure projection, beta-reduction, and Nat.addNat equations."""
    if depth > 24:
        return t

    if isinstance(t, PVar):
        if unfold_defs:
            d = ctx.lookup_term_def(t.name)
            if d is not None and d != t:
                return normalize_term(d, ctx, unfold_defs=True, depth=depth + 1)
        return t

    if isinstance(t, PTuple):
        return PTuple(tuple(normalize_term(x, ctx, unfold_defs, depth + 1) for x in t.items))

    if isinstance(t, PField):
        obj = normalize_term(t.obj, ctx, unfold_defs, depth + 1)
        # Project field from concrete `@< S : f = v; ... >`
        if isinstance(obj, PStructVal):
            fv = obj.get_field(t.name)
            if fv is not None:
                return normalize_term(fv, ctx, unfold_defs, depth + 1)
        return PField(obj, t.name)

    if isinstance(t, PApp):
        fn = normalize_term(t.fn, ctx, unfold_defs, depth + 1)
        arg = normalize_term(t.arg, ctx, unfold_defs, depth + 1)
        # Beta-reduce lambda application
        if isinstance(fn, PLam) and isinstance(fn.body, PTerm):
            red = apply_term_beta(fn, arg)
            if red != PApp(fn, arg):
                return normalize_term(red, ctx, unfold_defs, depth + 1)
        # `(A <<=>> B).to(f)` or `(A <=>> B).to(f)` -> underlying forward function `f`!
        if isinstance(fn, PField) and fn.name == "to":
            obj_n = normalize_term(fn.obj, ctx, unfold_defs, depth + 1)
            if isinstance(obj_n, PArrowType) and obj_n.kind in ("<=>>", "<<=>>"):
                return arg
        # Definitional unfolding for `Nat.addNat` (`{% apply Nat.addNat %}`):
        #   Nat.addNat(Nat.zero, n) -> n
        #   Nat.addNat(Nat.succ(k), n) -> Nat.succ(Nat.addNat(k, n))
        if fn == PField(PVar("Nat"), "addNat") and isinstance(arg, PTuple) and len(arg.items) == 2:
            m, n = arg.items
            if m == PField(PVar("Nat"), "zero"):
                return n
            if isinstance(m, PApp) and m.fn == PField(PVar("Nat"), "succ"):
                return PApp(PField(PVar("Nat"), "succ"), PApp(fn, PTuple((m.arg, n))))
        return PApp(fn, arg)

    if isinstance(t, PLam):
        sub_ctx = ctx.child()
        for p in t.params:
            sub_ctx.term_defs[p] = PVar(p)
        if isinstance(t.body, PTerm):
            return PLam(t.params, normalize_term(t.body, sub_ctx, unfold_defs, depth + 1))
        if isinstance(t.body, PFormula):
            return PLam(t.params, normalize_formula(t.body, sub_ctx, depth + 1))
        return t

    if isinstance(t, PStructVal):
        st = normalize_term(t.struct_type, ctx, unfold_defs, depth + 1) if t.struct_type else None
        return PStructVal(st, tuple((k, normalize_term(v, ctx, unfold_defs, depth + 1)) for k, v in t.fields))

    if isinstance(t, PSubsetType):
        return PSubsetType(
            normalize_term(t.base, ctx, unfold_defs, depth + 1),
            normalize_term(t.pred, ctx, unfold_defs, depth + 1),
        )

    if isinstance(t, PArrowType):
        return PArrowType(
            normalize_term(t.dom, ctx, unfold_defs, depth + 1),
            normalize_term(t.cod, ctx, unfold_defs, depth + 1),
            t.kind,
        )

    if isinstance(t, PPickIt):
        return PPickIt(normalize_term(t.source, ctx, unfold_defs, depth + 1))

    return t


def normalize_formula(f: PFormula, ctx: ProofContext, depth: int = 0) -> PFormula:
    """Normalize a proposition by unfolding predicate aliases (`P(k)`, `R(x, y)`) and term definitions."""
    if depth > 24:
        return f

    if isinstance(f, (PTop, PBottom, PUnknownProp)):
        return f

    if isinstance(f, PEq):
        return PEq(normalize_term(f.lhs, ctx), normalize_term(f.rhs, ctx))

    if isinstance(f, PNot):
        return PNot(normalize_formula(f.inner, ctx, depth + 1))

    if isinstance(f, PAnd):
        return PAnd(normalize_formula(f.left, ctx, depth + 1), normalize_formula(f.right, ctx, depth + 1))

    if isinstance(f, POr):
        return POr(normalize_formula(f.left, ctx, depth + 1), normalize_formula(f.right, ctx, depth + 1))

    if isinstance(f, PImplies):
        return PImplies(normalize_formula(f.ant, ctx, depth + 1), normalize_formula(f.cons, ctx, depth + 1))

    if isinstance(f, PIff):
        return PIff(normalize_formula(f.left, ctx, depth + 1), normalize_formula(f.right, ctx, depth + 1))

    if isinstance(f, (PForall, PExists, PExistsUnique)):
        sub_ctx = ctx.child()
        norm_binders = []
        for n, bt in f.binders:
            norm_binders.append((n, normalize_term(bt, sub_ctx)))
            sub_ctx.term_defs[n] = PVar(n)
        return type(f)(tuple(norm_binders), normalize_formula(f.body, sub_ctx, depth + 1))

    if isinstance(f, (PAlways, PEventually, PEventuallyAlways, PAlwaysEventually)):
        return type(f)(normalize_formula(f.inner, ctx, depth + 1))

    if isinstance(f, PLeadsTo):
        return PLeadsTo(normalize_formula(f.left, ctx, depth + 1), normalize_formula(f.right, ctx, depth + 1))

    if isinstance(f, PUntil):
        return PUntil(
            normalize_formula(f.left, ctx, depth + 1),
            normalize_formula(f.right, ctx, depth + 1),
            weak=f.weak,
        )

    if isinstance(f, PStepStutter):
        return PStepStutter(normalize_term(f.action, ctx), normalize_term(f.vars, ctx))

    if isinstance(f, PStepStrict):
        return PStepStrict(normalize_term(f.action, ctx), normalize_term(f.vars, ctx))

    if isinstance(f, PFairness):
        return PFairness(f.kind, normalize_term(f.vars, ctx), normalize_term(f.action, ctx))

    if isinstance(f, PAtomProp):
        t = f.term
        if isinstance(t, PApp):
            # Unfold StepStutter(A, v)(s, s') -> A(s, s') Or% (v(s') =% v(s))
            if isinstance(t.fn, PApp) and isinstance(t.fn.fn, PVar) and t.fn.fn.name in ("StepStutter", OP_STEP_STUTTER):
                st_args = t.fn.arg.items if isinstance(t.fn.arg, PTuple) else (t.fn.arg,)
                pair = t.arg.items if isinstance(t.arg, PTuple) else (t.arg,)
                if len(st_args) == 2 and len(pair) == 2:
                    act_t = normalize_term(st_args[0], ctx)
                    var_t = normalize_term(st_args[1], ctx)
                    s_t = normalize_term(pair[0], ctx)
                    sp_t = normalize_term(pair[1], ctx)
                    unfolded = POr(
                        apply_pred_beta(act_t, PTuple((s_t, sp_t))),
                        PEq(apply_term_beta(var_t, sp_t), apply_term_beta(var_t, s_t)),
                    )
                    return normalize_formula(unfolded, ctx, depth + 1)
            # Unfold StepStrict(A, v)(s, s') -> A(s, s') And% Not%(v(s') =% v(s))
            if isinstance(t.fn, PApp) and isinstance(t.fn.fn, PVar) and t.fn.fn.name in ("StepStrict", OP_STEP_STRICT):
                st_args = t.fn.arg.items if isinstance(t.fn.arg, PTuple) else (t.fn.arg,)
                pair = t.arg.items if isinstance(t.arg, PTuple) else (t.arg,)
                if len(st_args) == 2 and len(pair) == 2:
                    act_t = normalize_term(st_args[0], ctx)
                    var_t = normalize_term(st_args[1], ctx)
                    s_t = normalize_term(pair[0], ctx)
                    sp_t = normalize_term(pair[1], ctx)
                    unfolded = PAnd(
                        apply_pred_beta(act_t, PTuple((s_t, sp_t))),
                        PNot(PEq(apply_term_beta(var_t, sp_t), apply_term_beta(var_t, s_t))),
                    )
                    return normalize_formula(unfolded, ctx, depth + 1)
            fn = normalize_term(t.fn, ctx)
            arg = normalize_term(t.arg, ctx)
            # Beta-unfold known predicate `P(x)` -> body[x]
            if isinstance(fn, PLam) and isinstance(fn.body, PFormula):
                unfolded = apply_pred_beta(fn, arg)
                if unfolded != f:
                    return normalize_formula(unfolded, ctx, depth + 1)
            return PAtomProp(PApp(fn, arg))
        if isinstance(t, PVar):
            fd = ctx.lookup_formula_def(t.name)
            if fd is not None:
                return normalize_formula(fd, ctx, depth + 1)
        nt = normalize_term(t, ctx)
        if nt == PVar("$Top") or nt == PVar("⊤"):
            return PTop()
        if nt == PVar("$Bottom") or nt == PVar("⊥"):
            return PBottom()
        return PAtomProp(nt)

    return f


def terms_alpha_equiv(a: PTerm, b: PTerm, ctx: ProofContext, rename: Optional[Dict[str, str]] = None) -> bool:
    """Check alpha-equivalence of two normalized terms (including eta-equivalence for 1-arg lambdas)."""
    rm = rename or {}
    if isinstance(a, PVar) and isinstance(b, PVar):
        return rm.get(a.name, a.name) == b.name
    if type(a) is type(b):
        if isinstance(a, PConst) and isinstance(b, PConst):
            return a.raw == b.raw
        if isinstance(a, PTuple) and isinstance(b, PTuple):
            return len(a.items) == len(b.items) and all(
                terms_alpha_equiv(x, y, ctx, rm) for x, y in zip(a.items, b.items)
            )
        if isinstance(a, PApp) and isinstance(b, PApp):
            return terms_alpha_equiv(a.fn, b.fn, ctx, rm) and terms_alpha_equiv(a.arg, b.arg, ctx, rm)
        if isinstance(a, PField) and isinstance(b, PField):
            return a.name == b.name and terms_alpha_equiv(a.obj, b.obj, ctx, rm)
        if isinstance(a, PLam) and isinstance(b, PLam):
            if len(a.params) != len(b.params):
                return False
            new_rm = dict(rm)
            for pa, pb in zip(a.params, b.params):
                new_rm[pa] = pb
            if isinstance(a.body, PFormula) and isinstance(b.body, PFormula):
                return formulas_alpha_equiv(a.body, b.body, ctx, new_rm)
            if isinstance(a.body, PTerm) and isinstance(b.body, PTerm):
                return terms_alpha_equiv(a.body, b.body, ctx, new_rm)
            return False
        if isinstance(a, PStructVal) and isinstance(b, PStructVal):
            if len(a.fields) != len(b.fields):
                return False
            return all(
                ka == kb and terms_alpha_equiv(va, vb, ctx, rm)
                for (ka, va), (kb, vb) in zip(a.fields, b.fields)
            )
        if isinstance(a, PSubsetType) and isinstance(b, PSubsetType):
            return terms_alpha_equiv(a.base, b.base, ctx, rm) and terms_alpha_equiv(a.pred, b.pred, ctx, rm)
        if isinstance(a, PArrowType) and isinstance(b, PArrowType):
            return a.kind == b.kind and terms_alpha_equiv(a.dom, b.dom, ctx, rm) and terms_alpha_equiv(a.cod, b.cod, ctx, rm)
        if isinstance(a, PPickIt) and isinstance(b, PPickIt):
            return terms_alpha_equiv(a.source, b.source, ctx, rm)
    # Eta-equivalence: `(\x => f(x))` == `f`
    if isinstance(a, PLam) and len(a.params) == 1 and isinstance(a.body, PApp) and a.body.arg == PVar(a.params[0]):
        return terms_alpha_equiv(a.body.fn, b, ctx, rm)
    if isinstance(b, PLam) and len(b.params) == 1 and isinstance(b.body, PApp) and b.body.arg == PVar(b.params[0]):
        return terms_alpha_equiv(a, b.body.fn, ctx, rm)
    return False


def expand_exists_unique(f: PExistsUnique) -> PExists:
    """Expand `∃!%{ T`x =>> Prop : B(x) }` to `∃%{ T`x =>> Prop : B(x) And% ∀%{ T`x' =>> Prop : B(x') Implies% (x' =% x) } }`."""
    primed = tuple((f"{n}'", bt) for n, bt in f.binders)
    sub = {n: PVar(f"{n}'") for n, _ in f.binders}
    b_primed = subst_formula(f.body, sub)
    if len(f.binders) == 1:
        lhs_t: PTerm = PVar(primed[0][0])
        rhs_t: PTerm = PVar(f.binders[0][0])
    else:
        lhs_t = PTuple(tuple(PVar(p[0]) for p in primed))
        rhs_t = PTuple(tuple(PVar(b[0]) for b in f.binders))
    only = PForall(primed, PImplies(b_primed, PEq(lhs_t, rhs_t)))
    return PExists(f.binders, PAnd(f.body, only))


def formulas_alpha_equiv(a: PFormula, b: PFormula, ctx: ProofContext, rename: Optional[Dict[str, str]] = None) -> bool:
    """Check logical/alpha equivalence between two propositions (modulo normalization & ∃!% expansion)."""
    rm = rename or {}
    na = normalize_formula(a, ctx) if not rm else a
    nb = normalize_formula(b, ctx) if not rm else b

    if isinstance(na, PUnknownProp) or isinstance(nb, PUnknownProp):
        return True
    if isinstance(na, PBottom):
        return True  # Ex falso quodlibet (Empty isa any Prop!)
    if isinstance(na, PTop) and isinstance(nb, PTop):
        return True
    if isinstance(na, PEq) and isinstance(nb, PEq):
        return terms_alpha_equiv(na.lhs, nb.lhs, ctx, rm) and terms_alpha_equiv(na.rhs, nb.rhs, ctx, rm)
    if isinstance(na, PNot) and isinstance(nb, PNot):
        return formulas_alpha_equiv(na.inner, nb.inner, ctx, rm)
    if isinstance(na, PAnd) and isinstance(nb, PAnd):
        return formulas_alpha_equiv(na.left, nb.left, ctx, rm) and formulas_alpha_equiv(na.right, nb.right, ctx, rm)
    if isinstance(na, POr) and isinstance(nb, POr):
        return formulas_alpha_equiv(na.left, nb.left, ctx, rm) and formulas_alpha_equiv(na.right, nb.right, ctx, rm)
    if isinstance(na, PImplies) and isinstance(nb, PImplies):
        return formulas_alpha_equiv(na.ant, nb.ant, ctx, rm) and formulas_alpha_equiv(na.cons, nb.cons, ctx, rm)
    if isinstance(na, PIff) and isinstance(nb, PIff):
        return formulas_alpha_equiv(na.left, nb.left, ctx, rm) and formulas_alpha_equiv(na.right, nb.right, ctx, rm)
    if type(na) is type(nb) and isinstance(na, (PAlways, PEventually, PEventuallyAlways, PAlwaysEventually)):
        assert isinstance(nb, (PAlways, PEventually, PEventuallyAlways, PAlwaysEventually))
        return formulas_alpha_equiv(na.inner, nb.inner, ctx, rm)
    if isinstance(na, PLeadsTo) and isinstance(nb, PLeadsTo):
        return formulas_alpha_equiv(na.left, nb.left, ctx, rm) and formulas_alpha_equiv(na.right, nb.right, ctx, rm)
    if isinstance(na, PUntil) and isinstance(nb, PUntil):
        return (
            na.weak == nb.weak
            and formulas_alpha_equiv(na.left, nb.left, ctx, rm)
            and formulas_alpha_equiv(na.right, nb.right, ctx, rm)
        )
    if isinstance(na, PStepStutter) and isinstance(nb, PStepStutter):
        return terms_alpha_equiv(na.action, nb.action, ctx, rm) and terms_alpha_equiv(na.vars, nb.vars, ctx, rm)
    if isinstance(na, PStepStrict) and isinstance(nb, PStepStrict):
        return terms_alpha_equiv(na.action, nb.action, ctx, rm) and terms_alpha_equiv(na.vars, nb.vars, ctx, rm)
    if isinstance(na, PFairness) and isinstance(nb, PFairness):
        return (
            na.kind == nb.kind
            and terms_alpha_equiv(na.vars, nb.vars, ctx, rm)
            and terms_alpha_equiv(na.action, nb.action, ctx, rm)
        )
    if isinstance(na, PAtomProp) and isinstance(nb, PAtomProp):
        return terms_alpha_equiv(na.term, nb.term, ctx, rm)

    # Quantifiers (also allow matching expanded `∃` against `∃!`)
    if isinstance(na, PExists) and isinstance(nb, PExistsUnique):
        return formulas_alpha_equiv(na, expand_exists_unique(nb), ctx, rm)
    if isinstance(na, PExistsUnique) and isinstance(nb, PExists):
        return formulas_alpha_equiv(expand_exists_unique(na), nb, ctx, rm)

    if type(na) is type(nb) and isinstance(na, (PForall, PExists, PExistsUnique)):
        assert isinstance(nb, (PForall, PExists, PExistsUnique))
        if len(na.binders) != len(nb.binders):
            return False
        new_rm = dict(rm)
        for (ba_n, ba_t), (bb_n, bb_t) in zip(na.binders, nb.binders):
            if not terms_alpha_equiv(ba_t, bb_t, ctx, new_rm):
                return False
            new_rm[ba_n] = bb_n
        return formulas_alpha_equiv(na.body, nb.body, ctx, new_rm)

    # Function extensionality: `∀ x1, x2, (x1 =% x2) => (f(x1) =% g(x2))` == `f =% g`
    if isinstance(na, PForall) and isinstance(nb, PEq) and len(na.binders) == 2:
        x1, x2 = na.binders[0][0], na.binders[1][0]
        if isinstance(na.body, PImplies) and isinstance(na.body.ant, PEq) and isinstance(na.body.cons, PEq):
            if na.body.ant.lhs == PVar(x1) and na.body.ant.rhs == PVar(x2):
                cl, cr = na.body.cons.lhs, na.body.cons.rhs
                if isinstance(cl, PApp) and isinstance(cr, PApp):
                    if cl.arg == PVar(x1) and cr.arg == PVar(x2):
                        return terms_alpha_equiv(cl.fn, nb.lhs, ctx, rm) and terms_alpha_equiv(cr.fn, nb.rhs, ctx, rm)

    return False


# ---------------------------------------------------------------------------
# Proof Checker Engine
# ---------------------------------------------------------------------------

class ProofChecker:
    """Checks all `Prop`-typed theorems & lemmas inside a parsed Wombat4 AST."""

    def __init__(self) -> None:
        self.report = ProofReport()
        self._current_theorem: str = "<top>"
        self._current_theorem_holes: int = 0
        self._fresh_counter: int = 0

    def _fresh(self, base: str) -> str:
        self._fresh_counter += 1
        return f"{base}${self._fresh_counter}"

    def _loc(self, node: Optional[A.AstNode]) -> str:
        if node is not None and node.filename and node.start_line is not None:
            return f"{node.filename}:{node.start_line}"
        return "<unknown>"

    def check_file_ast(self, root: A.AstClosure) -> ProofReport:
        ctx = ProofContext()
        # Seed standard axioms & builtin NatSpec fields if `Nat` is used via `wombat.spec.nat`
        self._seed_builtins(ctx)
        self._check_block(root.expr, ctx, is_top=True)
        return self.report

    def _seed_builtins(self, ctx: ProofContext) -> None:
        # Builtin `Nat.induct` and `Nat.succNotZero` (from `wlib/spec/nat.wh`)
        nat_t = PVar("Nat")
        p_t = PArrowType(nat_t, PVar("Prop"), "=>>")
        p_zero = PAtomProp(PApp(PVar("p"), PField(nat_t, "zero")))
        p_step = PForall(
            (("n", nat_t),),
            PImplies(
                PAtomProp(PApp(PVar("p"), PVar("n"))),
                PAtomProp(PApp(PVar("p"), PApp(PField(nat_t, "succ"), PVar("n")))),
            ),
        )
        p_all = PForall((("n", nat_t),), PAtomProp(PApp(PVar("p"), PVar("n"))))
        nat_induct = PForall((("p", p_t),), PImplies(PAnd(p_zero, p_step), p_all))
        nat_snz = PForall(
            (("n", nat_t),),
            PNot(PEq(PApp(PField(nat_t, "succ"), PVar("n")), PField(nat_t, "zero"))),
        )
        ctx.hyps["Nat.induct"] = nat_induct
        ctx.hyps["Nat.succNotZero"] = nat_snz

    # --- AST -> PTerm / PFormula conversion ---

    def ast_to_term(self, node: A.AstNode, ctx: ProofContext) -> PTerm:
        if isinstance(node, (A.AstIdentifier, A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            return PVar(node.identifier)
        if isinstance(node, A.AstUnderscoreId):
            return PVar("_")
        if isinstance(node, A.AstLiteral):
            return PConst(node.const)
        if isinstance(node, A.AstClParam):
            return PVar("$in")
        if isinstance(node, A.AstClRslt):
            return PVar("$out")
        if isinstance(node, A.AstTuple):
            if not node.members:
                return PTuple(())
            if len(node.members) == 1:
                return self.ast_to_term(node.members[0], ctx)
            return PTuple(tuple(self.ast_to_term(m, ctx) for m in node.members))
        if _is_op(node, OP_COMMA) and isinstance(node, A.AstCall):
            items = _flatten_tuple_ast(node)
            return PTuple(tuple(self.ast_to_term(m, ctx) for m in items))
        if _is_op(node, OP_PRODUCT) and isinstance(node, A.AstCall):
            items = _flatten_tuple_ast(node.param())
            return PTuple(tuple(self.ast_to_term(m, ctx) for m in items))
        if _is_op(node, OP_SUBSET) and isinstance(node, A.AstCall):
            p = node.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            return PSubsetType(self.ast_to_term(p.members[0], ctx), self.ast_to_term(p.members[1], ctx))
        op = _op_id(node)
        if op in ARROW_OP_MAP and isinstance(node, A.AstCall):
            p = node.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            return PArrowType(self.ast_to_term(p.members[0], ctx), self.ast_to_term(p.members[1], ctx), ARROW_OP_MAP[op])
        if _is_op(node, OP_AT) and isinstance(node, A.AstCall):
            inner = node.param()
            if isinstance(inner, A.AstStructureType):
                return self._struct_val_term(inner, ctx)
            return PApp(PVar("@"), self.ast_to_term(inner, ctx))
        if isinstance(node, A.AstClosure):
            binders = self._extract_binders(node.domain, ctx)
            pnames = tuple(b[0] for b in binders) if binders else ("$in",)
            sub_ctx = ctx.child()
            for bn, bt in binders:
                sub_ctx.var_types[bn] = bt
                sub_ctx.term_defs[bn] = PVar(bn)
            # Is this a predicate `{ T`x =>> Prop : body }`?
            if self._is_prop_codomain(node.codomain):
                body_f = self.ast_to_formula(node.expr, sub_ctx)
                return PLam(pnames, body_f)
            # Iso closure `{ N1`x <<=>> N2`y : y = h12.f(x); x = h21.f(y) }` -> extract forward term `h12.f(x)`
            if node.arrow is not None and "<<" in str(node.arrow):
                fwd = self._extract_iso_forward_body(node, sub_ctx)
                if fwd is not None:
                    return PLam(pnames, fwd)
            return PLam(pnames, self.ast_to_term(node.expr, sub_ctx))
        if isinstance(node, A.AstCall):
            arg = node.param()
            # Field access `obj.field`
            if isinstance(arg, A.AstLiteral) and arg.const.startswith("."):
                fname = arg.const[1:]
                if fname == "pickIt":
                    return PPickIt(self.ast_to_term(node.funct(), ctx))
                return PField(self.ast_to_term(node.funct(), ctx), fname)
            fn_t = self.ast_to_term(node.funct(), ctx)
            arg_t = self.ast_to_term(arg, ctx)
            return PApp(fn_t, arg_t)
        return PVar(str(node))

    def _extract_iso_forward_body(self, node: A.AstClosure, ctx: ProofContext) -> Optional[PTerm]:
        cod_binders = self._extract_binders(node.codomain, ctx)
        if not cod_binders:
            return None
        out_name = cod_binders[0][0]
        stmts = node.expr.stmts if isinstance(node.expr, A.AstSemicolon) else (node.expr,)
        for st in stmts:
            if isinstance(st, A.AstEqual) and isinstance(st.lhs, A.AstIdentifier) and st.lhs.identifier == out_name:
                return self.ast_to_term(st.rhs, ctx)
        return None

    def _struct_val_term(self, node: A.AstStructureType, ctx: ProofContext) -> PStructVal:
        st_type = self.ast_to_term(node.parent_expr, ctx) if node.parent_expr else None
        fields: List[Tuple[str, PTerm]] = []
        stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)
        for st in stmts:
            if isinstance(st, A.AstEqual) and isinstance(st.lhs, (A.AstIdentifier, A.AstNewIdentifier)):
                fields.append((st.lhs.identifier, self.ast_to_term(st.rhs, ctx)))
        return PStructVal(st_type, tuple(fields))

    def _is_prop_codomain(self, cod: Optional[A.AstNode]) -> bool:
        return isinstance(cod, A.AstIdentifier) and cod.identifier == "Prop"

    def _extract_binders(self, dom: Optional[A.AstNode], ctx: ProofContext) -> List[Tuple[str, PTerm]]:
        """Extract `[(name, type_term), ...]` from closure domain `T1`x1 * T2`x2`."""
        if dom is None:
            return []
        parts = _flatten_tuple_ast(dom.param()) if (_is_op(dom, OP_PRODUCT) and isinstance(dom, A.AstCall)) else [dom]
        out: List[Tuple[str, PTerm]] = []
        for p in parts:
            if isinstance(p, A.AstCall):
                arg = p.param()
                if isinstance(arg, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
                    out.append((arg.identifier, self.ast_to_term(p.funct(), ctx)))
                    continue
                if isinstance(arg, A.AstUnderscoreId):
                    out.append((self._fresh("_"), self.ast_to_term(p.funct(), ctx)))
                    continue
            out.append((self._fresh("_"), self.ast_to_term(p, ctx)))
        return out

    def ast_to_formula(self, node: A.AstNode, ctx: ProofContext) -> PFormula:
        """Convert a Wombat4 AST node denoting a `Prop` into a structured `PFormula`."""
        if isinstance(node, A.AstIdentifier):
            if node.identifier in ("$Top", OP_TOP, "⊤"):
                return PTop()
            if node.identifier in ("$Bottom", OP_BOTTOM, "⊥"):
                return PBottom()
            return PAtomProp(PVar(node.identifier))

        if isinstance(node, A.AstCall):
            op = _op_id(node)
            if op == OP_TOP:
                return PTop()
            if op == OP_BOTTOM:
                return PBottom()
            if op == OP_AND_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return PAnd(self.ast_to_formula(p.members[0], ctx), self.ast_to_formula(p.members[1], ctx))
            if op == OP_OR_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return POr(self.ast_to_formula(p.members[0], ctx), self.ast_to_formula(p.members[1], ctx))
            if op == OP_IMPLIES:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return PImplies(self.ast_to_formula(p.members[0], ctx), self.ast_to_formula(p.members[1], ctx))
            if op == OP_IFF:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                return PIff(self.ast_to_formula(p.members[0], ctx), self.ast_to_formula(p.members[1], ctx))
            if op == OP_CMP_PROP:
                p = node.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                ops_n = _flatten_tuple_ast(p.members[0])
                vals_n = _flatten_tuple_ast(p.members[1])
                conjuncts: List[PFormula] = []
                for i, op_tok in enumerate(ops_n):
                    op_s = op_tok.const.strip('"') if isinstance(op_tok, A.AstLiteral) else str(op_tok).strip('"')
                    lv = self.ast_to_term(vals_n[i], ctx)
                    rv = self.ast_to_term(vals_n[i + 1], ctx)
                    if op_s == "=%":
                        conjuncts.append(PEq(lv, rv))
                    elif op_s == "≠%":
                        conjuncts.append(PNot(PEq(lv, rv)))
                    else:
                        conjuncts.append(PAtomProp(PApp(PVar(op_s), PTuple((lv, rv)))))
                res = conjuncts[0]
                for c in conjuncts[1:]:
                    res = PAnd(res, c)
                return res
            if op in (OP_FORALL, OP_EXISTS, OP_EXISTS_UNIQUE):
                cl = node.param()
                if isinstance(cl, A.AstClosure):
                    binders = tuple(self._extract_binders(cl.domain, ctx))
                    sub_ctx = ctx.child()
                    for bn, bt in binders:
                        sub_ctx.var_types[bn] = bt
                        sub_ctx.term_defs[bn] = PVar(bn)
                    body_f = self.ast_to_formula(cl.expr, sub_ctx)
                    if op == OP_FORALL:
                        return PForall(binders, body_f)
                    if op == OP_EXISTS:
                        return PExists(binders, body_f)
                    return PExistsUnique(binders, body_f)
            if op == "Not%":
                return PNot(self.ast_to_formula(node.param(), ctx))
            # --- TLA+ Temporal Operators ---
            if op in (OP_ALWAYS, "Always%"):
                return PAlways(self.ast_to_formula(node.param(), ctx))
            if op in (OP_EVENTUALLY, "Eventually%"):
                return PEventually(self.ast_to_formula(node.param(), ctx))
            if op in (OP_EVENTUALLY_ALWAYS, "EventuallyAlways%"):
                return PEventuallyAlways(self.ast_to_formula(node.param(), ctx))
            if op in (OP_ALWAYS_EVENTUALLY, "AlwaysEventually%"):
                return PAlwaysEventually(self.ast_to_formula(node.param(), ctx))
            if op in (OP_LEADS_TO, "LeadsTo%"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PLeadsTo(self.ast_to_formula(args[0], ctx), self.ast_to_formula(args[1], ctx))
            if op in (OP_UNTIL, "Until%"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PUntil(self.ast_to_formula(args[0], ctx), self.ast_to_formula(args[1], ctx), weak=False)
            if op in (OP_WEAK_UNTIL, "WeakUntil%"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PUntil(self.ast_to_formula(args[0], ctx), self.ast_to_formula(args[1], ctx), weak=True)
            if op in (OP_STEP_STUTTER, "StepStutter"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PStepStutter(self.ast_to_term(args[0], ctx), self.ast_to_term(args[1], ctx))
            if op in (OP_STEP_STRICT, "StepStrict"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PStepStrict(self.ast_to_term(args[0], ctx), self.ast_to_term(args[1], ctx))
            if op in ("WF%", "SF%"):
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PFairness(op, self.ast_to_term(args[0], ctx), self.ast_to_term(args[1], ctx))
            if op == "Unique%":
                # `Unique%(T)` == `∃!%{ T`_ =>> Prop : ⊤ }`
                target_t = self.ast_to_term(node.param(), ctx)
                return PExistsUnique(((self._fresh("u"), target_t),), PTop())
            # `Neq%(T)(a, b)` -> `Not%(a =% b)`
            if isinstance(node.funct(), A.AstCall) and _op_id(node.funct()) == "Neq%":
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PNot(PEq(self.ast_to_term(args[0], ctx), self.ast_to_term(args[1], ctx)))
            # `Eq%(T)(a, b)` -> `a =% b`
            if isinstance(node.funct(), A.AstCall) and _op_id(node.funct()) == "Eq%":
                args = _flatten_tuple_ast(node.param())
                if len(args) == 2:
                    return PEq(self.ast_to_term(args[0], ctx), self.ast_to_term(args[1], ctx))

        return PAtomProp(self.ast_to_term(node, ctx))

    def _looks_like_prop_type(self, type_node: A.AstNode, ctx: ProofContext) -> bool:
        """True if `type_node` denotes a `Prop` (i.e. a theorem/lemma statement to be proved)."""
        if isinstance(type_node, A.AstIdentifier):
            if type_node.identifier in ("$Top", "$Bottom", OP_TOP, OP_BOTTOM, "⊤", "⊥"):
                return True
            if ctx.lookup_formula_def(type_node.identifier) is not None:
                return True
            vt = ctx.lookup_var_type(type_node.identifier)
            if vt == PVar("Prop"):
                return True
            return False
        op = _op_id(type_node)
        if op in (
            OP_FORALL,
            OP_EXISTS,
            OP_EXISTS_UNIQUE,
            OP_CMP_PROP,
            OP_AND_PROP,
            OP_OR_PROP,
            OP_IMPLIES,
            OP_IFF,
            "Not%",
            "Unique%",
            OP_ALWAYS,
            "Always%",
            OP_EVENTUALLY,
            "Eventually%",
            OP_EVENTUALLY_ALWAYS,
            "EventuallyAlways%",
            OP_ALWAYS_EVENTUALLY,
            "AlwaysEventually%",
            OP_LEADS_TO,
            "LeadsTo%",
            OP_UNTIL,
            "Until%",
            OP_WEAK_UNTIL,
            "WeakUntil%",
            OP_STEP_STUTTER,
            "StepStutter",
            OP_STEP_STRICT,
            "StepStrict",
            "WF%",
            "SF%",
        ):
            return True
        if isinstance(type_node, A.AstCall):
            if isinstance(type_node.funct(), A.AstCall) and _op_id(type_node.funct()) in ("Neq%", "Eq%"):
                return True
            # Predicate application `P(zero)`, `R(x, y)`, `Qinv(z1, z2)`, `qok(z1, z2)`
            fn = type_node.funct()
            if isinstance(fn, A.AstIdentifier):
                d = ctx.lookup_term_def(fn.identifier)
                if isinstance(d, PLam) and isinstance(d.body, PFormula):
                    return True
                vt = ctx.lookup_var_type(fn.identifier)
                if vt is not None:
                    nvt = normalize_term(vt, ctx)
                    if isinstance(nvt, PSubsetType):
                        nvt = normalize_term(nvt.base, ctx)
                    if isinstance(nvt, PArrowType) and nvt.cod == PVar("Prop"):
                        return True
        return False

    # --- Block & Statement Checking ---

    def _check_block(self, node: A.AstNode, ctx: ProofContext, is_top: bool = False) -> Optional[PFormula]:
        stmts = node.stmts if isinstance(node, A.AstSemicolon) else (node,)
        non_empty = [s for s in stmts if not (isinstance(s, A.AstTuple) and not s.members)]
        if not non_empty:
            return None
        for st in non_empty[:-1]:
            self._check_stmt(st, ctx, is_top=is_top)
        return self._check_stmt(non_empty[-1], ctx, is_top=is_top, want_value=not is_top)

    def _check_stmt(
        self,
        st: A.AstNode,
        ctx: ProofContext,
        is_top: bool = False,
        want_value: bool = False,
    ) -> Optional[PFormula]:
        # 1. `lhs = rhs`
        if isinstance(st, A.AstEqual):
            return self._check_equal_stmt(st, ctx, is_top=is_top)
        if want_value:
            return self.infer_proof(st, ctx)
        return None

    def _check_equal_stmt(self, st: A.AstEqual, ctx: ProofContext, is_top: bool) -> Optional[PFormula]:
        # Case A: Destructuring existential witness `(`y, `rxy) = ex.pickOne` or `((`a, `b), `w) = ex.pickOne`
        if isinstance(st.lhs, A.AstTuple) or _is_op(st.lhs, OP_COMMA):
            items = _flatten_tuple_ast(st.lhs)
            if len(items) == 2 and self._is_pick_one(st.rhs):
                ex_prop = self.infer_proof(st.rhs.funct(), ctx)  # type: ignore[attr-defined]
                ex_norm = normalize_formula(ex_prop, ctx)
                if isinstance(ex_norm, PExistsUnique):
                    ex_norm = expand_exists_unique(ex_norm)
                if not isinstance(ex_norm, PExists):
                    raise ProofError(f".pickOne requires an existential proposition, got {ex_norm.display()}", st)
                witness_names = self._extract_pat_names(items[0])
                proof_names = self._extract_pat_names(items[1])
                if len(witness_names) != len(ex_norm.binders):
                    raise ProofError(
                        f".pickOne witness arity mismatch: got {len(witness_names)}, expected {len(ex_norm.binders)}",
                        st,
                    )
                sub: Dict[str, PTerm] = {}
                for wn, (bn, bt) in zip(witness_names, ex_norm.binders):
                    sub[bn] = PVar(wn)
                    ctx.var_types[wn] = bt
                    ctx.term_defs[wn] = PVar(wn)
                inst_body = subst_formula(ex_norm.body, sub)
                if len(proof_names) == 1:
                    ctx.record_hyp(proof_names[0], inst_body)
                return inst_body

        # Case B: Annotated binding `` `name : PropOrType = rhs ``
        if _is_op(st.lhs, OP_SPECIFY_TYPE) and isinstance(st.lhs, A.AstCall):
            p = st.lhs.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            lhs_ids, type_node = p.members
            ids = lhs_ids.members if isinstance(lhs_ids, A.AstTuple) else (lhs_ids,)
            if len(ids) == 1 and isinstance(ids[0], A.AstNewIdentifier):
                name = ids[0].identifier
                # If annotated with a `Prop` (or RHS is a proof term like `tlaAlwaysElim(bp)`) -> VERIFY THE PROOF!
                if self._looks_like_prop_type(type_node, ctx) or self._is_proof_term_expr(st.rhs, ctx):
                    expected = self.ast_to_formula(type_node, ctx)
                    prev_thm, prev_holes = self._current_theorem, self._current_theorem_holes
                    if is_top:
                        self._current_theorem = name
                        self._current_theorem_holes = 0
                    try:
                        self.check_proof(st.rhs, expected, ctx)
                        ctx.record_hyp(name, expected)
                        if is_top:
                            self.report.theorems.append(
                                VerifiedTheorem(name, expected.display(), complete=(self._current_theorem_holes == 0))
                            )
                    except ProofError as err:
                        if is_top:
                            self.report.errors.append(err)
                            ctx.record_hyp(name, expected)  # Continue checking later theorems
                        else:
                            raise
                    finally:
                        if is_top:
                            self._current_theorem, self._current_theorem_holes = prev_thm, prev_holes
                    return expected

                # If annotated with a Structure type (e.g. `NatAddMonoid : Monoid = @< Monoid : ... >`)
                # or a TLA+ temporal specification type (`Spec : TempProp(S) = Init And% □%[Next]_v`)
                type_term = self.ast_to_term(type_node, ctx)
                ctx.var_types[name] = type_term
                if _op_id(type_node) == "TempProp":
                    ctx.formula_defs[name] = self.ast_to_formula(st.rhs, ctx)
                    ctx.term_defs[name] = self.ast_to_term(st.rhs, ctx)
                    return None
                rhs_term = self.ast_to_term(st.rhs, ctx)
                ctx.term_defs[name] = rhs_term
                if _is_op(st.rhs, OP_AT) and isinstance(st.rhs, A.AstCall) and isinstance(st.rhs.param(), A.AstStructureType):
                    self._check_struct_instance(name, st.rhs.param(), ctx, is_top=is_top)
                elif isinstance(st.rhs, A.AstCall) and isinstance(st.rhs.funct(), A.AstCall):
                    # Handle `QinvOk : Qok = Qok.from(Qinv, proof)`
                    self._check_subset_from_call(name, st.rhs, ctx)
                return None

        # Case C: Unannotated binding `` `name = rhs ``
        if isinstance(st.lhs, A.AstNewIdentifier):
            name = st.lhs.identifier
            # Structure definition `` `NatSpec = < : ... > ``
            if isinstance(st.rhs, A.AstStructureType):
                self._register_struct_schema(name, (), st.rhs, ctx)
                return None
            # Subset type definition `` `Qok = Qrel // QokPred ``
            if _is_op(st.rhs, OP_SUBSET) and isinstance(st.rhs, A.AstCall):
                sub_t = self.ast_to_term(st.rhs, ctx)
                if isinstance(sub_t, PSubsetType):
                    ctx.subset_defs[name] = sub_t
                    ctx.term_defs[name] = sub_t
                return None
            # Theorem/proof closure `{ NatSpec`ns1 * NatSpec`ns2 =>> GoalPropOrStruct : body }`
            if isinstance(st.rhs, A.AstClosure) and st.rhs.codomain is not None and not self._is_prop_codomain(st.rhs.codomain):
                if (
                    self._looks_like_prop_type(st.rhs.codomain, ctx)
                    or self._returns_struct_schema(st.rhs.codomain, ctx)
                    or self._domain_has_prop_binder(st.rhs.domain, ctx)
                ):
                    self._check_proof_closure(name, st.rhs, ctx, is_top=is_top)
                    return None
            # Proof expression binding (`step = toForAll% ...`, `ind = Nat.induct.at(P).given(...)`, `onlyIso = ...`)
            if self._is_proof_term_expr(st.rhs, ctx):
                prev_thm, prev_holes = self._current_theorem, self._current_theorem_holes
                if is_top:
                    self._current_theorem = name
                    self._current_theorem_holes = 0
                try:
                    inferred = self.infer_proof(st.rhs, ctx)
                    ctx.record_hyp(name, inferred)
                    if is_top and not isinstance(inferred, PUnknownProp):
                        self.report.theorems.append(
                            VerifiedTheorem(name, inferred.display(), complete=(self._current_theorem_holes == 0))
                        )
                    return inferred
                except ProofError as err:
                    if is_top:
                        self.report.errors.append(err)
                    else:
                        raise
                finally:
                    if is_top:
                        self._current_theorem, self._current_theorem_holes = prev_thm, prev_holes
                return None
            # `@< Struct : ... >` instance
            if _is_op(st.rhs, OP_AT) and isinstance(st.rhs, A.AstCall) and isinstance(st.rhs.param(), A.AstStructureType):
                self._check_struct_instance(name, st.rhs.param(), ctx, is_top=is_top)
                ctx.term_defs[name] = self.ast_to_term(st.rhs, ctx)
                return None
            # Keep builtin/NewType primitive names opaque (`Nat`, `Prop`, `Type`, `Class`, etc.)
            if _is_op(st.rhs, OP_SPECIFY_TYPE) or _op_id(st.rhs) == '{["NewType"](95)}' or (
                isinstance(st.rhs, A.AstCall)
                and isinstance(st.rhs.funct(), A.AstIdentifier)
                and st.rhs.funct().identifier == "$builtin"
            ):
                return None
            # Plain term / predicate alias (`zero = Nat.zero`, `P = { Nat`n =>> Prop : ... }`, `h12 = buildNatHom(...)`)
            rhs_t = self.ast_to_term(st.rhs, ctx)
            ctx.term_defs[name] = rhs_t
            self._propagate_call_return_type(name, st.rhs, ctx)
            return None

        # Case D: Parameterized structure schema or type alias
        #   `` `NatHomType(``ns1:NatSpec, ``ns2:NatSpec) = < : ... > ``
        #   `` `InitialAlgebra(``F:TypeEndofunctor) = InitialObject(FAlgCat F) ``
        if isinstance(st.lhs, A.AstCall) and isinstance(st.lhs.funct(), A.AstNewIdentifier):
            sname = st.lhs.funct().identifier
            pnames = self._extract_param_def_names(st.lhs.param())
            if isinstance(st.rhs, A.AstStructureType):
                self._register_struct_schema(sname, tuple(pnames), st.rhs, ctx)
            elif pnames:
                sub_ctx = ctx.child()
                for pn in pnames:
                    sub_ctx.term_defs[pn] = PVar(pn)
                ctx.term_defs[sname] = PLam(tuple(pnames), self.ast_to_term(st.rhs, sub_ctx))
            return None

        return None

    def _is_pick_one(self, node: A.AstNode) -> bool:
        return (
            isinstance(node, A.AstCall)
            and isinstance(node.param(), A.AstLiteral)
            and node.param().const == ".pickOne"
        )

    def _extract_pat_names(self, node: A.AstNode) -> List[str]:
        if isinstance(node, (A.AstNewIdentifier, A.AstIdentifier)):
            return [node.identifier]
        if isinstance(node, A.AstTuple) or _is_op(node, OP_COMMA):
            out: List[str] = []
            for m in _flatten_tuple_ast(node):
                out.extend(self._extract_pat_names(m))
            return out
        return []

    def _extract_param_def_names(self, p: A.AstNode) -> List[str]:
        names: List[str] = []
        for item in _flatten_tuple_ast(p):
            if _is_op(item, OP_SPECIFY_TYPE) and isinstance(item, A.AstCall):
                lhs_t = item.param().members[0]  # type: ignore[union-attr]
                ids = lhs_t.members if isinstance(lhs_t, A.AstTuple) else (lhs_t,)
                if ids and isinstance(ids[0], (A.AstNewFreeIdentifier, A.AstNewIdentifier, A.AstIdentifier)):
                    names.append(ids[0].identifier)
            elif isinstance(item, (A.AstNewFreeIdentifier, A.AstNewIdentifier, A.AstIdentifier)):
                names.append(item.identifier)
        return names

    def _register_struct_schema(
        self, name: str, params: Tuple[str, ...], node: A.AstStructureType, ctx: ProofContext
    ) -> None:
        parent_info: Optional[Tuple[str, Tuple[PTerm, ...]]] = None
        if node.parent_expr is not None:
            if isinstance(node.parent_expr, A.AstIdentifier):
                parent_info = (node.parent_expr.identifier, ())
            elif isinstance(node.parent_expr, A.AstCall) and isinstance(node.parent_expr.funct(), A.AstIdentifier):
                pargs = tuple(self.ast_to_term(a, ctx) for a in _flatten_tuple_ast(node.parent_expr.param()))
                parent_info = (node.parent_expr.funct().identifier, pargs)

        fields: List[Tuple[str, A.AstNode, bool]] = []
        stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)
        for st in stmts:
            actual = st.rhs if (isinstance(st, A.AstEqual) and isinstance(st.lhs, A.AstIdentifier) and st.lhs.identifier == "$base") else st
            if _is_op(actual, OP_SPECIFY_TYPE) and isinstance(actual, A.AstCall):
                p = actual.param()
                assert isinstance(p, A.AstTuple) and len(p.members) == 2
                lhs_ids, type_node = p.members
                ids = lhs_ids.members if isinstance(lhs_ids, A.AstTuple) else (lhs_ids,)
                is_prop = self._looks_like_prop_type(type_node, ctx)
                for idn in ids:
                    if isinstance(idn, (A.AstNewIdentifier, A.AstIdentifier)):
                        fields.append((idn.identifier, type_node, is_prop))
        ctx.struct_schemas[name] = StructSchema(name=name, params=params, parent=parent_info, fields=fields)

    def _all_schema_fields(
        self, schema_name: str, args: Sequence[PTerm], ctx: ProofContext
    ) -> List[Tuple[str, A.AstNode, bool, Dict[str, PTerm]]]:
        sch = ctx.lookup_schema(schema_name)
        if sch is None:
            return []
        sub = dict(zip(sch.params, args))
        out: List[Tuple[str, A.AstNode, bool, Dict[str, PTerm]]] = []
        if sch.parent is not None:
            p_name, p_args = sch.parent
            inst_p_args = [subst_term(a, sub) for a in p_args]
            out.extend(self._all_schema_fields(p_name, inst_p_args, ctx))
        for fname, tnode, is_prop in sch.fields:
            out.append((fname, tnode, is_prop, sub))
        return out

    def _bind_struct_var_fields(self, var_name: str, type_term: PTerm, ctx: ProofContext) -> None:
        """Expose Prop fields of a structure variable (e.g. `ns1.induct`, `h1.presZero`, `I1.uniqMor`) as hypotheses!"""
        nt = normalize_term(type_term, ctx)
        if isinstance(nt, PVar):
            sname, sargs = nt.name, ()
        elif isinstance(nt, PApp) and isinstance(nt.fn, PVar):
            sname = nt.fn.name
            sargs = nt.arg.items if isinstance(nt.arg, PTuple) else (nt.arg,)
        else:
            return
        fields = self._all_schema_fields(sname, sargs, ctx)
        if not fields:
            return
        # Build field substitution mapping bare schema field names (`Nat`, `zero`, `succ`) -> `ns1.Nat`, `ns1.zero`, ...
        field_sub: Dict[str, PTerm] = {fname: PField(PVar(var_name), fname) for fname, _, _, _ in fields}
        for fname, tnode, is_prop, param_sub in fields:
            combined_sub = dict(param_sub)
            combined_sub.update(field_sub)
            if is_prop:
                raw_f = self.ast_to_formula(tnode, ctx)
                inst_f = subst_formula(raw_f, combined_sub)
                ctx.record_hyp(f"{var_name}.{fname}", inst_f)
            else:
                raw_t = self.ast_to_term(tnode, ctx)
                ctx.var_types[f"{var_name}.{fname}"] = subst_term(raw_t, combined_sub)

    def _returns_struct_schema(self, cod: A.AstNode, ctx: ProofContext) -> bool:
        if isinstance(cod, A.AstIdentifier):
            return ctx.lookup_schema(cod.identifier) is not None
        if isinstance(cod, A.AstCall) and isinstance(cod.funct(), A.AstIdentifier):
            return ctx.lookup_schema(cod.funct().identifier) is not None
        return False

    def _propagate_call_return_type(self, name: str, rhs: A.AstNode, ctx: ProofContext) -> None:
        """If `h12 = buildNatHom(ns1, ns2)`, bind `h12`'s struct Prop fields (`h12.presZero`, `h12.presSucc`)!"""
        if isinstance(rhs, A.AstCall) and isinstance(rhs.funct(), A.AstIdentifier):
            fn_name = rhs.funct().identifier
            ret_sig = ctx.lookup_var_type(f"__ret__{fn_name}")
            if isinstance(ret_sig, PLam) and isinstance(ret_sig.body, PTerm):
                arg_t = self.ast_to_term(rhs.param(), ctx)
                inst_ret = apply_term_beta(ret_sig, arg_t)
                ctx.var_types[name] = inst_ret
                self._bind_struct_var_fields(name, inst_ret, ctx)

    def _check_struct_instance(
        self, name: str, node: A.AstStructureType, ctx: ProofContext, is_top: bool
    ) -> None:
        """Check every `Prop` field inside `@< Struct(args) : f1 = e1; ... >`."""
        if node.parent_expr is None:
            return
        pt = self.ast_to_term(node.parent_expr, ctx)
        if isinstance(pt, PVar):
            sname, sargs = pt.name, ()
        elif isinstance(pt, PApp) and isinstance(pt.fn, PVar):
            sname = pt.fn.name
            sargs = pt.arg.items if isinstance(pt.arg, PTuple) else (pt.arg,)
        else:
            return
        schema_fields = self._all_schema_fields(sname, sargs, ctx)
        if not schema_fields:
            return

        # Collect assigned field expressions
        assigned: Dict[str, A.AstNode] = {}
        stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)
        for st in stmts:
            if isinstance(st, A.AstEqual) and isinstance(st.lhs, (A.AstIdentifier, A.AstNewIdentifier)):
                assigned[st.lhs.identifier] = st.rhs

        # Build field value substitution (`T -> Nat`, `op -> add`, `f -> h12.f`, ...)
        field_sub: Dict[str, PTerm] = {}
        for fname, _, _, _ in schema_fields:
            if fname in assigned:
                field_sub[fname] = self.ast_to_term(assigned[fname], ctx)

        prev_thm, prev_holes = self._current_theorem, self._current_theorem_holes
        if is_top:
            self._current_theorem = name
            self._current_theorem_holes = 0
        try:
            for fname, tnode, is_prop, param_sub in schema_fields:
                if is_prop and fname in assigned:
                    combined = dict(param_sub)
                    combined.update(field_sub)
                    expected = subst_formula(self.ast_to_formula(tnode, ctx), combined)
                    self.check_proof(assigned[fname], expected, ctx)
                    ctx.record_hyp(f"{name}.{fname}", expected)
            if is_top and any(is_prop for _, _, is_prop, _ in schema_fields):
                self.report.theorems.append(
                    VerifiedTheorem(name, f"@<{pt.display()}>", complete=(self._current_theorem_holes == 0))
                )
        except ProofError as err:
            if is_top:
                self.report.errors.append(err)
            else:
                raise
        finally:
            if is_top:
                self._current_theorem, self._current_theorem_holes = prev_thm, prev_holes

        ctx.var_types[name] = pt
        self._bind_struct_var_fields(name, pt, ctx)

    def _check_subset_from_call(self, name: str, call: A.AstCall, ctx: ProofContext) -> None:
        """Check `QinvOk : Qok = Qok.from(Qinv, witness_proof)`."""
        fn = call.funct()
        if isinstance(fn, A.AstCall) and isinstance(fn.param(), A.AstLiteral) and fn.param().const == ".from":
            if isinstance(fn.funct(), A.AstIdentifier):
                sub_t = ctx.lookup_subset(fn.funct().identifier)
                if sub_t is not None:
                    args = _flatten_tuple_ast(call.param())
                    if len(args) == 2:
                        val_t = self.ast_to_term(args[0], ctx)
                        expected_w = apply_pred_beta(sub_t.pred, val_t)
                        self.check_proof(args[1], expected_w, ctx)
                        ctx.term_defs[name] = val_t

    def _domain_has_prop_binder(self, dom: Optional[A.AstNode], ctx: ProofContext) -> bool:
        if dom is None:
            return False
        parts = _flatten_tuple_ast(dom.param()) if (_is_op(dom, OP_PRODUCT) and isinstance(dom, A.AstCall)) else [dom]
        for p in parts:
            if isinstance(p, A.AstCall) and isinstance(p.param(), (A.AstNewIdentifier, A.AstNewFreeIdentifier, A.AstUnderscoreId)):
                if self._looks_like_prop_type(p.funct(), ctx):
                    return True
        return False

    def _check_proof_closure(self, name: str, cl: A.AstClosure, ctx: ProofContext, is_top: bool) -> None:
        """Verify a theorem/lemma written as a closure `{ params =>> Goal : body }`."""
        binders = self._extract_binders(cl.domain, ctx)
        sub_ctx = ctx.child()
        dom_parts = (
            _flatten_tuple_ast(cl.domain.param())
            if (cl.domain is not None and _is_op(cl.domain, OP_PRODUCT) and isinstance(cl.domain, A.AstCall))
            else ([cl.domain] if cl.domain is not None else [])
        )
        for idx, (bn, bt) in enumerate(binders):
            sub_ctx.var_types[bn] = bt
            sub_ctx.term_defs[bn] = PVar(bn)
            self._bind_struct_var_fields(bn, bt, sub_ctx)
            # If the parameter's domain AST is a `Prop` (e.g. `(□% `P)`bp` or `(`A ↝% `B)`ab`),
            # record it directly as a proof hypothesis in `sub_ctx`!
            if idx < len(dom_parts):
                dp = dom_parts[idx]
                if isinstance(dp, A.AstCall) and isinstance(dp.param(), (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
                    if self._looks_like_prop_type(dp.funct(), sub_ctx):
                        sub_ctx.record_hyp(bn, self.ast_to_formula(dp.funct(), sub_ctx))

        assert cl.codomain is not None
        # Register signature in outer ctx BEFORE checking body
        if self._looks_like_prop_type(cl.codomain, sub_ctx) or self._domain_has_prop_binder(cl.domain, sub_ctx):
            goal_f = self.ast_to_formula(cl.codomain, sub_ctx)
            full_prop = PForall(tuple(binders), goal_f) if binders else goal_f
            ctx.record_hyp(name, full_prop)
            prev_thm, prev_holes = self._current_theorem, self._current_theorem_holes
            if is_top:
                self._current_theorem = name
                self._current_theorem_holes = 0
            try:
                self.check_proof(cl.expr, goal_f, sub_ctx)
                if is_top:
                    self.report.theorems.append(
                        VerifiedTheorem(name, full_prop.display(), complete=(self._current_theorem_holes == 0))
                    )
            except ProofError as err:
                if is_top:
                    self.report.errors.append(err)
                else:
                    raise
            finally:
                if is_top:
                    self._current_theorem, self._current_theorem_holes = prev_thm, prev_holes
        else:
            # Returns a Structure (with or without Prop fields, e.g. `buildNatHom` or refinement map `ref`)
            cod_t = self.ast_to_term(cl.codomain, sub_ctx)
            ctx.var_types[f"__ret__{name}"] = PLam(tuple(b[0] for b in binders), cod_t)
            # Also store transparent term definition so pure structure maps (like `ref(s).val`) beta-reduce!
            ctx.term_defs[name] = self.ast_to_term(cl, ctx)
            prev_thm, prev_holes = self._current_theorem, self._current_theorem_holes
            if is_top:
                self._current_theorem = name
                self._current_theorem_holes = 0
            try:
                stmts = cl.expr.stmts if isinstance(cl.expr, A.AstSemicolon) else (cl.expr,)
                non_empty = [s for s in stmts if not (isinstance(s, A.AstTuple) and not s.members)]
                for st in non_empty[:-1]:
                    self._check_stmt(st, sub_ctx, is_top=False)
                # Check trailing `@< Struct : ... >` instance (all its Prop fields!)
                if non_empty:
                    last = non_empty[-1]
                    if _is_op(last, OP_AT) and isinstance(last, A.AstCall) and isinstance(last.param(), A.AstStructureType):
                        self._check_struct_instance(f"{name}_result", last.param(), sub_ctx, is_top=False)
                    else:
                        self._check_stmt(last, sub_ctx, is_top=False)
                if is_top:
                    self.report.theorems.append(
                        VerifiedTheorem(name, f"{name} : ... =>> {cod_t.display()}", complete=(self._current_theorem_holes == 0))
                    )
            except ProofError as err:
                if is_top:
                    self.report.errors.append(err)
                else:
                    raise
            finally:
                if is_top:
                    self._current_theorem, self._current_theorem_holes = prev_thm, prev_holes

    def _is_proof_term_expr(self, node: A.AstNode, ctx: ProofContext) -> bool:
        op = _op_id(node)
        if op in ("toForAll%", "toImplies%", "toExists%", "toOr", OP_AND_PROOF, "contradict") or op in TLA_PROOF_COMBINATORS:
            return True
        if isinstance(node, A.AstCall):
            fn = node.funct()
            if isinstance(fn, A.AstCall) and isinstance(fn.param(), A.AstLiteral):
                if fn.param().const in (".at", ".given", ".trans", ".sym", ".bothSides", ".subst", ".elim", ".witness"):
                    return True
            if isinstance(node.param(), A.AstLiteral) and node.param().const in (".left", ".right", ".sym"):
                return True
        return False

    # --- Core Bidirectional Proof Verification (`check_proof` & `infer_proof`) ---

    def check_proof(self, node: A.AstNode, expected: PFormula, ctx: ProofContext) -> None:
        """Bidirectionally check that proof term `node` proves `expected` in `ctx`."""
        # `$TBS` -> record explicit proof hole and succeed
        if isinstance(node, A.AstIdentifier) and node.identifier == "$TBS":
            self._current_theorem_holes += 1
            self.report.holes.append(ProofHole(self._current_theorem, expected.display(), self._loc(node)))
            return

        # Semicolon block `(s1 ; s2 ; ... ; final_proof)`
        if isinstance(node, A.AstSemicolon):
            sub_ctx = ctx.child()
            non_empty = [s for s in node.stmts if not (isinstance(s, A.AstTuple) and not s.members)]
            if not non_empty:
                raise ProofError(f"Empty proof block for {expected.display()}", node)
            for st in non_empty[:-1]:
                self._check_stmt(st, sub_ctx, is_top=False)
            self.check_proof(non_empty[-1], expected, sub_ctx)
            return

        exp_norm = normalize_formula(expected, ctx)

        # `toOr(p)` bidirectionally checked against `A Or% B` (handles `toOr(toExists%(...))`!)
        if _is_op(node, "toOr") and isinstance(node, A.AstCall):
            if not isinstance(exp_norm, POr):
                raise ProofError(f"toOr expects an Or% goal, got {exp_norm.display()}", node)
            saved_holes = (len(self.report.holes), self._current_theorem_holes)
            try:
                self.check_proof(node.param(), exp_norm.left, ctx)
                return
            except ProofError as err_l:
                del self.report.holes[saved_holes[0]:]
                self._current_theorem_holes = saved_holes[1]
                try:
                    self.check_proof(node.param(), exp_norm.right, ctx)
                    return
                except ProofError as err_r:
                    raise ProofError(
                        f"toOr failed both disjuncts of {exp_norm.display()}:\n"
                        f"  left:  {err_l.raw_message}\n"
                        f"  right: {err_r.raw_message}",
                        node,
                    )

        # `toExists%(w, proof)` checked against `∃%` or `∃!%`
        if _is_op(node, "toExists%") and isinstance(node, A.AstCall):
            target = expand_exists_unique(exp_norm) if isinstance(exp_norm, PExistsUnique) else exp_norm
            if not isinstance(target, PExists):
                raise ProofError(f"toExists% expects an existential goal, got {exp_norm.display()}", node)
            args = _flatten_tuple_ast(node.param())
            if len(args) != 2:
                raise ProofError("toExists% requires (witness, proof)", node)
            w_term = self.ast_to_term(args[0], ctx)
            w_vals = _unpack_args(w_term, len(target.binders))
            if len(w_vals) != len(target.binders):
                raise ProofError(f"toExists% witness arity mismatch for {target.display()}", node)
            sub = {bn: wv for (bn, _), wv in zip(target.binders, w_vals)}
            inst_body = subst_formula(target.body, sub)
            self.check_proof(args[1], inst_body, ctx)
            return

        # `p.elim(h1, h2)` checked against `C`
        if self._is_method_call(node, ".elim"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            or_prop = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(or_prop, POr):
                raise ProofError(f".elim requires an Or% witness, got {or_prop.display()}", node)
            handlers = _flatten_tuple_ast(node.param())
            if len(handlers) != 2:
                raise ProofError(".elim requires exactly 2 branch closures", node)
            self._check_branch_closure(handlers[0], or_prop.left, exp_norm, ctx)
            self._check_branch_closure(handlers[1], or_prop.right, exp_norm, ctx)
            return

        # General synthesis + equivalence check!
        inferred = self.infer_proof(node, ctx)
        if formulas_alpha_equiv(inferred, exp_norm, ctx):
            return
        raise ProofError(
            f"Proof mismatch in '{self._current_theorem}':\n"
            f"  expected: {exp_norm.display()}\n"
            f"  got:      {normalize_formula(inferred, ctx).display()}",
            node,
        )

    def _is_method_call(self, node: A.AstNode, dot_name: str) -> bool:
        return (
            isinstance(node, A.AstCall)
            and isinstance(node.funct(), A.AstCall)
            and isinstance(node.funct().param(), A.AstLiteral)
            and node.funct().param().const == dot_name
        )

    def _check_branch_closure(self, cl: A.AstNode, hyp_prop: PFormula, goal: PFormula, ctx: ProofContext) -> None:
        if not isinstance(cl, A.AstClosure):
            raise ProofError(".elim handler must be a closure", cl)
        sub_ctx = ctx.child()
        dom = cl.domain
        if dom is not None:
            # Handle prefix-quantifier decorated domain `∃%{ ... }`ex` which parses as
            # `CALL(OP_EXISTS, CALL(AstClosure(...), `ex))`!
            op = _op_id(dom)
            if (
                op in (OP_EXISTS, OP_FORALL, OP_EXISTS_UNIQUE)
                and isinstance(dom, A.AstCall)
                and isinstance(dom.param(), A.AstCall)
                and isinstance(dom.param().param(), (A.AstNewIdentifier, A.AstNewFreeIdentifier))
            ):
                inner_call = dom.param()
                assert isinstance(inner_call, A.AstCall)
                hname = inner_call.param().identifier  # type: ignore[union-attr]
                rebuilt = A.AstCall(A.AstTuple((dom.funct(), inner_call.funct())))
                decl_hyp = self.ast_to_formula(rebuilt, ctx)
                if not formulas_alpha_equiv(decl_hyp, hyp_prop, ctx):
                    raise ProofError(
                        f".elim branch domain mismatch: expected {hyp_prop.display()}, got {decl_hyp.display()}",
                        cl,
                    )
                sub_ctx.record_hyp(hname, hyp_prop)
            else:
                binders = self._extract_binders(dom, ctx)
                if binders:
                    hname = binders[0][0]
                    if isinstance(dom, A.AstCall):
                        decl_hyp = self.ast_to_formula(dom.funct(), ctx)
                        if not formulas_alpha_equiv(decl_hyp, hyp_prop, ctx):
                            raise ProofError(
                                f".elim branch domain mismatch: expected {hyp_prop.display()}, got {decl_hyp.display()}",
                                cl,
                            )
                    sub_ctx.record_hyp(hname, hyp_prop)
        self.check_proof(cl.expr, goal, sub_ctx)

    def infer_proof(self, node: A.AstNode, ctx: ProofContext) -> PFormula:
        """Synthesize the `PFormula` proved by proof term `node` in `ctx`."""
        # `$TBS` hole
        if isinstance(node, A.AstIdentifier) and node.identifier == "$TBS":
            self._current_theorem_holes += 1
            self.report.holes.append(ProofHole(self._current_theorem, "<inferred>", self._loc(node)))
            return PUnknownProp("$TBS")

        # Semicolon block
        if isinstance(node, A.AstSemicolon):
            sub_ctx = ctx.child()
            res = self._check_block(node, sub_ctx, is_top=False)
            if res is None:
                raise ProofError("Proof block produced no proposition", node)
            return res

        # Identifier lookup in hypotheses
        if isinstance(node, A.AstIdentifier):
            h = ctx.lookup_hyp(node.identifier)
            if h is not None:
                return h
            raise ProofError(f"Unknown proof hypothesis '{node.identifier}'", node)

        # `@(...)`: reflexivity `@(a =% b)` or `@⊤`!
        if _is_op(node, OP_AT) and isinstance(node, A.AstCall):
            inner = node.param()
            f = self.ast_to_formula(inner, ctx)
            nf = normalize_formula(f, ctx)
            if isinstance(nf, PTop):
                return PTop()
            if isinstance(nf, PEq):
                if terms_alpha_equiv(nf.lhs, nf.rhs, ctx):
                    return nf
                # Structure extensionality modulo Prop proof irrelevance (e.g. `@(other =% theIso)`)
                if self._check_struct_extensional_eq(nf.lhs, nf.rhs, ctx):
                    return nf
                raise ProofError(
                    f"Reflexivity @(a =% b) failed: {nf.lhs.display()} is not definitionally equal to {nf.rhs.display()}",
                    node,
                )
            raise ProofError(f"Cannot prove {nf.display()} directly with '@'", node)

        # `p and% q`
        if _is_op(node, OP_AND_PROOF) and isinstance(node, A.AstCall):
            p = node.param()
            assert isinstance(p, A.AstTuple) and len(p.members) == 2
            return PAnd(self.infer_proof(p.members[0], ctx), self.infer_proof(p.members[1], ctx))

        # `contradict(p, np)` -> `⊥` (ex falso!)
        if _is_op(node, "contradict") and isinstance(node, A.AstCall):
            args = _flatten_tuple_ast(node.param())
            if len(args) != 2:
                raise ProofError("contradict requires 2 arguments (p, not_p)", node)
            p1 = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            p2 = normalize_formula(self.infer_proof(args[1], ctx), ctx)
            if isinstance(p2, PNot) and formulas_alpha_equiv(p1, p2.inner, ctx):
                return PBottom()
            if isinstance(p1, PNot) and formulas_alpha_equiv(p2, p1.inner, ctx):
                return PBottom()
            raise ProofError(
                f"contradict mismatch: {p1.display()} and {p2.display()} are not contradictory",
                node,
            )

        # `toForAll% { T1`x1 * ... =>> Goal : body }`
        if _is_op(node, "toForAll%") and isinstance(node, A.AstCall):
            cl = node.param()
            if not isinstance(cl, A.AstClosure):
                raise ProofError("toForAll% expects a closure", node)
            binders = tuple(self._extract_binders(cl.domain, ctx))
            sub_ctx = ctx.child()
            for bn, bt in binders:
                sub_ctx.var_types[bn] = bt
                sub_ctx.term_defs[bn] = PVar(bn)
                self._bind_struct_var_fields(bn, bt, sub_ctx)
            if cl.codomain is not None:
                goal = self.ast_to_formula(cl.codomain, sub_ctx)
                self.check_proof(cl.expr, goal, sub_ctx)
                return PForall(binders, goal)
            body_f = self.infer_proof(cl.expr, sub_ctx)
            return PForall(binders, body_f)

        # `toImplies% { Ant`h =>> Cons : body }`
        if _is_op(node, "toImplies%") and isinstance(node, A.AstCall):
            cl = node.param()
            if not isinstance(cl, A.AstClosure):
                raise ProofError("toImplies% expects a closure", node)
            sub_ctx = ctx.child()
            if isinstance(cl.domain, A.AstCall):
                ant = self.ast_to_formula(cl.domain.funct(), ctx)
                arg = cl.domain.param()
                if isinstance(arg, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
                    sub_ctx.record_hyp(arg.identifier, ant)
            else:
                ant = self.ast_to_formula(cl.domain, ctx) if cl.domain is not None else PTop()
            if cl.codomain is not None:
                cons = self.ast_to_formula(cl.codomain, sub_ctx)
                self.check_proof(cl.expr, cons, sub_ctx)
                return PImplies(ant, cons)
            cons = self.infer_proof(cl.expr, sub_ctx)
            return PImplies(ant, cons)

        # --- TLA+ Temporal Logic Proof Rules (`tlaInv1`, `tlaLeadsToTrans`, etc.) ---
        if isinstance(node, A.AstCall) and _op_id(node) in TLA_PROOF_COMBINATORS:
            return self._infer_tla_proof(_op_id(node) or "", node, ctx)

        # --- Method calls on proof terms ---

        # `p.at(t1, t2, ...)` (∀% elimination)
        if self._is_method_call(node, ".at"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            fa = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(fa, PForall):
                raise ProofError(f".at requires a ∀% proposition, got {fa.display()}", node)
            args = [self.ast_to_term(a, ctx) for a in _flatten_tuple_ast(node.param())]
            if len(args) != len(fa.binders):
                raise ProofError(f".at arity mismatch: got {len(args)}, expected {len(fa.binders)}", node)
            sub = {bn: av for (bn, _), av in zip(fa.binders, args)}
            return subst_formula(fa.body, sub)

        # `p.given(a)` (Implies% elimination / modus ponens)
        if self._is_method_call(node, ".given"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            imp = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(imp, PImplies):
                raise ProofError(f".given requires an Implies% proposition, got {imp.display()}", node)
            self.check_proof(node.param(), imp.ant, ctx)
            return imp.cons

        # `p.trans(q)` (Eq% transitivity)
        if self._is_method_call(node, ".trans"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            p1 = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            p2 = normalize_formula(self.infer_proof(node.param(), ctx), ctx)
            if not isinstance(p1, PEq) or not isinstance(p2, PEq):
                raise ProofError(f".trans requires two equalities, got {p1.display()} and {p2.display()}", node)
            if not terms_alpha_equiv(p1.rhs, p2.lhs, ctx):
                raise ProofError(
                    f".trans middle terms do not match: {p1.rhs.display()} vs {p2.lhs.display()}",
                    node,
                )
            return PEq(p1.lhs, p2.rhs)

        # `p.bothSides(f)` (congruence)
        if self._is_method_call(node, ".bothSides"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            p1 = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(p1, PEq):
                raise ProofError(f".bothSides requires an equality, got {p1.display()}", node)
            fn_t = normalize_term(self.ast_to_term(node.param(), ctx), ctx)
            return PEq(apply_term_beta(fn_t, p1.lhs), apply_term_beta(fn_t, p1.rhs))

        # `p.subst(pred, w)` (Leibniz transport)
        if self._is_method_call(node, ".subst"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            eq_p = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(eq_p, PEq):
                raise ProofError(f".subst requires an equality, got {eq_p.display()}", node)
            args = _flatten_tuple_ast(node.param())
            if len(args) != 2:
                raise ProofError(".subst requires (predicate, witness)", node)
            pred_t = normalize_term(self.ast_to_term(args[0], ctx), ctx)
            expected_from = apply_pred_beta(pred_t, eq_p.lhs)
            self.check_proof(args[1], expected_from, ctx)
            return apply_pred_beta(pred_t, eq_p.rhs)

        # `S.witness(val)` (subset witness extraction)
        if self._is_method_call(node, ".witness"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            target_node = node.funct().funct()
            val_t = self.ast_to_term(node.param(), ctx)
            if isinstance(target_node, A.AstIdentifier):
                sub_t = ctx.lookup_subset(target_node.identifier)
                if sub_t is not None:
                    return apply_pred_beta(normalize_term(sub_t.pred, ctx), val_t)
            if _is_op(target_node, OP_SUBSET) and isinstance(target_node, A.AstCall):
                sub_t2 = self.ast_to_term(target_node, ctx)
                if isinstance(sub_t2, PSubsetType):
                    return apply_pred_beta(normalize_term(sub_t2.pred, ctx), val_t)
            raise ProofError(f"Cannot find subset predicate for .witness on {target_node}", node)

        # `(A <=>> B).injective(s)` -> `∀ x, y : A, s(x) =% s(y) Implies% x =% y`
        if self._is_method_call(node, ".injective"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            arrow_t = self.ast_to_term(node.funct().funct(), ctx)
            if isinstance(arrow_t, PArrowType) and arrow_t.kind in ("<=>>", "<<=>>"):
                s_t = self.ast_to_term(node.param(), ctx)
                x, y = PVar("x$inj"), PVar("y$inj")
                return PForall(
                    (("x$inj", arrow_t.dom), ("y$inj", arrow_t.dom)),
                    PImplies(PEq(PApp(s_t, x), PApp(s_t, y)), PEq(x, y)),
                )
            raise ProofError(f".injective requires an embedding arrow (<=>>), got {arrow_t.display()}", node)

        # `p.elim(h1, h2)` (inference mode)
        if self._is_method_call(node, ".elim"):
            assert isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstCall)
            or_prop = normalize_formula(self.infer_proof(node.funct().funct(), ctx), ctx)
            if not isinstance(or_prop, POr):
                raise ProofError(f".elim requires an Or% witness, got {or_prop.display()}", node)
            handlers = _flatten_tuple_ast(node.param())
            if len(handlers) != 2 or not isinstance(handlers[0], A.AstClosure) or handlers[0].codomain is None:
                raise ProofError(".elim requires 2 closures", node)
            goal = self.ast_to_formula(handlers[0].codomain, ctx)
            self._check_branch_closure(handlers[0], or_prop.left, goal, ctx)
            self._check_branch_closure(handlers[1], or_prop.right, goal, ctx)
            return goal

        # Postfix property calls: `p.sym`, `p.left`, `p.right`, or structure field `ns1.induct` / `h1.presZero`
        if isinstance(node, A.AstCall) and isinstance(node.param(), A.AstLiteral) and node.param().const.startswith("."):
            prop_name = node.param().const
            # Check qualified hypothesis name first (`ns1.induct`, `h1.presZero`, `Nat.induct`)
            if isinstance(node.funct(), A.AstIdentifier):
                qname = f"{node.funct().identifier}{prop_name}"
                qh = ctx.lookup_hyp(qname)
                if qh is not None:
                    return qh
            if prop_name == ".sym":
                p1 = normalize_formula(self.infer_proof(node.funct(), ctx), ctx)
                if not isinstance(p1, PEq):
                    raise ProofError(f".sym requires an equality, got {p1.display()}", node)
                return PEq(p1.rhs, p1.lhs)
            if prop_name == ".left":
                p1 = normalize_formula(self.infer_proof(node.funct(), ctx), ctx)
                if not isinstance(p1, PAnd):
                    raise ProofError(f".left requires an And% proposition, got {p1.display()}", node)
                return p1.left
            if prop_name == ".right":
                p1 = normalize_formula(self.infer_proof(node.funct(), ctx), ctx)
                if not isinstance(p1, PAnd):
                    raise ProofError(f".right requires an And% proposition, got {p1.display()}", node)
                return p1.right

        # Direct call to a proved lemma closure: `natHomUnique(ns1, ns2)` or `endo1Unique(a, b)`
        if isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstIdentifier):
            h = ctx.lookup_hyp(node.funct().identifier)
            if h is not None:
                nh = normalize_formula(h, ctx)
                if isinstance(nh, PForall):
                    args = [self.ast_to_term(a, ctx) for a in _flatten_tuple_ast(node.param())]
                    if len(args) == len(nh.binders):
                        sub = {bn: av for (bn, _), av in zip(nh.binders, args)}
                        return subst_formula(nh.body, sub)

        raise ProofError(f"Cannot infer proposition proved by: {node}", node)

    # --- TLA+ Temporal Logic Proof Rules (Lamport INV1, S4/LTL, LeadsTo, Stutter Refinement) ---

    def _extract_state_pred(self, f: PFormula, var_name: str) -> PTerm:
        """From a formula `P(s)` (or arbitrary body over `s`), return predicate term `P` (or `\\s => body`)."""
        if isinstance(f, PAtomProp) and isinstance(f.term, PApp) and f.term.arg == PVar(var_name):
            return f.term.fn
        return PLam((var_name,), f)

    def _extract_stutter_step(
        self,
        f: PFormula,
        s1_term: PTerm,
        s2_term: PTerm,
        ctx: ProofContext,
    ) -> Optional[Tuple[PTerm, PTerm]]:
        """Extract `(Next_pred, vars_term)` from a stuttering step formula evaluated at `(s1_term, s2_term)`.

        Accepts BOTH:
          1. Compact form: `StepStutter(Next, v)(s1, s2)` or `([Next]_v)(s1, s2)`
          2. Unfolded form: `Next(s1, s2) Or% (v(s2) =% v(s1))` (or `v(s1) =% v(s2)` or `s2 =% s1`)
        Returns None if the step formula does NOT include stuttering invariance!
        """
        # Form 1: compact StepStutter(Next, v)(s1, s2)
        if isinstance(f, PAtomProp) and isinstance(f.term, PApp):
            t = f.term
            if isinstance(t.fn, PApp) and isinstance(t.fn.fn, PVar) and t.fn.fn.name in ("StepStutter", OP_STEP_STUTTER):
                st_args = t.fn.arg.items if isinstance(t.fn.arg, PTuple) else (t.fn.arg,)
                pair = t.arg.items if isinstance(t.arg, PTuple) else (t.arg,)
                if len(st_args) == 2 and len(pair) == 2:
                    if terms_alpha_equiv(normalize_term(pair[0], ctx), normalize_term(s1_term, ctx), ctx) and terms_alpha_equiv(
                        normalize_term(pair[1], ctx), normalize_term(s2_term, ctx), ctx
                    ):
                        return st_args[0], st_args[1]
        # Form 2: explicit unfolded `Next(s1, s2) Or% (v(s2) =% v(s1))`
        if isinstance(f, POr) and isinstance(f.right, PEq):
            act_f, eq_f = f.left, f.right
            # Extract Next from act_f
            next_t: Optional[PTerm] = None
            if isinstance(act_f, PAtomProp) and isinstance(act_f.term, PApp):
                pair = act_f.term.arg.items if isinstance(act_f.term.arg, PTuple) else (act_f.term.arg,)
                if len(pair) == 2 and terms_alpha_equiv(
                    normalize_term(pair[0], ctx), normalize_term(s1_term, ctx), ctx
                ) and terms_alpha_equiv(normalize_term(pair[1], ctx), normalize_term(s2_term, ctx), ctx):
                    next_t = act_f.term.fn
            if next_t is None and isinstance(s1_term, PVar) and isinstance(s2_term, PVar):
                next_t = PLam((s1_term.name, s2_term.name), act_f)
            if next_t is None:
                return None
            # Extract vars from `v(s2) =% v(s1)` or `v(s1) =% v(s2)` or `s2 =% s1`
            ns1 = normalize_term(s1_term, ctx)
            ns2 = normalize_term(s2_term, ctx)
            el = eq_f.lhs
            er = eq_f.rhs
            if isinstance(el, PApp) and isinstance(er, PApp):
                nel_arg = normalize_term(el.arg, ctx)
                ner_arg = normalize_term(er.arg, ctx)
                if terms_alpha_equiv(normalize_term(el.fn, ctx), normalize_term(er.fn, ctx), ctx) and (
                    (terms_alpha_equiv(nel_arg, ns2, ctx) and terms_alpha_equiv(ner_arg, ns1, ctx))
                    or (terms_alpha_equiv(nel_arg, ns1, ctx) and terms_alpha_equiv(ner_arg, ns2, ctx))
                ):
                    return next_t, el.fn
            if (terms_alpha_equiv(normalize_term(el, ctx), ns2, ctx) and terms_alpha_equiv(normalize_term(er, ctx), ns1, ctx)) or (
                terms_alpha_equiv(normalize_term(el, ctx), ns1, ctx) and terms_alpha_equiv(normalize_term(er, ctx), ns2, ctx)
            ):
                return next_t, PLam(("s$id",), PVar("s$id"))
        return None

    def _infer_tla_proof(self, op: str, node: A.AstCall, ctx: ProofContext) -> PFormula:
        args = _flatten_tuple_ast(node.param())

        # --- Lamport Inductive Invariance Rule INV1 ---
        if op == "tlaInv1":
            if len(args) != 2:
                raise ProofError("tlaInv1 requires 2 arguments (base, step)", node)
            base_raw = self.infer_proof(args[0], ctx)
            step_raw = self.infer_proof(args[1], ctx)
            if not isinstance(base_raw, PForall):
                base_raw = normalize_formula(base_raw, ctx)
            if not isinstance(step_raw, PForall):
                step_raw = normalize_formula(step_raw, ctx)
            if not isinstance(base_raw, PForall) or len(base_raw.binders) != 1 or not isinstance(base_raw.body, PImplies):
                raise ProofError(
                    f"tlaInv1 base premise must have shape ∀s:S, Init(s) Implies% Inv(s); got {base_raw.display()}",
                    node,
                )
            if (
                not isinstance(step_raw, PForall)
                or len(step_raw.binders) != 2
                or not isinstance(step_raw.body, PImplies)
                or not isinstance(step_raw.body.ant, PAnd)
            ):
                raise ProofError(
                    f"tlaInv1 step premise must have shape ∀(s, s'):S*S, (Inv(s) And% [Next]_v(s, s')) Implies% Inv(s'); got {step_raw.display()}",
                    node,
                )
            s_name, s_type = base_raw.binders[0]
            s1_name, s1_type = step_raw.binders[0]
            s2_name, s2_type = step_raw.binders[1]
            ns_type = normalize_term(s_type, ctx)
            if not (
                terms_alpha_equiv(normalize_term(s1_type, ctx), ns_type, ctx)
                and terms_alpha_equiv(normalize_term(s2_type, ctx), ns_type, ctx)
            ):
                raise ProofError(
                    f"tlaInv1 state type mismatch: base uses {s_type.display()}, step uses {s1_type.display()} * {s2_type.display()}",
                    node,
                )
            init_pred = self._extract_state_pred(base_raw.body.ant, s_name)
            inv_pred = self._extract_state_pred(base_raw.body.cons, s_name)

            # Verify step pre-state Inv(s1) and post-state Inv(s2) match base's Inv!
            step_ctx = ctx.child()
            step_ctx.var_types[s1_name] = s1_type
            step_ctx.var_types[s2_name] = s2_type
            step_ctx.term_defs[s1_name] = PVar(s1_name)
            step_ctx.term_defs[s2_name] = PVar(s2_name)

            expected_inv_pre = apply_pred_beta(inv_pred, PVar(s1_name))
            expected_inv_post = apply_pred_beta(inv_pred, PVar(s2_name))
            actual_inv_pre = step_raw.body.ant.left
            actual_inv_post = step_raw.body.cons
            if not formulas_alpha_equiv(actual_inv_pre, expected_inv_pre, step_ctx):
                raise ProofError(
                    f"tlaInv1 pre-state invariant mismatch:\n"
                    f"  from base: {expected_inv_pre.display()}\n"
                    f"  in step:   {actual_inv_pre.display()}",
                    node,
                )
            if not formulas_alpha_equiv(actual_inv_post, expected_inv_post, step_ctx):
                raise ProofError(
                    f"tlaInv1 post-state invariant mismatch:\n"
                    f"  expected: {expected_inv_post.display()}\n"
                    f"  in step:  {actual_inv_post.display()}",
                    node,
                )
            # Verify step includes stuttering `[Next]_v`!
            stut = self._extract_stutter_step(step_raw.body.ant.right, PVar(s1_name), PVar(s2_name), step_ctx)
            if stut is None:
                raise ProofError(
                    f"tlaInv1 step premise must guard with a stuttering step [Next]_v(s, s') "
                    f"(or Next(s, s') Or% (v(s') =% v(s))); got {step_raw.body.ant.right.display()}",
                    node,
                )
            next_pred, vars_term = stut
            spec_f = PAnd(PAtomProp(init_pred), PAlways(PStepStutter(next_pred, vars_term)))
            return PImplies(spec_f, PAlways(PAtomProp(inv_pred)))

        # --- Stuttering-Invariant Refinement Mapping ---
        if op == "tlaStutterRefine":
            if len(args) != 3:
                raise ProofError("tlaStutterRefine requires 3 arguments (refMap, initRef, stepRef)", node)
            ref_t = self.ast_to_term(args[0], ctx)
            init_r = self.infer_proof(args[1], ctx)
            step_r = self.infer_proof(args[2], ctx)
            if not isinstance(init_r, PForall):
                init_r = normalize_formula(init_r, ctx)
            if not isinstance(step_r, PForall):
                step_r = normalize_formula(step_r, ctx)
            if not isinstance(init_r, PForall) or len(init_r.binders) != 1 or not isinstance(init_r.body, PImplies):
                raise ProofError(
                    f"tlaStutterRefine initRef must have shape ∀s:ImplS, ImplInit(s) Implies% AbsInit(ref(s)); got {init_r.display()}",
                    node,
                )
            if not isinstance(step_r, PForall) or len(step_r.binders) != 2 or not isinstance(step_r.body, PImplies):
                raise ProofError(
                    f"tlaStutterRefine stepRef must have shape ∀(s, s'):ImplS*ImplS, [ImplNext]_vi(s, s') Implies% [AbsNext]_va(ref(s), ref(s')); got {step_r.display()}",
                    node,
                )
            s_name, s_type = init_r.binders[0]
            s1_name, s1_type = step_r.binders[0]
            s2_name, s2_type = step_r.binders[1]
            sub_ctx = ctx.child()
            sub_ctx.term_defs[s_name] = PVar(s_name)
            sub_ctx.term_defs[s1_name] = PVar(s1_name)
            sub_ctx.term_defs[s2_name] = PVar(s2_name)

            impl_init = self._extract_state_pred(init_r.body.ant, s_name)
            # Check init_r.body.cons is `AbsInit(ref(s))`
            ref_s = normalize_term(apply_term_beta(normalize_term(ref_t, sub_ctx), PVar(s_name)), sub_ctx)
            cons_f = init_r.body.cons
            if not (
                isinstance(cons_f, PAtomProp)
                and isinstance(cons_f.term, PApp)
                and terms_alpha_equiv(normalize_term(cons_f.term.arg, sub_ctx), ref_s, sub_ctx)
            ):
                raise ProofError(
                    f"tlaStutterRefine initRef conclusion must apply AbsInit to {ref_s.display()}; got {cons_f.display()}",
                    node,
                )
            abs_init = cons_f.term.fn

            impl_stut = self._extract_stutter_step(step_r.body.ant, PVar(s1_name), PVar(s2_name), sub_ctx)
            if impl_stut is None:
                raise ProofError(
                    f"tlaStutterRefine stepRef antecedent must be [ImplNext]_vi(s, s'); got {step_r.body.ant.display()}",
                    node,
                )
            ref_s1 = apply_term_beta(normalize_term(ref_t, sub_ctx), PVar(s1_name))
            ref_s2 = apply_term_beta(normalize_term(ref_t, sub_ctx), PVar(s2_name))
            abs_stut = self._extract_stutter_step(step_r.body.cons, ref_s1, ref_s2, sub_ctx)
            if abs_stut is None:
                raise ProofError(
                    f"tlaStutterRefine stepRef conclusion must be [AbsNext]_va(ref(s), ref(s')); got {step_r.body.cons.display()}",
                    node,
                )
            impl_spec = PAnd(PAtomProp(impl_init), PAlways(PStepStutter(impl_stut[0], impl_stut[1])))
            abs_spec = PAnd(PAtomProp(abs_init), PAlways(PStepStutter(abs_stut[0], abs_stut[1])))
            return PImplies(impl_spec, abs_spec)

        # --- Modal S4 / LTL rules ---
        if op == "tlaAlwaysElim":
            if len(args) != 1:
                raise ProofError("tlaAlwaysElim requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PAlways):
                raise ProofError(f"tlaAlwaysElim requires □% P, got {p.display()}", node)
            return p.inner

        if op == "tlaAlwaysIdemp":
            if len(args) != 1:
                raise ProofError("tlaAlwaysIdemp requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PAlways):
                raise ProofError(f"tlaAlwaysIdemp requires □% P, got {p.display()}", node)
            return PAlways(p)

        if op == "tlaAlwaysAnd":
            if len(args) != 2:
                raise ProofError("tlaAlwaysAnd requires 2 arguments (□% P, □% Q)", node)
            p1 = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            p2 = normalize_formula(self.infer_proof(args[1], ctx), ctx)
            if not isinstance(p1, PAlways) or not isinstance(p2, PAlways):
                raise ProofError(f"tlaAlwaysAnd requires two □% formulas, got {p1.display()} and {p2.display()}", node)
            return PAlways(PAnd(p1.inner, p2.inner))

        if op == "tlaAlwaysMono":
            if len(args) != 2:
                raise ProofError("tlaAlwaysMono requires 2 arguments (imp, □% P)", node)
            imp_raw = self.infer_proof(args[0], ctx)
            box_p = normalize_formula(self.infer_proof(args[1], ctx), ctx)
            if not isinstance(box_p, PAlways):
                raise ProofError(f"tlaAlwaysMono second argument must be □% P, got {box_p.display()}", node)
            # Form 1: `□%(P Implies% Q)`
            imp_norm = normalize_formula(imp_raw, ctx)
            if isinstance(imp_norm, PAlways) and isinstance(imp_norm.inner, PImplies):
                if not formulas_alpha_equiv(imp_norm.inner.ant, box_p.inner, ctx):
                    raise ProofError(
                        f"tlaAlwaysMono premise mismatch: {imp_norm.inner.ant.display()} vs {box_p.inner.display()}",
                        node,
                    )
                return PAlways(imp_norm.inner.cons)
            # Form 2: State-level `∀s:S, P(s) Implies% Q(s)`
            if isinstance(imp_raw, PForall) and len(imp_raw.binders) == 1 and isinstance(imp_raw.body, PImplies):
                sn = imp_raw.binders[0][0]
                p_pred = self._extract_state_pred(imp_raw.body.ant, sn)
                q_pred = self._extract_state_pred(imp_raw.body.cons, sn)
                if not formulas_alpha_equiv(PAtomProp(p_pred), box_p.inner, ctx):
                    raise ProofError(
                        f"tlaAlwaysMono state premise mismatch: {p_pred.display()} vs {box_p.inner.display()}",
                        node,
                    )
                return PAlways(PAtomProp(q_pred))
            raise ProofError(
                f"tlaAlwaysMono first argument must be □%(P Implies% Q) or ∀s, P(s) Implies% Q(s); got {imp_norm.display()}",
                node,
            )

        if op == "tlaEventuallyIntro":
            if len(args) != 1:
                raise ProofError("tlaEventuallyIntro requires 1 argument", node)
            return PEventually(self.infer_proof(args[0], ctx))

        if op == "tlaAlwaysToEventually":
            if len(args) != 1:
                raise ProofError("tlaAlwaysToEventually requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PAlways):
                raise ProofError(f"tlaAlwaysToEventually requires □% P, got {p.display()}", node)
            return PEventually(p.inner)

        if op == "tlaAlwaysToEventuallyAlways":
            if len(args) != 1:
                raise ProofError("tlaAlwaysToEventuallyAlways requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PAlways):
                raise ProofError(f"tlaAlwaysToEventuallyAlways requires □% P, got {p.display()}", node)
            return PEventuallyAlways(p.inner)

        if op == "tlaEventuallyAlwaysToAlwaysEventually":
            if len(args) != 1:
                raise ProofError("tlaEventuallyAlwaysToAlwaysEventually requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PEventuallyAlways):
                raise ProofError(f"tlaEventuallyAlwaysToAlwaysEventually requires ◇□% P, got {p.display()}", node)
            return PAlwaysEventually(p.inner)

        if op == "tlaAlwaysEventuallyToEventually":
            if len(args) != 1:
                raise ProofError("tlaAlwaysEventuallyToEventually requires 1 argument", node)
            p = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            if not isinstance(p, PAlwaysEventually):
                raise ProofError(f"tlaAlwaysEventuallyToEventually requires □◇% P, got {p.display()}", node)
            return PEventually(p.inner)

        # --- Progress / LeadsTo (↝%) rules ---
        if op == "tlaLeadsToFromImplies":
            if len(args) != 1:
                raise ProofError("tlaLeadsToFromImplies requires 1 argument", node)
            raw_p = self.infer_proof(args[0], ctx)
            norm_p = normalize_formula(raw_p, ctx)
            if isinstance(norm_p, PAlways) and isinstance(norm_p.inner, PImplies):
                return PLeadsTo(norm_p.inner.ant, norm_p.inner.cons)
            if isinstance(raw_p, PForall) and len(raw_p.binders) == 1 and isinstance(raw_p.body, PImplies):
                sn = raw_p.binders[0][0]
                return PLeadsTo(
                    PAtomProp(self._extract_state_pred(raw_p.body.ant, sn)),
                    PAtomProp(self._extract_state_pred(raw_p.body.cons, sn)),
                )
            raise ProofError(
                f"tlaLeadsToFromImplies requires □%(P Implies% Q) or ∀s, P(s) Implies% Q(s); got {norm_p.display()}",
                node,
            )

        if op == "tlaLeadsToTrans":
            if len(args) != 2:
                raise ProofError("tlaLeadsToTrans requires 2 arguments (P ↝% Q, Q ↝% R)", node)
            pq = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            qr = normalize_formula(self.infer_proof(args[1], ctx), ctx)
            if not isinstance(pq, PLeadsTo) or not isinstance(qr, PLeadsTo):
                raise ProofError(f"tlaLeadsToTrans requires two ↝% formulas, got {pq.display()} and {qr.display()}", node)
            if not formulas_alpha_equiv(pq.right, qr.left, ctx):
                raise ProofError(
                    f"tlaLeadsToTrans middle formula mismatch: {pq.right.display()} vs {qr.left.display()}",
                    node,
                )
            return PLeadsTo(pq.left, qr.right)

        if op == "tlaLeadsToDisj":
            if len(args) != 2:
                raise ProofError("tlaLeadsToDisj requires 2 arguments (P ↝% R, Q ↝% R)", node)
            pr = normalize_formula(self.infer_proof(args[0], ctx), ctx)
            qr = normalize_formula(self.infer_proof(args[1], ctx), ctx)
            if not isinstance(pr, PLeadsTo) or not isinstance(qr, PLeadsTo):
                raise ProofError(f"tlaLeadsToDisj requires two ↝% formulas, got {pr.display()} and {qr.display()}", node)
            if not formulas_alpha_equiv(pr.right, qr.right, ctx):
                raise ProofError(
                    f"tlaLeadsToDisj target mismatch: {pr.right.display()} vs {qr.right.display()}",
                    node,
                )
            return PLeadsTo(POr(pr.left, qr.left), pr.right)

        raise ProofError(f"Unknown TLA+ proof combinator: {op}", node)

    def _check_struct_extensional_eq(self, lhs: PTerm, rhs: PTerm, ctx: ProofContext) -> bool:
        """Verify `@(s1 =% s2)` for two values of the same Structure type when all
        non-Prop data fields have proven equalities in `ctx.all_known_eqs()`
        (Prop fields are equal automatically by proof irrelevance!)."""
        # Determine structure schema from either lhs or rhs's declared type
        st_type: Optional[PTerm] = None
        if isinstance(lhs, PVar):
            st_type = ctx.lookup_var_type(lhs.name)
        if st_type is None and isinstance(rhs, PVar):
            st_type = ctx.lookup_var_type(rhs.name)
        if st_type is None and isinstance(rhs, PStructVal):
            st_type = rhs.struct_type
        if st_type is None:
            return False

        if isinstance(st_type, PVar):
            sname, sargs = st_type.name, ()
        elif isinstance(st_type, PApp) and isinstance(st_type.fn, PVar):
            sname = st_type.fn.name
            sargs = st_type.arg.items if isinstance(st_type.arg, PTuple) else (st_type.arg,)
        else:
            return False

        fields = self._all_schema_fields(sname, sargs, ctx)
        data_fields = [fname for fname, _, is_prop, _ in fields if not is_prop]
        if not data_fields:
            return False

        known = [(normalize_term(a, ctx), normalize_term(b, ctx)) for a, b in ctx.all_known_eqs()]
        for df in data_fields:
            fl = normalize_term(PField(lhs, df), ctx)
            fr = normalize_term(PField(rhs, df), ctx)
            if terms_alpha_equiv(fl, fr, ctx):
                continue
            # Also match `Iso.to(lhs.iso) =% Iso.to(rhs.iso)` for `iso` fields!
            matched = False
            for ka, kb in known:
                if (terms_alpha_equiv(ka, fl, ctx) and terms_alpha_equiv(kb, fr, ctx)) or (
                    terms_alpha_equiv(kb, fl, ctx) and terms_alpha_equiv(ka, fr, ctx)
                ):
                    matched = True
                    break
                if df == "iso" and isinstance(ka, PApp) and isinstance(kb, PApp):
                    if isinstance(ka.fn, PField) and ka.fn.name == "to" and isinstance(kb.fn, PField) and kb.fn.name == "to":
                        if (
                            terms_alpha_equiv(ka.arg, fl, ctx)
                            and terms_alpha_equiv(kb.arg, fr, ctx)
                        ) or (
                            terms_alpha_equiv(kb.arg, fl, ctx)
                            and terms_alpha_equiv(ka.arg, fr, ctx)
                        ):
                            matched = True
                            break
            if not matched:
                return False
        return True


def check_ast_proofs(root: A.AstClosure) -> ProofReport:
    return ProofChecker().check_file_ast(root)
