# wuniverse.py -- mugen-style Universe Level Expressions, Displacement Solver,
# and First-Pass AST Universe Checker for Wombat4 (docs/techSpec.typ, Appendix B).

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple, Union


# ============================================================================
# 1. Structured Universe Level Expressions (LevelExpr)
# ============================================================================

class LevelParseError(ValueError):
    """Raised when a universe-level annotation suffix is syntactically invalid."""


class LevelExpr:
    """Base class for parsed universe-level / mugen displacement expressions."""


@dataclass(frozen=True)
class LevelConst(LevelExpr):
    """Absolute non-negative universe level: ↑0, ^^1, ²."""
    value: int

    def __str__(self) -> str:
        return str(self.value)


@dataclass(frozen=True)
class LevelVar(LevelExpr):
    """Universe level variable reference or binder: ↑u, ↑`u, ↑``u."""
    name: str
    binder: str = "ref"  # "ref" | "new" | "free"

    def __str__(self) -> str:
        if self.binder == "new":
            return f"`{self.name}"
        if self.binder == "free":
            return f"``{self.name}"
        return self.name


@dataclass(frozen=True)
class LevelShift(LevelExpr):
    """mugen displacement / shift: ↑+1 (base=None), ↑+d (base=None), ↑(u+1)."""
    base: Optional[LevelExpr]
    offset: Union[int, str]  # non-negative int or variable name

    def __str__(self) -> str:
        if self.base is None:
            return f"+{self.offset}"
        return f"({self.base}+{self.offset})"


@dataclass(frozen=True)
class LevelJoin(LevelExpr):
    """Least upper bound of universe levels: ↑(u ⊔ v)."""
    terms: Tuple[LevelExpr, ...]

    def __str__(self) -> str:
        return "(" + " ⊔ ".join(str(t) for t in self.terms) + ")"


@dataclass(frozen=True)
class LevelTuple(LevelExpr):
    """Multi-level tuple instantiation: ↑(1, 0) (e.g. locally small Category↑(1, 0))."""
    items: Tuple[LevelExpr, ...]

    def __str__(self) -> str:
        return "(" + ", ".join(str(i) for i in self.items) + ")"


_SUPERSCRIPT_MAP = str.maketrans("⁰¹²³⁴⁵⁶⁷⁸⁹", "0123456789")


def format_level_suffix(expr: LevelExpr) -> str:
    """Render a LevelExpr as a canonical Wombat4 `↑...` suffix."""
    s = str(expr)
    return f"↑{s}"


def _split_top_level(text: str, sep: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    start = 0
    i = 0
    while i < len(text):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                raise LevelParseError(f"Unmatched ')' in universe annotation '{text}'")
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i].strip())
            i += len(sep)
            start = i
            continue
        i += 1
    if depth != 0:
        raise LevelParseError(f"Unclosed '(' in universe annotation '{text}'")
    parts.append(text[start:].strip())
    return parts


def _parse_level_body(body: str) -> LevelExpr:
    body = body.strip()
    if not body:
        raise LevelParseError("Empty universe level annotation")

    # Strip matching outer parentheses
    while body.startswith("(") and body.endswith(")"):
        # Verify the opening '(' matches the final ')'
        depth = 0
        matched_outer = True
        for idx, ch in enumerate(body):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx < len(body) - 1:
                    matched_outer = False
                    break
        if matched_outer and depth == 0:
            inner = body[1:-1].strip()
            # Check for multi-level tuple inside parens: (1, 0)
            tuple_parts = _split_top_level(inner, ",")
            if len(tuple_parts) > 1:
                return LevelTuple(tuple(_parse_level_body(p) for p in tuple_parts))
            body = inner
        else:
            break

    # Multi-level tuple without outer parens (defensive)
    tuple_parts = _split_top_level(body, ",")
    if len(tuple_parts) > 1:
        return LevelTuple(tuple(_parse_level_body(p) for p in tuple_parts))

    # Join: u ⊔ v
    join_parts = _split_top_level(body, "⊔")
    if len(join_parts) > 1:
        return LevelJoin(tuple(_parse_level_body(p) for p in join_parts))

    # Leading '+' -> relative mugen displacement: +1, +d
    if body.startswith("+"):
        rest = body[1:].strip()
        if not rest:
            raise LevelParseError(f"Missing offset after '+' in '{body}'")
        if rest.isdigit():
            return LevelShift(base=None, offset=int(rest))
        if rest[0].isalpha() or rest[0] == "_":
            return LevelShift(base=None, offset=rest)
        raise LevelParseError(f"Invalid displacement offset '{rest}' in '{body}'")

    # Infix '+' -> shift of base expression: u + 1, (u ⊔ v) + 1
    plus_parts = _split_top_level(body, "+")
    if len(plus_parts) > 1:
        expr = _parse_level_body(plus_parts[0])
        for part in plus_parts[1:]:
            if not part:
                raise LevelParseError(f"Missing shift term after '+' in '{body}'")
            if part.isdigit():
                offset: Union[int, str] = int(part)
            elif part[0].isalpha() or part[0] == "_":
                offset = part
            else:
                raise LevelParseError(f"Invalid shift term '{part}' in '{body}'")
            expr = LevelShift(base=expr, offset=offset)
        return expr

    # Constant non-negative integer
    if body.isdigit():
        return LevelConst(int(body))

    # Variable binder / reference: ``u, `u, u
    if body.startswith("``"):
        name = body[2:]
        if not name:
            raise LevelParseError(f"Missing variable name in '{body}'")
        return LevelVar(name=name, binder="free")
    if body.startswith("`"):
        name = body[1:]
        if not name:
            raise LevelParseError(f"Missing variable name in '{body}'")
        return LevelVar(name=name, binder="new")
    if body[0].isalpha() or body[0] == "_":
        return LevelVar(name=body, binder="ref")

    raise LevelParseError(f"Unrecognized universe level expression '{body}'")


def parse_level_annot(raw: str) -> LevelExpr:
    """Parse a raw lexer universe suffix (`↑...`, `^^...`, or superscript digits)."""
    if not raw:
        raise LevelParseError("Empty universe suffix")
    if raw.startswith("↑"):
        return _parse_level_body(raw[1:])
    if raw.startswith("^^"):
        return _parse_level_body(raw[2:])
    if all(ch in "⁰¹²³⁴⁵⁶⁷⁸⁹" for ch in raw):
        return LevelConst(int(raw.translate(_SUPERSCRIPT_MAP)))
    raise LevelParseError(f"Invalid universe suffix '{raw}'")


# ============================================================================
# 2. mugen-Style Weighted Difference & Join Constraint Solver
# ============================================================================

@dataclass(frozen=True)
class ConstraintEdge:
    """Weighted inequality: src + weight <= dst."""
    src: int
    dst: int
    weight: int
    reason: str = ""


class UniverseCycleError(Exception):
    """Raised when universe constraints contain a strictly positive cycle (paradox)."""

    def __init__(self, cycle_edges: List[Tuple[str, str, int, str]]) -> None:
        self.cycle_edges = cycle_edges
        total = sum(w for _, _, w, _ in cycle_edges)
        lines = [f"Universe cycle (paradox) detected (total shift +{total} > 0):"]
        for src_name, dst_name, weight, reason in cycle_edges:
            op = f"+ {weight}" if weight >= 0 else f"- {-weight}"
            suffix = f"  [{reason}]" if reason else ""
            lines.append(f"  {src_name} {op} <= {dst_name}{suffix}")
        super().__init__("\n".join(lines))


@dataclass(frozen=True)
class DisplacementSignature:
    """Generalized mugen displacement signature for a polymorphic definition.

    Stores a list of parameter slots (usually 1 for single-shift default, or
    multiple for explicit multi-level definitions like Category↑(1, 0)) together
    with internal relative edges between them.
    """
    param_names: Tuple[str, ...]
    internal_edges: Tuple[Tuple[int, int, int, str], ...]  # (slot_i, slot_j, weight, reason)
    min_consts: Tuple[Tuple[int, int, str], ...] = ()       # (slot_i, min_val, reason)


class MugenSolver:
    """Lightweight mugen difference-constraint & join universe solver.

    Node 0 is the distinguished constant level ZERO (0).
    Every allocated metavariable v automatically satisfies ZERO + 0 <= v (non-negative).
    Every edge (u, v, w) encodes `u + w <= v`.
    """

    ZERO: int = 0

    def __init__(self) -> None:
        self._names: List[str] = ["0"]
        self._edges: List[ConstraintEdge] = []
        self._named_vars: Dict[str, int] = {}

    @property
    def num_vars(self) -> int:
        return len(self._names)

    def var_name(self, vid: int) -> str:
        return self._names[vid]

    def fresh(self, label: Optional[str] = None) -> int:
        vid = len(self._names)
        self._names.append(label if label is not None else f"u{vid}")
        # Every universe level is non-negative: 0 <= vid
        self._edges.append(ConstraintEdge(self.ZERO, vid, 0, f"non-neg({self._names[vid]})"))
        return vid

    def get_named(self, name: str, fresh: bool = False) -> int:
        if fresh or name not in self._named_vars:
            vid = self.fresh(name)
            self._named_vars[name] = vid
            return vid
        return self._named_vars[name]

    def add_leq(self, lhs: int, rhs: int, offset: int = 0, reason: str = "") -> None:
        """Add constraint: lhs + offset <= rhs."""
        self._edges.append(ConstraintEdge(lhs, rhs, offset, reason))

    def add_lt(self, lhs: int, rhs: int, reason: str = "") -> None:
        """Add strict constraint: lhs + 1 <= rhs (lhs < rhs)."""
        self.add_leq(lhs, rhs, offset=1, reason=reason)

    def add_eq(self, lhs: int, rhs: int, reason: str = "") -> None:
        """Add equality constraint: lhs == rhs."""
        if lhs == rhs:
            return
        self.add_leq(lhs, rhs, 0, reason)
        self.add_leq(rhs, lhs, 0, reason)

    def add_const_leq(self, k: int, rhs: int, reason: str = "") -> None:
        """Add constraint: k <= rhs."""
        self.add_leq(self.ZERO, rhs, offset=k, reason=reason)

    def add_leq_const(self, lhs: int, k: int, reason: str = "") -> None:
        """Add constraint: lhs <= k."""
        self.add_leq(lhs, self.ZERO, offset=-k, reason=reason)

    def add_eq_const(self, vid: int, k: int, reason: str = "") -> None:
        """Pin variable to exact constant level: vid == k."""
        self.add_const_leq(k, vid, reason)
        self.add_leq_const(vid, k, reason)

    def make_const(self, k: int, reason: str = "") -> int:
        """Allocate a variable pinned to constant k."""
        if k == 0:
            return self.ZERO
        v = self.fresh(f"const({k})")
        self.add_eq_const(v, k, reason or f"={k}")
        return v

    def make_succ(self, base: int, offset: int = 1, reason: str = "") -> int:
        """Allocate a variable v representing base + offset (exact)."""
        if offset == 0:
            return base
        v = self.fresh(f"({self.var_name(base)}+{offset})")
        self.add_leq(base, v, offset=offset, reason=reason or f"+{offset}")
        self.add_leq(v, base, offset=-offset, reason=reason or f"-{offset}")
        return v

    def make_join(self, terms: Sequence[int], reason: str = "") -> int:
        """Allocate a variable v >= max(terms) (minimized to max(terms) in solve_minimal)."""
        uniq = list(dict.fromkeys(terms))
        if not uniq:
            return self.ZERO
        if len(uniq) == 1:
            return uniq[0]
        label = "(" + "⊔".join(self.var_name(t) for t in uniq) + ")"
        v = self.fresh(label)
        for t in uniq:
            self.add_leq(t, v, 0, reason or f"join({self.var_name(t)})")
        return v

    def eval_level_expr(
        self,
        expr: LevelExpr,
        env: Dict[str, int],
        base_for_relative: Optional[int] = None,
        reason: str = "",
    ) -> int:
        """Lower a parsed LevelExpr into a solver variable ID."""
        if isinstance(expr, LevelConst):
            return self.make_const(expr.value, reason=reason or f"↑{expr.value}")
        if isinstance(expr, LevelVar):
            if expr.binder == "new":
                vid = self.fresh(expr.name)
                env[expr.name] = vid
                return vid
            if expr.binder == "free":
                if expr.name not in env:
                    env[expr.name] = self.fresh(expr.name)
                return env[expr.name]
            if expr.name in env:
                return env[expr.name]
            # Implicitly allocate unknown level variable if referenced directly
            vid = self.get_named(expr.name)
            env[expr.name] = vid
            return vid
        if isinstance(expr, LevelShift):
            if expr.base is None:
                base_vid = base_for_relative if base_for_relative is not None else self.fresh("base")
            else:
                base_vid = self.eval_level_expr(expr.base, env, base_for_relative, reason)
            if isinstance(expr.offset, int):
                return self.make_succ(base_vid, expr.offset, reason=reason or f"shift(+{expr.offset})")
            # Symbolic displacement `+d`: require base_vid <= result and d <= result
            d_vid = env.get(expr.offset)
            if d_vid is None:
                d_vid = self.get_named(expr.offset)
                env[expr.offset] = d_vid
            res = self.fresh(f"({self.var_name(base_vid)}+{expr.offset})")
            self.add_leq(base_vid, res, 0, reason or f"shift(+{expr.offset})")
            self.add_leq(d_vid, res, 0, reason or f"shift(+{expr.offset})")
            return res
        if isinstance(expr, LevelJoin):
            term_vids = [self.eval_level_expr(t, env, base_for_relative, reason) for t in expr.terms]
            return self.make_join(term_vids, reason=reason)
        if isinstance(expr, LevelTuple):
            # When evaluated as a single level, take the join of tuple components
            item_vids = [self.eval_level_expr(i, env, base_for_relative, reason) for i in expr.items]
            return self.make_join(item_vids, reason=reason)
        raise TypeError(f"Unsupported LevelExpr: {expr!r}")

    def generalize(self, param_vars: Sequence[int]) -> DisplacementSignature:
        """Capture relative constraints among `param_vars` as a reusable mugen signature."""
        # First check satisfiability so inconsistent definitions fail early
        self.solve_minimal()
        slot_of = {vid: i for i, vid in enumerate(param_vars)}
        internal: List[Tuple[int, int, int, str]] = []
        min_consts: List[Tuple[int, int, str]] = []
        for e in self._edges:
            if e.src in slot_of and e.dst in slot_of:
                internal.append((slot_of[e.src], slot_of[e.dst], e.weight, e.reason))
            elif e.src == self.ZERO and e.dst in slot_of and e.weight > 0:
                min_consts.append((slot_of[e.dst], e.weight, e.reason))
        names = tuple(self.var_name(v) for v in param_vars)
        return DisplacementSignature(
            param_names=names,
            internal_edges=tuple(internal),
            min_consts=tuple(min_consts),
        )

    def instantiate(
        self,
        sig: DisplacementSignature,
        annot: Optional[LevelExpr] = None,
        env: Optional[Dict[str, int]] = None,
        label_prefix: str = "",
        reason: str = "",
    ) -> List[int]:
        """Instantiate a generalized mugen signature with optional explicit annotation."""
        local_env = env if env is not None else {}
        fresh_slots = [
            self.fresh(f"{label_prefix}{name}" if label_prefix else name)
            for name in sig.param_names
        ]
        for i, j, w, r in sig.internal_edges:
            self.add_leq(fresh_slots[i], fresh_slots[j], w, r or reason)
        for i, min_k, r in sig.min_consts:
            self.add_const_leq(min_k, fresh_slots[i], r or reason)

        if annot is not None and fresh_slots:
            if isinstance(annot, LevelTuple):
                if len(annot.items) != len(fresh_slots):
                    raise LevelParseError(
                        f"Expected {len(fresh_slots)} universe level(s) for '{label_prefix}', "
                        f"got {len(annot.items)} in {format_level_suffix(annot)}"
                    )
                for slot_vid, item in zip(fresh_slots, annot.items):
                    target = self.eval_level_expr(item, local_env, reason=reason)
                    self.add_eq(slot_vid, target, reason=reason or f"explicit {format_level_suffix(item)}")
            elif isinstance(annot, LevelShift) and annot.base is None:
                # Single-shift mugen displacement: shift every parameter slot by +offset
                if isinstance(annot.offset, int):
                    for slot_vid in fresh_slots:
                        self.add_const_leq(annot.offset, slot_vid, reason=reason or f"shift(+{annot.offset})")
                else:
                    d_vid = self.eval_level_expr(LevelVar(annot.offset), local_env, reason=reason)
                    for slot_vid in fresh_slots:
                        self.add_leq(d_vid, slot_vid, 0, reason=reason or f"shift(+{annot.offset})")
            else:
                # Pin primary parameter slot (single-shift default); other slots follow via internal_edges
                target = self.eval_level_expr(annot, local_env, reason=reason)
                self.add_eq(fresh_slots[0], target, reason=reason or f"explicit {format_level_suffix(annot)}")
        return fresh_slots

    def solve_minimal(self) -> Dict[int, int]:
        """Solve all constraints via Bellman-Ford longest paths.

        Returns the unique componentwise-minimal non-negative integer assignment.
        Raises UniverseCycleError if any strictly positive cycle exists.
        """
        n = len(self._names)
        dist: List[int] = [0] * n
        pred: List[Optional[ConstraintEdge]] = [None] * n

        # Relax |V| - 1 times
        for _ in range(n - 1):
            changed = False
            for e in self._edges:
                cand = dist[e.src] + e.weight
                if cand > dist[e.dst]:
                    dist[e.dst] = cand
                    pred[e.dst] = e
                    changed = True
            if not changed:
                break

        # Detect any strictly positive cycle on iteration |V|
        for e in self._edges:
            if dist[e.src] + e.weight > dist[e.dst]:
                pred[e.dst] = e
                cycle_edges = self._extract_cycle(e.dst, pred, n)
                raise UniverseCycleError(cycle_edges)

        # Also check if ZERO itself was pushed > 0 (cycle passing through ZERO)
        if dist[self.ZERO] > 0:
            cycle_edges = self._extract_cycle(self.ZERO, pred, n)
            raise UniverseCycleError(cycle_edges)

        return {vid: dist[vid] for vid in range(n)}

    def _extract_cycle(
        self,
        start: int,
        pred: List[Optional[ConstraintEdge]],
        n: int,
    ) -> List[Tuple[str, str, int, str]]:
        # Step backwards n times to guarantee landing inside the cycle
        curr = start
        for _ in range(n):
            pe = pred[curr]
            if pe is None:
                break
            curr = pe.src

        # Walk around the cycle until returning to `curr`
        cycle_rev: List[ConstraintEdge] = []
        seen: Dict[int, int] = {}
        node = curr
        while node not in seen:
            seen[node] = len(cycle_rev)
            pe = pred[node]
            if pe is None:
                break
            cycle_rev.append(pe)
            node = pe.src

        if node in seen:
            cycle_edges = list(reversed(cycle_rev[seen[node]:]))
        else:
            cycle_edges = list(reversed(cycle_rev))

        return [
            (self.var_name(e.src), self.var_name(e.dst), e.weight, e.reason)
            for e in cycle_edges
        ]


# ============================================================================
# 3. First-Pass AST Universe Checker (Appendix B Rules)
# ============================================================================

# Small Topos E objects (size 0): ground types, Empty, Prop (Ω), $Top (⊤), $Bottom (⊥).
GROUND_TYPES = frozenset({
    "Empty", "Prop", "$Top", "$Bottom",
    "Unit", "Atom", "Bool", "String", "Nat", "Int", "Rational", "Real",
    "TimeOrder", "PosNat", "Nat64",
})

# Large Class-level classifiers (enforcing strict stratification: member < classifier).
#   - `Type`  : size 1 (classifies small objects of the topos E at size 0; Type : Class)
#   - `Class` : floating size >= 2 (default Class = Class¹ has size 2, classifying size-1
#               large objects like `Type` and `Monoid`; Class↑+1 = Class² has size 3, etc.)
LARGE_CLASSIFIERS = frozenset({"Type", "Class"})
CLASS_LEVEL_BUILTINS = frozenset({"Any", "StructureType", "QuotientType", "UnionType", "IntersectionType"})
LEVEL_PRESERVING_CONTAINERS = frozenset({"List", "MultiSet", "Set", "Vector", "Assignable", "Total"})


@dataclass
class UniverseCheckResult:
    """Result of universe checking an AST."""
    solver: MugenSolver
    solution: Dict[int, int]
    node_levels: Dict[int, int]           # id(AstNode) -> solved universe level
    binding_levels: Dict[str, int]        # top-level identifier -> solved level
    binding_sigs: Dict[str, DisplacementSignature]


class AstUniverseChecker:
    """Walks a Wombat4 AST, collects mugen universe constraints, and solves them.

    Enforces Appendix B (Option A: predicative Prop↑ℓ isa Type↑ℓ, cumulative
    Type↑ℓ isa Type↑(ℓ+1), uniform explicit annotations on identifiers/operators,
    auto-generalization for polymorphic definitions, minimal-0 ground defaulting).
    """

    def __init__(self) -> None:
        self.solver = MugenSolver()
        self.node_vars: Dict[int, int] = {}
        self.binding_vars: Dict[str, int] = {}
        self.binding_sigs: Dict[str, DisplacementSignature] = {}
        self.level_env: Dict[str, int] = {}
        self._init_builtins()

    def _init_builtins(self) -> None:
        # Category is a locally small category: Ob : Class (index >= 1), Hom : Type (index >= 0)
        cat_ob = self.solver.fresh("Cat.ob")
        cat_hom = self.solver.fresh("Cat.hom")
        self.solver.add_const_leq(1, cat_ob, "Category.Ob : Class")
        self.solver.add_leq(cat_hom, cat_ob, 0, "Category(hom <= ob)")
        self.binding_sigs["Category"] = self.solver.generalize([cat_ob, cat_hom])

        # SmallCategory is an internal category in E: Ob : Type (index 0), Hom : Type (index 0)
        sc_ob = self.solver.fresh("SmallCat.ob")
        sc_hom = self.solver.fresh("SmallCat.hom")
        self.solver.add_leq(sc_hom, sc_ob, 0, "SmallCategory(hom <= ob)")
        self.binding_sigs["SmallCategory"] = self.solver.generalize([sc_ob, sc_hom])

    def _record(self, node: object, vid: int) -> int:
        self.node_vars[id(node)] = vid
        return vid

    def _apply_explicit_annot(
        self,
        node: object,
        vid: int,
        reason: str = "",
    ) -> int:
        annot: Optional[LevelExpr] = getattr(node, "level_annot", None)
        if annot is None:
            return vid
        if isinstance(annot, LevelShift) and annot.base is None:
            shifted = self.solver.eval_level_expr(annot, self.level_env, base_for_relative=vid, reason=reason)
            return shifted
        target = self.solver.eval_level_expr(annot, self.level_env, base_for_relative=vid, reason=reason)
        self.solver.add_eq(vid, target, reason=reason or f"explicit {format_level_suffix(annot)}")
        return vid

    def check(self, root: object) -> UniverseCheckResult:
        import wast as A
        # File-level parse_file wraps the module body in an anonymous AstClosure;
        # visit its body directly in self.binding_vars so top-level definitions are exposed.
        if isinstance(root, A.AstClosure) and root.domain is None:
            v = self._visit(root.expr, self.binding_vars)
            self._record(root, v)
        else:
            self._visit(root, self.binding_vars)
        solution = self.solver.solve_minimal()
        node_levels = {nid: solution[vid] for nid, vid in self.node_vars.items()}
        binding_levels = {name: solution[vid] for name, vid in self.binding_vars.items()}
        return UniverseCheckResult(
            solver=self.solver,
            solution=solution,
            node_levels=node_levels,
            binding_levels=binding_levels,
            binding_sigs=dict(self.binding_sigs),
        )

    def _op_name_of_call(self, call_node: object) -> Optional[str]:
        import wast as A
        if not isinstance(call_node, A.AstCall):
            return None
        fn = call_node.funct()
        if isinstance(fn, A.AstIdentifier):
            return fn.identifier
        return None

    def _is_type_expr(self, node: object) -> bool:
        """Heuristic identifying expressions whose values are themselves Types."""
        import wast as A
        if isinstance(node, A.AstStructureType):
            return True
        if isinstance(node, A.AstIdentifier):
            name = node.identifier
            return (
                name in LARGE_CLASSIFIERS
                or name in CLASS_LEVEL_BUILTINS
                or name in GROUND_TYPES
                or name in self.binding_sigs
            )
        if isinstance(node, A.AstCall):
            op_name = self._op_name_of_call(node)
            if op_name is not None and any(
                sym in op_name
                for sym in ("=>>", "=>", "<=>>", "<<=>>", "~>", "~>>", '"*"', '"∪"', '"∩"', '"//"')
            ):
                return True
        return False

    def _visit(self, node: object, scope: Dict[str, int]) -> int:
        import wast as A

        if isinstance(node, A.AstLiteral):
            # Ground literals live at level 0
            return self._record(node, self._apply_explicit_annot(node, self.solver.ZERO, "literal"))

        if isinstance(node, (A.AstClParam, A.AstClRslt, A.AstUnderscoreId)):
            v = self.solver.fresh(str(node))
            return self._record(node, self._apply_explicit_annot(node, v, str(node)))

        if isinstance(node, A.AstNewFreeIdentifier):
            v = scope.get(node.identifier)
            if v is None:
                v = self.solver.fresh(f"``{node.identifier}")
                scope[node.identifier] = v
            return self._record(node, self._apply_explicit_annot(node, v, f"``{node.identifier}"))

        if isinstance(node, A.AstNewIdentifier):
            v = self.solver.fresh(f"`{node.identifier}")
            scope[node.identifier] = v
            return self._record(node, self._apply_explicit_annot(node, v, f"`{node.identifier}"))

        if isinstance(node, A.AstIdentifier):
            name = node.identifier
            annot: Optional[LevelExpr] = getattr(node, "level_annot", None)
            if name in GROUND_TYPES:
                v = self.solver.ZERO
                if annot is not None:
                    target = self.solver.eval_level_expr(annot, self.level_env, reason=f"{name}{format_level_suffix(annot)}")
                    self.solver.add_eq(v, target, reason=f"{name} is ground Type↑0")
                return self._record(node, v)

            if name == "Type":
                # `Type` is the Class of small types (objects of the topos E).
                # Its own size is 1 (unless shifted explicitly with ↑k -> size k+1).
                idx = self.solver.fresh("Type.idx")
                if annot is not None:
                    if isinstance(annot, LevelShift) and annot.base is None:
                        shifted = self.solver.eval_level_expr(annot, self.level_env, base_for_relative=self.solver.ZERO, reason="Type")
                        self.solver.add_eq(idx, shifted, reason=f"Type{format_level_suffix(annot)}")
                    else:
                        target = self.solver.eval_level_expr(annot, self.level_env, reason=f"Type{format_level_suffix(annot)}")
                        self.solver.add_eq(idx, target, reason=f"Type{format_level_suffix(annot)}")
                else:
                    self.solver.add_eq_const(idx, 0, reason="Type classifies size-0 topos objects")
                return self._record(node, self.solver.make_succ(idx, 1, reason="Type : Class"))

            if name == "Class":
                # `Class` floats smoothly via mugen (default Class = Class¹ classifies size-1
                # large collections like Type/Monoid, so Class itself has size 2; Class↑+1 = Class²
                # has size 3, classifying Class and Category).
                idx = self.solver.fresh("Class.idx")
                if annot is not None:
                    if isinstance(annot, LevelShift) and annot.base is None:
                        base_one = self.solver.make_const(1, "Class base=1")
                        shifted = self.solver.eval_level_expr(annot, self.level_env, base_for_relative=base_one, reason="Class")
                        self.solver.add_eq(idx, shifted, reason=f"Class{format_level_suffix(annot)}")
                    else:
                        target = self.solver.eval_level_expr(annot, self.level_env, reason=f"Class{format_level_suffix(annot)}")
                        self.solver.add_eq(idx, target, reason=f"Class{format_level_suffix(annot)}")
                else:
                    self.solver.add_eq_const(idx, 1, reason="Class classifies size-1 large collections")
                return self._record(node, self.solver.make_succ(idx, 1, reason="Class : Class↑+1"))

            if name in CLASS_LEVEL_BUILTINS:
                v = self.solver.make_const(1, f"{name} : Class")
                return self._record(node, self._apply_explicit_annot(node, v, name))

            if name in self.binding_sigs:
                slots = self.solver.instantiate(
                    self.binding_sigs[name],
                    annot=annot,
                    env=self.level_env,
                    label_prefix=f"{name}.",
                    reason=f"instantiate {name}",
                )
                top = self.solver.make_join(slots, reason=f"join({name})")
                # Builtin category signatures store (ob_idx, hom_idx) so Category↑(1, 0)
                # has size ob_idx + 1 = 2; user-defined Structures already store their exact size.
                if name in ("Category", "SmallCategory"):
                    return self._record(node, self.solver.make_succ(top, 1, reason=f"{name} : Class↑(ℓ+1)"))
                return self._record(node, top)

            if name in scope:
                v = scope[name]
                if annot is not None:
                    # Polymorphic shift/explicit instantiation of local/global binding
                    target = self.solver.eval_level_expr(annot, self.level_env, base_for_relative=v, reason=name)
                    return self._record(node, target)
                return self._record(node, v)

            v = self.solver.fresh(name)
            return self._record(node, self._apply_explicit_annot(node, v, name))

        if isinstance(node, A.AstTuple):
            if not node.members:
                return self._record(node, self.solver.ZERO)
            member_vids = [self._visit(m, scope) for m in node.members]
            v = self.solver.make_join(member_vids, reason="tuple")
            return self._record(node, self._apply_explicit_annot(node, v, "tuple"))

        if isinstance(node, A.AstSemicolon):
            last_v = self.solver.ZERO
            for stmt in node.stmts:
                last_v = self._visit(stmt, scope)
            return self._record(node, last_v)

        if isinstance(node, A.AstSuccessTarget):
            v = self._visit(node.expr, scope)
            return self._record(node, v)

        if isinstance(node, A.AstEqual):
            # Binding definition: `x = rhs` or `(x : T) = rhs`
            lhs_v = self._visit(node.lhs, scope)
            rhs_v = self._visit(node.rhs, scope)
            # If LHS is a typed declaration `(x : T)` or bare `` `x ``, tie levels coherently
            if isinstance(node.lhs, A.AstNewIdentifier):
                self.solver.add_eq(lhs_v, rhs_v, reason=f"def {node.lhs.identifier}")
                # Remember top-level definitions for polymorphic reuse
                if isinstance(node.rhs, A.AstStructureType) and node.lhs.identifier not in (
                    "Category",
                    "SmallCategory",
                ):
                    self.binding_sigs[node.lhs.identifier] = self.solver.generalize([rhs_v])
            else:
                self.solver.add_leq(rhs_v, lhs_v, 0, reason="eq/unify cumulativity")
            return self._record(node, lhs_v)

        if isinstance(node, A.AstStructureType):
            child_scope = dict(scope)
            field_vids: List[int] = []
            if node.parent_expr is not None:
                field_vids.append(self._visit(node.parent_expr, scope))
            stmts = node.body.stmts if isinstance(node.body, A.AstSemicolon) else (node.body,)
            for stmt in stmts:
                sv = self._visit(stmt, child_scope)
                # In a dependent record < : f : F ; >, the structure's universe is the join
                # of the universes of its field TYPES F (not just the value levels of f).
                op_name = self._op_name_of_call(stmt)
                if op_name is not None and '":"' in op_name and isinstance(stmt, A.AstCall):
                    args = stmt.param().members if isinstance(stmt.param(), A.AstTuple) else (stmt.param(),)
                    if len(args) >= 2 and id(args[-1]) in self.node_vars:
                        field_vids.append(self.node_vars[id(args[-1])])
                        continue
                field_vids.append(sv)
            v = self.solver.make_join(field_vids, reason="structure")
            return self._record(node, self._apply_explicit_annot(node, v, "structure"))

        if isinstance(node, A.AstClosure):
            child_scope = dict(scope)
            parts: List[int] = []
            if node.domain is not None:
                parts.append(self._visit(node.domain, child_scope))
            if node.codomain is not None:
                parts.append(self._visit(node.codomain, child_scope))
            parts.append(self._visit(node.expr, child_scope))
            v = self.solver.make_join(parts, reason="closure")
            if node.arrow is not None:
                v = self._apply_explicit_annot(node.arrow, v, f"closure arrow {node.arrow}")
            return self._record(node, self._apply_explicit_annot(node, v, "closure"))

        if isinstance(node, A.AstForeach):
            child_scope = dict(scope)
            parts = [self._visit(b, child_scope) for b in node.bindings]
            parts.append(self._visit(node.body, child_scope))
            v = self.solver.make_join(parts, reason="foreach")
            return self._record(node, self._apply_explicit_annot(node, v, "foreach"))

        if isinstance(node, A.AstStreamGen):
            child_scope = dict(scope)
            parts = []
            if node.elem_type is not None:
                parts.append(self._visit(node.elem_type, scope))
            parts.append(self._visit(node.expr, child_scope))
            v = self.solver.make_join(parts, reason="stream")
            return self._record(node, self._apply_explicit_annot(node, v, "stream"))

        if isinstance(node, A.AstForLoop):
            child_scope = dict(scope)
            parts = [
                self._visit(node.stream_expr, scope),
                self._visit(node.pattern, child_scope),
                self._visit(node.body, child_scope),
            ]
            v = self.solver.make_join(parts, reason="for")
            return self._record(node, self._apply_explicit_annot(node, v, "for"))

        if isinstance(node, A.AstIdListType):
            t_v = self._visit(node.type_expr, scope)
            for ident in node.ids:
                iv = self._visit(ident, scope)
                self._constrain_has_type(ident, iv, node.type_expr, t_v, reason=":")
            return self._record(node, t_v)

        if isinstance(node, A.AstCall):
            return self._visit_call(node, scope)

        return self._record(node, self.solver.ZERO)

    def _constrain_has_type(
        self,
        val_node: object,
        val_vid: int,
        type_node: object,
        type_vid: int,
        reason: str,
    ) -> None:
        """Enforce `val_node : type_node` (or `val_node :% type_node`).

        - If `type_node` is a Universe (`Type↑ℓ` / `Prop↑ℓ`), its own level is `ℓ+1`,
          so a member `val_node` (a Type at level `v`) must satisfy `v <= ℓ`, i.e. `v + 1 <= ℓ+1 = type_vid`!
        - If `val_node` and `type_node` are the SAME identifier (e.g. Russell's `T :% T`),
          membership requires `val_vid + 1 <= type_vid`, producing an immediate positive cycle!
        - Otherwise, by cumulativity, `val_vid <= type_vid`.
        """
        import wast as A

        # Direct self-membership (e.g. `T :% T` in Russell's paradox) -> strict level drop!
        if (
            isinstance(val_node, A.AstIdentifier)
            and isinstance(type_node, A.AstIdentifier)
            and val_node.identifier == type_node.identifier
        ):
            self.solver.add_lt(val_vid, type_vid, reason=f"self-membership {val_node.identifier} {reason} {type_node.identifier}")
            return

        # Typing against a large classifier (`Type`, `Class`): member lives strictly below it!
        # (`Prop` is a small object Ω : Type, NOT a large classifier, so `⊤ : Prop` has 0 <= 0.)
        if isinstance(type_node, A.AstIdentifier) and type_node.identifier in LARGE_CLASSIFIERS:
            self.solver.add_lt(val_vid, type_vid, reason=f"{val_node} {reason} {type_node}")
            return

        self.solver.add_leq(val_vid, type_vid, 0, reason=f"{val_node} {reason} {type_node}")

    def _visit_call(self, node: object, scope: Dict[str, int]) -> int:
        import wast as A
        assert isinstance(node, A.AstCall)
        fn = node.funct()
        param = node.param()
        op_name = self._op_name_of_call(node)

        # Operator-dispatched calls from builtin.wh (e.g. `{...[:]...}`, `{...[:%]...}`, `{...[=>>]...}`)
        if op_name is not None and op_name.startswith("{") and op_name.endswith("}"):
            args = param.members if isinstance(param, A.AstTuple) else (param,)

            # Type constraint `x : T` or `x :% T`
            if '":"' in op_name or '":%"' in op_name:
                if len(args) >= 2:
                    lhs_arg, rhs_arg = args[0], args[-1]
                    lv = self._visit(lhs_arg, scope)
                    rv = self._visit(rhs_arg, scope)
                    rel = ":%" if '":%"' in op_name else ":"
                    self._constrain_has_type(lhs_arg, lv, rhs_arg, rv, reason=rel)
                    res = self._apply_explicit_annot(node, lv if rel == ":" else rv, op_name)
                    return self._record(node, res)

            # Quantifiers `∀%` / `∃%` / `∃!%`: over X:Type↑ℓ into Prop↑k -> Prop↑(ℓ ⊔ k)
            if '"∀%"' in op_name or '"∃%"' in op_name or '"∃!%"' in op_name:
                arg_v = self._visit(param, scope)
                return self._record(node, self._apply_explicit_annot(node, arg_v, op_name))

            # Subset type `A // P`
            if '"//"' in op_name and len(args) == 2:
                av = self._visit(args[0], scope)
                pv = self._visit(args[1], scope)
                v = self.solver.make_join([av, pv], reason="//")
                return self._record(node, self._apply_explicit_annot(node, v, "//"))

            # Arrows (`=>>`, `=>`, `<=>>`, `<<=>>`, `~>`, `~>>`, `🕱...`), `*`, `∪`, `∩`
            arg_vids = [self._visit(a, scope) for a in args]
            v = self.solver.make_join(arg_vids, reason=op_name)
            return self._record(node, self._apply_explicit_annot(node, v, op_name))

        # Tight-juxtaposition type decoration: `Type`T` or `Nat`n` (type applied to NewIdentifier)
        if isinstance(param, (A.AstNewIdentifier, A.AstNewFreeIdentifier)):
            fv = self._visit(fn, scope)
            pv = self._visit(param, scope)
            self._constrain_has_type(param, pv, fn, fv, reason="decorated-binder")
            return self._record(node, fv)

        # Level-preserving container application: List(X), Set(X), MultiSet(X), Assignable(X)
        if isinstance(fn, A.AstIdentifier) and fn.identifier in LEVEL_PRESERVING_CONTAINERS:
            pv = self._visit(param, scope)
            return self._record(node, self._apply_explicit_annot(node, pv, fn.identifier))

        fv = self._visit(fn, scope)
        pv = self._visit(param, scope)
        # Calling a procedure f(x): the function's own type (e.g. `id : Type↑0 * T =>> T`)
        # may live in a higher universe than the returned value `id(Nat, 42) : Nat`.
        # Therefore the result level is bounded above by `fv` (res <= fv), not >= fv.
        res = self.solver.fresh("call_res")
        self.solver.add_leq(res, fv, 0, reason="call result <= proc level")
        return self._record(node, self._apply_explicit_annot(node, res, "call"))


def check_ast_universes(root: object) -> UniverseCheckResult:
    """Run first-pass mugen universe checking on a parsed Wombat4 AST."""
    return AstUniverseChecker().check(root)
