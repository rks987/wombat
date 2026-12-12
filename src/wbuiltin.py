# wbuiltin.py -- Python implementations of Wombat4 $builtin types and primitives
#
# In Wombat4, all raw constants are lumped together as AstLiteral / WConstant.
# Primitive types that accept constant syntax expose a `.fromConstant` property
# (a partial procedure `Constant => T` that succeeds with a value of T or fails).

from __future__ import annotations

import re
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Optional, Tuple, Union

import wast as A


class _FailType:
    """Singleton representing Wombat failure (Empty / no value)."""

    def __repr__(self) -> str:
        return "FAIL"

    def __bool__(self) -> bool:
        return False


FAIL = _FailType()


@dataclass(frozen=True)
class WConstant:
    """An unclassified raw constant token from the lexer/AST."""
    raw: str


@dataclass(frozen=True)
class WValue:
    """Base class for evaluated Wombat runtime/compile-time values."""
    wtype: 'WType'


@dataclass(frozen=True)
class WAtom(WValue):
    name: str  # includes leading '.', e.g. '.fromConstant'

    def __str__(self) -> str:
        return self.name


@dataclass(frozen=True)
class WString(WValue):
    value: str

    def __str__(self) -> str:
        return repr(self.value)


@dataclass(frozen=True)
class WNat(WValue):
    value: int

    def __str__(self) -> str:
        return str(self.value)


@dataclass(frozen=True)
class WInt(WValue):
    value: int

    def __str__(self) -> str:
        return str(self.value)


@dataclass(frozen=True)
class WBool(WValue):
    value: bool

    def __str__(self) -> str:
        return "Bool.true" if self.value else "Bool.false"


@dataclass(frozen=True)
class WUnit(WValue):
    def __str__(self) -> str:
        return "()"


@dataclass(frozen=True)
class WTupleVal(WValue):
    members: Tuple[Any, ...]

    def __str__(self) -> str:
        return "(" + ", ".join(str(m) for m in self.members) + ")"


@dataclass
class WBuiltinProc:
    """A Python-implemented Wombat procedure."""
    name: str
    fn: Callable[[Any], Any]

    def __call__(self, arg: Any) -> Any:
        return self.fn(arg)

    def __repr__(self) -> str:
        return f"<WBuiltinProc {self.name}>"


@dataclass
class WClosureVal:
    """A runtime/compile-time closure value."""
    node: A.AstClosure
    env: Dict[str, Any]

    def __call__(self, arg: Any) -> Any:
        conv_arg = arg
        if self.node.domain is not None:
            dom = eval_node(self.node.domain, self.env)
            if isinstance(dom, WType) and not isinstance(dom, WSymbolicType):
                conv_arg = dom.accepts(arg)
                if conv_arg is FAIL:
                    return FAIL
        local_env = dict(self.env)
        local_env["$in"] = conv_arg
        local_env["$"] = conv_arg
        res = eval_node(self.node.expr, local_env)
        if res is FAIL:
            return FAIL
        out = local_env["$out"] if "$out" in local_env else res
        if self.node.codomain is not None:
            codom = eval_node(self.node.codomain, local_env)
            if isinstance(codom, WType) and not isinstance(codom, WSymbolicType):
                out = codom.accepts(out)
                if out is FAIL:
                    return FAIL
        return out


@dataclass
class WCombinedProc:
    """Procedure combination: mode='+' (agree on overlap) or mode='~' (ordered fallback)."""
    left: Any
    right: Any
    mode: str  # '+' or '~'

    def __call__(self, arg: Any) -> Any:
        if self.mode == '~':
            r1 = apply_proc(self.left, arg)
            if r1 is not FAIL:
                return r1
            return apply_proc(self.right, arg)
        r1 = apply_proc(self.left, arg)
        r2 = apply_proc(self.right, arg)
        if r1 is FAIL:
            return r2
        if r2 is FAIL:
            return r1
        if values_equal(r1, r2):
            return r1
        raise ValueError(f"Combined procedures ('+') disagreed on input {arg}: {r1} vs {r2}")


@dataclass
class WType:
    """A Wombat Type. Calling with a WAtom accesses a type property; calling with a value constrains it."""
    name: str
    properties: Dict[str, Any] = field(default_factory=dict)
    supertypes: Tuple['WType', ...] = ()

    def get_property(self, atom_name: str) -> Any:
        if atom_name in self.properties:
            return self.properties[atom_name]
        for sup in self.supertypes:
            res = sup.get_property(atom_name)
            if res is not FAIL:
                return res
        return FAIL

    def accepts(self, val: Any) -> Any:
        """Return val (converted if needed) if val belongs to this type, else FAIL."""
        if val is FAIL:
            return FAIL
        if self is BUILTIN_ANY:
            return val
        if self is BUILTIN_EMPTY:
            return FAIL
        if self in (BUILTIN_TYPE, BUILTIN_CLASS) and isinstance(val, WType):
            return val
        if isinstance(val, WConstant):
            fc = self.get_property(".fromConstant")
            if fc is FAIL:
                return FAIL
            return apply_proc(fc, val)
        if isinstance(val, WValue):
            if val.wtype is self or self in val.wtype.supertypes:
                return val
            # Allow Nat isa Int widening
            if self is BUILTIN_INT and isinstance(val, WNat):
                return WInt(wtype=BUILTIN_INT, value=val.value)
        return FAIL

    def __call__(self, arg: Any) -> Any:
        # Per Wombat4 semantics: T(.prop) returns the named property of type T;
        # T(x) constrains x:T and returns T (or fails).
        if isinstance(arg, WAtom):
            return self.get_property(arg.name)
        if self.accepts(arg) is FAIL:
            return FAIL
        return self

    def __repr__(self) -> str:
        return f"<WType {self.name}>"


class WSymbolicType(WType):
    """Symbolic placeholder for declared types/builtins not yet implemented in Python."""

    def accepts(self, val: Any) -> Any:
        return FAIL if val is FAIL else val

    def __call__(self, arg: Any) -> Any:
        if isinstance(arg, WAtom):
            return WSymbolicType(f"{self.name}{arg.name}")
        return WSymbolicType(f"{self.name}({arg})")


class WTypeConstructor(WType):
    """A parameterized type constructor like List, Set, Tuple, MultiSet."""

    def __call__(self, arg: Any) -> Any:
        if isinstance(arg, WAtom):
            return self.get_property(arg.name)
        return WSymbolicType(f"{self.name}({arg})")


@dataclass
class WStructureTypeVal(WType):
    """Runtime representation of a parsed < Parent : body > structure type."""
    node: Optional[A.AstStructureType] = None
    env: Dict[str, Any] = field(default_factory=dict)


# --- Primitive constant parsers (.fromConstant implementations) ---

_STRING_RE = re.compile(r'^"((?:\\.|[^"\\])*)"$')
_NAT_RE = re.compile(r'^[0-9]+$')
_ATOM_RE = re.compile(
    r'^\.\$?[a-zA-Z\u0370-\u03ff\u1f00-\u1ffe][_a-zA-Z0-9\u0370-\u03ff\u1f00-\u1ffe]*[%?]?\'*$'
)


def _unescape_string(body: str) -> str:
    escapes = {'"': '"', '\\': '\\', 'n': '\n', 't': '\t', 'r': '\r'}
    out: List[str] = []
    i = 0
    while i < len(body):
        if body[i] == '\\' and i + 1 < len(body):
            nxt = body[i + 1]
            out.append(escapes.get(nxt, nxt))
            i += 2
        else:
            out.append(body[i])
            i += 1
    return ''.join(out)


def _string_from_constant(arg: Any) -> Any:
    if isinstance(arg, WString):
        return arg
    if isinstance(arg, WConstant):
        m = _STRING_RE.match(arg.raw)
        if m:
            return WString(wtype=BUILTIN_STRING, value=_unescape_string(m.group(1)))
    return FAIL


def _nat_from_constant(arg: Any) -> Any:
    if isinstance(arg, WNat):
        return arg
    if isinstance(arg, WConstant) and _NAT_RE.match(arg.raw):
        return WNat(wtype=BUILTIN_NAT, value=int(arg.raw))
    return FAIL


def _int_from_constant(arg: Any) -> Any:
    if isinstance(arg, WInt):
        return arg
    if isinstance(arg, WNat):
        return WInt(wtype=BUILTIN_INT, value=arg.value)
    if isinstance(arg, WConstant) and _NAT_RE.match(arg.raw):
        return WInt(wtype=BUILTIN_INT, value=int(arg.raw))
    return FAIL


def _atom_from_constant(arg: Any) -> Any:
    if isinstance(arg, WAtom):
        return arg
    if isinstance(arg, WConstant) and _ATOM_RE.match(arg.raw):
        return WAtom(wtype=BUILTIN_ATOM, name=arg.raw)
    return FAIL


# --- Core primitive types ---

BUILTIN_CLASS = WType("Class")
BUILTIN_ANY = WType("Any", supertypes=(BUILTIN_CLASS,))
BUILTIN_EMPTY = WType("Empty")
BUILTIN_TYPE = WType("Type", supertypes=(BUILTIN_CLASS, BUILTIN_ANY))
BUILTIN_PROP = WType("Prop", supertypes=(BUILTIN_TYPE, BUILTIN_ANY))
BUILTIN_TOP = WType("$Top", supertypes=(BUILTIN_PROP, BUILTIN_TYPE, BUILTIN_ANY))
BUILTIN_BOTTOM = WType("$Bottom", supertypes=(BUILTIN_PROP, BUILTIN_TYPE, BUILTIN_ANY))
BUILTIN_UNIT = WType("Unit", supertypes=(BUILTIN_ANY,))
BUILTIN_ATOM = WType("Atom", supertypes=(BUILTIN_ANY,))
BUILTIN_BOOL = WType("Bool", supertypes=(BUILTIN_PROP, BUILTIN_ANY))
BUILTIN_STRING = WType("String", supertypes=(BUILTIN_ANY,))
BUILTIN_INT = WType("Int", supertypes=(BUILTIN_ANY,))
BUILTIN_NAT = WType("Nat", supertypes=(BUILTIN_INT, BUILTIN_ANY))
BUILTIN_RATIONAL = WType("Rational", supertypes=(BUILTIN_ANY,))
BUILTIN_REAL = WType("Real", supertypes=(BUILTIN_ANY,))
BUILTIN_TIME_ORDER = WType("TimeOrder", supertypes=(BUILTIN_ANY,))
BUILTIN_ASSIGNABLE = WTypeConstructor("Assignable", supertypes=(BUILTIN_ANY,))
BUILTIN_LIST = WTypeConstructor("List", supertypes=(BUILTIN_ANY,))
BUILTIN_MULTISET = WTypeConstructor("MultiSet", supertypes=(BUILTIN_ANY,))
BUILTIN_SET = WTypeConstructor("Set", supertypes=(BUILTIN_ANY,))
BUILTIN_TUPLE = WTypeConstructor("Tuple", supertypes=(BUILTIN_ANY,))
BUILTIN_VECTOR = WTypeConstructor("Vector", supertypes=(BUILTIN_ANY,))
BUILTIN_STRUCTURE_TYPE = WType("StructureType", supertypes=(BUILTIN_TYPE, BUILTIN_ANY))
BUILTIN_QUOTIENT_TYPE = WType("QuotientType", supertypes=(BUILTIN_TYPE, BUILTIN_ANY))

# Attach .fromConstant properties to types that accept constant syntax
BUILTIN_STRING.properties[".fromConstant"] = WBuiltinProc("String.fromConstant", _string_from_constant)
BUILTIN_NAT.properties[".fromConstant"] = WBuiltinProc("Nat.fromConstant", _nat_from_constant)
BUILTIN_INT.properties[".fromConstant"] = WBuiltinProc("Int.fromConstant", _int_from_constant)
BUILTIN_ATOM.properties[".fromConstant"] = WBuiltinProc("Atom.fromConstant", _atom_from_constant)

# Bool constants
BOOL_TRUE = WBool(wtype=BUILTIN_BOOL, value=True)
BOOL_FALSE = WBool(wtype=BUILTIN_BOOL, value=False)
BUILTIN_BOOL.properties[".true"] = BOOL_TRUE
BUILTIN_BOOL.properties[".false"] = BOOL_FALSE

UNIT_VAL = WUnit(wtype=BUILTIN_UNIT)


# --- Builtin helper operations ---

def values_equal(a: Any, b: Any) -> bool:
    if a is FAIL or b is FAIL:
        return False
    if isinstance(a, WString) and isinstance(b, WString):
        return a.value == b.value
    if isinstance(a, (WNat, WInt)) and isinstance(b, (WNat, WInt)):
        return a.value == b.value
    if isinstance(a, WBool) and isinstance(b, WBool):
        return a.value == b.value
    if isinstance(a, WAtom) and isinstance(b, WAtom):
        return a.name == b.name
    if isinstance(a, WUnit) and isinstance(b, WUnit):
        return True
    if isinstance(a, WConstant) and isinstance(b, WValue):
        conv = b.wtype.accepts(a)
        return conv is not FAIL and values_equal(conv, b)
    if isinstance(b, WConstant) and isinstance(a, WValue):
        conv = a.wtype.accepts(b)
        return conv is not FAIL and values_equal(a, conv)
    return a == b


def _builtin_specify_type(arg: Any) -> Any:
    if not isinstance(arg, WTupleVal) or len(arg.members) != 2:
        return FAIL
    lhs_tuple, target_type = arg.members
    if isinstance(target_type, WSymbolicType):
        items = lhs_tuple.members if isinstance(lhs_tuple, WTupleVal) else (lhs_tuple,)
        return items[-1] if items else FAIL
    if not isinstance(target_type, WType):
        return FAIL
    items = lhs_tuple.members if isinstance(lhs_tuple, WTupleVal) else (lhs_tuple,)
    last: Any = FAIL
    for item in items:
        if isinstance(item, WSymbolicType):
            last = item
            continue
        conv = target_type.accepts(item)
        if conv is FAIL:
            return FAIL
        last = conv
    return last


def _builtin_pipe(arg: Any) -> Any:
    if not isinstance(arg, WTupleVal) or len(arg.members) != 2:
        return FAIL
    x, f = arg.members
    return apply_proc(f, x)


def _builtin_add_or_combine(arg: Any) -> Any:
    if not isinstance(arg, WTupleVal) or len(arg.members) != 2:
        return FAIL
    a, b = arg.members
    if isinstance(a, WString) and isinstance(b, WString):
        return WString(wtype=BUILTIN_STRING, value=a.value + b.value)
    if isinstance(a, WNat) and isinstance(b, WNat):
        return WNat(wtype=BUILTIN_NAT, value=a.value + b.value)
    if isinstance(a, (WNat, WInt)) and isinstance(b, (WNat, WInt)):
        return WInt(wtype=BUILTIN_INT, value=a.value + b.value)
    if callable(a) and callable(b):
        return WCombinedProc(left=a, right=b, mode='+')
    return FAIL


def _builtin_fallback_combine(arg: Any) -> Any:
    if not isinstance(arg, WTupleVal) or len(arg.members) != 2:
        return FAIL
    a, b = arg.members
    if callable(a) and callable(b):
        return WCombinedProc(left=a, right=b, mode='~')
    return FAIL


def _builtin_compare_bool(arg: Any) -> Any:
    if not isinstance(arg, WTupleVal) or len(arg.members) != 2:
        return FAIL
    ops_tuple, vals_tuple = arg.members
    ops = ops_tuple.members if isinstance(ops_tuple, WTupleVal) else (ops_tuple,)
    vals = vals_tuple.members if isinstance(vals_tuple, WTupleVal) else (vals_tuple,)
    for i, op_tok in enumerate(ops):
        op_str = op_tok.value if isinstance(op_tok, WString) else str(op_tok).strip('"')
        lhs, rhs = vals[i], vals[i + 1]
        if op_str in ("=?", "=="):
            ok = values_equal(lhs, rhs)
        elif op_str == "≠?":
            ok = not values_equal(lhs, rhs)
        else:
            return FAIL
        if not ok:
            return BOOL_FALSE
    return BOOL_TRUE


# --- $builtin namespace ---

class WBuiltinNamespace:
    """The $builtin namespace object; accessed via $builtin.Name."""

    def __init__(self, entries: Dict[str, Any]) -> None:
        self.entries = entries

    def __call__(self, arg: Any) -> Any:
        if isinstance(arg, WAtom):
            key = arg.name.lstrip('.')
            if key in self.entries:
                return self.entries[key]
            # Symbolic placeholder for $builtin entries declared in builtin.wh not yet implemented
            return WSymbolicType(f"$builtin.{key}")
        return FAIL

    def __repr__(self) -> str:
        return "$builtin"


BUILTIN = WBuiltinNamespace(
    {
        "Class": BUILTIN_CLASS,
        "Type": BUILTIN_TYPE,
        "Prop": BUILTIN_PROP,
        "Top": BUILTIN_TOP,
        "Bottom": BUILTIN_BOTTOM,
        "Empty": BUILTIN_EMPTY,
        "Any": BUILTIN_ANY,
        "Atom": BUILTIN_ATOM,
        "Unit": BUILTIN_UNIT,
        "zeroTuple": UNIT_VAL,
        "Bool": BUILTIN_BOOL,
        "String": BUILTIN_STRING,
        "Nat": BUILTIN_NAT,
        "Int": BUILTIN_INT,
        "Rational": BUILTIN_RATIONAL,
        "Real": BUILTIN_REAL,
        "TimeOrder": BUILTIN_TIME_ORDER,
        "Assignable": BUILTIN_ASSIGNABLE,
        "List": BUILTIN_LIST,
        "MultiSet": BUILTIN_MULTISET,
        "Set": BUILTIN_SET,
        "Tuple": BUILTIN_TUPLE,
        "Vector": BUILTIN_VECTOR,
        "StructureType": BUILTIN_STRUCTURE_TYPE,
        "QuotientType": BUILTIN_QUOTIENT_TYPE,
        "specifyType": WBuiltinProc("$builtin.specifyType", _builtin_specify_type),
        "pipe": WBuiltinProc("$builtin.pipe", _builtin_pipe),
        "addOrCombine": WBuiltinProc("$builtin.addOrCombine", _builtin_add_or_combine),
        "fallbackCombine": WBuiltinProc("$builtin.fallbackCombine", _builtin_fallback_combine),
        "compareChainBool": WBuiltinProc("$builtin.compareChainBool", _builtin_compare_bool),
    }
)

CONSTANT_TYPES: Tuple[WType, ...] = (BUILTIN_ATOM, BUILTIN_STRING, BUILTIN_NAT, BUILTIN_INT)


def classify_constant(const: WConstant, types: Tuple[WType, ...] = CONSTANT_TYPES) -> List[WValue]:
    """Check each type supporting .fromConstant to find which ones claim this constant."""
    matches: List[WValue] = []
    for t in types:
        res = t.accepts(const)
        if res is not FAIL:
            matches.append(res)
    return matches


# --- Minimal starter evaluator for 3a-3c vertical-slice testing ---

def apply_proc(proc: Any, arg: Any) -> Any:
    if proc is FAIL or arg is FAIL:
        return FAIL
    if isinstance(arg, WConstant) and _ATOM_RE.match(arg.raw):
        arg = WAtom(wtype=BUILTIN_ATOM, name=arg.raw)
    if callable(proc):
        return proc(arg)
    return FAIL


def _extract_binding_name(node: A.AstNode) -> Optional[str]:
    if isinstance(node, (A.AstNewIdentifier, A.AstIdentifier)):
        return node.identifier
    if isinstance(node, A.AstCall) and isinstance(node.funct(), A.AstIdentifier):
        # Handle (`x : T) = expr
        if node.funct().identifier == '{(48)[":," repeating0 prepend]() [":"] (47)}':
            param = node.param()
            if isinstance(param, A.AstTuple) and len(param.members) == 2:
                lhs = param.members[0]
                if isinstance(lhs, A.AstTuple) and len(lhs.members) == 1:
                    return _extract_binding_name(lhs.members[0])
    return None


def _head_new_identifier(node: A.AstNode) -> Optional[str]:
    if isinstance(node, A.AstNewIdentifier):
        return node.identifier
    if isinstance(node, A.AstCall):
        return _head_new_identifier(node.funct())
    return None


def eval_node(node: A.AstNode, env: Dict[str, Any]) -> Any:
    if isinstance(node, A.AstLiteral):
        c = WConstant(node.const)
        if _ATOM_RE.match(c.raw):
            return WAtom(wtype=BUILTIN_ATOM, name=c.raw)
        return c

    if isinstance(node, A.AstClParam):
        return env.get("$in", FAIL)

    if isinstance(node, A.AstClRslt):
        return env.get("$out", FAIL)

    if isinstance(node, A.AstUnderscoreId):
        return UNIT_VAL

    if isinstance(node, A.AstNewFreeIdentifier):
        sym = WSymbolicType(f"``{node.identifier}")
        env[node.identifier] = sym
        return sym

    if isinstance(node, A.AstNewIdentifier):
        if node.identifier in env:
            return env[node.identifier]
        sym = WSymbolicType(node.identifier)
        env[node.identifier] = sym
        return sym

    if isinstance(node, A.AstIdentifier):
        if node.identifier in env:
            return env[node.identifier]
        return FAIL

    if isinstance(node, A.AstTuple):
        if not node.members:
            return UNIT_VAL
        vals = []
        for m in node.members:
            v = eval_node(m, env)
            if v is FAIL:
                return FAIL
            vals.append(v)
        return WTupleVal(wtype=BUILTIN_TUPLE, members=tuple(vals))

    if isinstance(node, A.AstSemicolon):
        last: Any = UNIT_VAL
        for st in node.stmts:
            if isinstance(st, A.AstTuple) and not st.members:
                continue  # trailing ; before EOF / >
            res = eval_node(st, env)
            if res is FAIL:
                return FAIL
            last = res
        return last

    if isinstance(node, A.AstSuccessTarget):
        return eval_node(node.expr, env)

    if isinstance(node, A.AstClosure):
        return WClosureVal(node=node, env=dict(env))

    if isinstance(node, A.AstStructureType):
        return WStructureTypeVal(name="<structure>", node=node, env=dict(env))

    if isinstance(node, A.AstEqual):
        # $out = expr
        if isinstance(node.lhs, A.AstClRslt):
            val = eval_node(node.rhs, env)
            if val is FAIL:
                return FAIL
            env["$out"] = val
            return val
        # (`x : T) = rhs
        if (
            isinstance(node.lhs, A.AstCall)
            and isinstance(node.lhs.funct(), A.AstIdentifier)
            and node.lhs.funct().identifier == '{(48)[":," repeating0 prepend]() [":"] (47)}'
        ):
            param = node.lhs.param()
            assert isinstance(param, A.AstTuple) and len(param.members) == 2
            _, rhs_type_node = param.members
            target_type = eval_node(rhs_type_node, env)
            rhs_val = eval_node(node.rhs, env)
            if target_type is FAIL or rhs_val is FAIL:
                return FAIL
            if isinstance(target_type, WSymbolicType):
                conv = rhs_val
            elif isinstance(target_type, WType):
                conv = target_type.accepts(rhs_val)
                if conv is FAIL:
                    return FAIL
            else:
                return FAIL
            name = _extract_binding_name(node.lhs)
            if name is not None:
                env[name] = conv
            return conv
        # `x = rhs (new identifier binding)
        if isinstance(node.lhs, A.AstNewIdentifier):
            name = node.lhs.identifier
            # Handle self-referential `Type = $builtin.Type : Type`
            if (
                isinstance(node.rhs, A.AstCall)
                and isinstance(node.rhs.funct(), A.AstIdentifier)
                and node.rhs.funct().identifier == '{(48)[":," repeating0 prepend]() [":"] (47)}'
                and isinstance(node.rhs.param(), A.AstTuple)
                and len(node.rhs.param().members) == 2
            ):
                lhs_items, rhs_type_node = node.rhs.param().members
                val = eval_node(lhs_items, env)
                if val is FAIL:
                    return FAIL
                if isinstance(val, WTupleVal) and len(val.members) == 1:
                    val = val.members[0]
                env[name] = val
                target_type = eval_node(rhs_type_node, env)
                if target_type is FAIL:
                    del env[name]
                    return FAIL
                if isinstance(target_type, WType) and not isinstance(target_type, WSymbolicType):
                    conv = target_type.accepts(val)
                    if conv is FAIL:
                        del env[name]
                        return FAIL
                    env[name] = conv
                    return conv
                return val
            rhs_val = eval_node(node.rhs, env)
            if rhs_val is FAIL:
                return FAIL
            env[name] = rhs_val
            return rhs_val
        # Declarative function definition like `NamedValue(``T) = < : ... >
        head_new = _head_new_identifier(node.lhs)
        if head_new is not None:
            sym = WSymbolicType(head_new)
            env[head_new] = sym
            return sym
        # Unify / check equality of both sides
        lv = eval_node(node.lhs, env)
        rv = eval_node(node.rhs, env)
        if lv is FAIL or rv is FAIL:
            return FAIL
        if isinstance(lv, WSymbolicType) or isinstance(rv, WSymbolicType):
            return rv if isinstance(lv, WSymbolicType) else lv
        if isinstance(lv, WConstant) and isinstance(rv, WValue):
            conv = rv.wtype.accepts(lv)
            return conv if (conv is not FAIL and values_equal(conv, rv)) else FAIL
        if isinstance(rv, WConstant) and isinstance(lv, WValue):
            conv = lv.wtype.accepts(rv)
            return conv if (conv is not FAIL and values_equal(lv, conv)) else FAIL
        return lv if values_equal(lv, rv) else FAIL

    if isinstance(node, A.AstCall):
        fn = eval_node(node.funct(), env)
        arg = eval_node(node.param(), env)
        return apply_proc(fn, arg)

    return FAIL


def make_initial_env() -> Dict[str, Any]:
    return {
        "$builtin": BUILTIN,
        "$Top": BUILTIN_TOP,
        "$Bottom": BUILTIN_BOTTOM,
        "Class": BUILTIN_CLASS,
    }


def eval_ast(root: A.AstClosure, env: Optional[Dict[str, Any]] = None) -> Any:
    """Evaluate a parsed file AST (top-level AstClosure) in a minimal environment."""
    run_env = make_initial_env() if env is None else env
    return eval_node(root.expr, run_env)
