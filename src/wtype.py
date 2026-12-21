# wtype.py -- Adhesive `isa` Type Lattice for Wombat4
#
# In Wombat4, values are singleton subtypes (`T // [v]`), and computation is
# monotone narrowing downward along the `isa` lattice via `meet` (Intersection):
#
#   Any  >=  Int  >=  Nat  >=  Nat//[0, 1]  >=  Nat//[1]  >=  Empty
#
# Because `meet` is commutative, associative, and idempotent, any propagator
# network whose cells only narrow via `meet` is confluent (order-independent).

from __future__ import annotations

import math
import re
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Callable, Dict, FrozenSet, Iterable, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Base Type Class
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class WType:
    """Base class for all immutable Wombat4 types in the `isa` lattice."""

    def display(self) -> str:
        return repr(self)

    def __str__(self) -> str:
        return self.display()


# ---------------------------------------------------------------------------
# Top / Bottom / Kind Types
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AnyType(WType):
    def display(self) -> str:
        return "Any"


@dataclass(frozen=True)
class EmptyType(WType):
    def display(self) -> str:
        return "Empty"


@dataclass(frozen=True)
class KindType(WType):
    """Meta-types: Class, Type, Prop, $Top, $Bottom, StructureType, QuotientType."""
    name: str

    def display(self) -> str:
        return self.name


@dataclass(frozen=True)
class PrimType(WType):
    """Primitive ground types in the small topos."""
    name: str

    def display(self) -> str:
        return self.name


@dataclass(frozen=True)
class SymbolicType(WType):
    """Opaque/abstract type or unbound type variable (e.g. ``T or unimplemented $builtin)."""
    name: str

    def display(self) -> str:
        return self.name


# Canonical singletons for built-in types
ANY = AnyType()
EMPTY = EmptyType()

CLASS = KindType("Class")
TYPE = KindType("Type")
PROP = KindType("Prop")
TOP_PROP = KindType("$Top")
BOTTOM_PROP = KindType("$Bottom")
STRUCTURE_TYPE_KIND = KindType("StructureType")
QUOTIENT_TYPE_KIND = KindType("QuotientType")

UNIT = PrimType("Unit")
ATOM = PrimType("Atom")
BOOL = PrimType("Bool")
STRING = PrimType("String")
NAT = PrimType("Nat")
INT = PrimType("Int")
RATIONAL = PrimType("Rational")
REAL = PrimType("Real")
FINITE_FLOAT64 = PrimType("FiniteFloat64")
FLOAT64 = PrimType("Float64")
INTERVAL = PrimType("Interval")
TENSOR = PrimType("Tensor")
MATRIX = PrimType("Matrix")
MULTIVECTOR = PrimType("Multivector")
POINT = PrimType("Point")
QUANTITY = PrimType("Quantity")
TIME_ORDER = PrimType("TimeOrder")
REGION = PrimType("Region")

# Direct `isa` parent edges among ground/kind types (transitive closure computed below)
_PRIM_SUPERS: Dict[WType, Tuple[WType, ...]] = {
    NAT: (INT,),
    INT: (RATIONAL,),
    RATIONAL: (REAL,),
    FINITE_FLOAT64: (RATIONAL, FLOAT64),
    FLOAT64: (TYPE,),
    INTERVAL: (TYPE,),
    MATRIX: (TENSOR,),
    TENSOR: (TYPE,),
    MULTIVECTOR: (TYPE,),
    POINT: (TYPE,),
    QUANTITY: (TYPE,),
    BOOL: (PROP,),
    TOP_PROP: (PROP,),
    BOTTOM_PROP: (PROP,),
    PROP: (TYPE,),
    UNIT: (TYPE,),
    ATOM: (TYPE,),
    STRING: (TYPE,),
    REAL: (TYPE,),
    TIME_ORDER: (TYPE,),
    REGION: (TYPE,),
    STRUCTURE_TYPE_KIND: (CLASS,),
    QUOTIENT_TYPE_KIND: (CLASS,),
    TYPE: (CLASS,),
    CLASS: (ANY,),
}

# Disjoint value-domain families among ground types (values of different families never overlap)
_DISJOINT_FAMILIES: Dict[WType, str] = {
    UNIT: "unit",
    ATOM: "atom",
    BOOL: "prop",
    TOP_PROP: "prop",
    BOTTOM_PROP: "prop",
    PROP: "prop",
    STRING: "string",
    NAT: "number",
    INT: "number",
    RATIONAL: "number",
    REAL: "number",
    FINITE_FLOAT64: "number",
    FLOAT64: "number",
    INTERVAL: "interval",
    MATRIX: "tensor",
    TENSOR: "tensor",
    MULTIVECTOR: "ga",
    POINT: "point",
    QUANTITY: "quantity",
    TIME_ORDER: "time",
    REGION: "region",
}


# ---------------------------------------------------------------------------
# Unclassified Constants, Singletons, Finite Sets, and Subsets
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class ConstantType(WType):
    """An unclassified constant literal waiting to be claimed via `.fromConstant`."""
    raw: str

    def display(self) -> str:
        return f"Constant({self.raw})"


@dataclass(frozen=True)
class SingletonType(WType):
    """A singleton subtype `base // [value]` — the exact meeting point of types and values."""
    base: WType
    value: Any

    def display(self) -> str:
        if self.base is UNIT:
            return "()"
        if self.base is STRING:
            return f'String//[{self.value!r}]'
        if self.base is ATOM:
            return f'Atom//[{self.value}]'
        if self.base is BOOL:
            return "Bool.true" if self.value else "Bool.false"
        if self.base is TOP_PROP:
            return "⊤"
        return f"{self.base.display()}//[{self.value}]"


@dataclass(frozen=True)
class FiniteSetType(WType):
    """A finite subtype `base // [v1, v2, ...]` (normalized: len >= 2)."""
    base: WType
    values: FrozenSet[Any]

    def display(self) -> str:
        vals = sorted(self.values, key=lambda x: str(x))
        inner = ", ".join(repr(v) if isinstance(v, str) else str(v) for v in vals)
        return f"{self.base.display()}//[{inner}]"


@dataclass(frozen=True)
class SubsetType(WType):
    """A predicate-restricted subtype `base // pred`."""
    base: WType
    predicate: Any  # Typically a ProcValueType or AST closure
    label: str = ""

    def display(self) -> str:
        lbl = self.label or "P"
        return f"({self.base.display()} // {lbl})"


# ---------------------------------------------------------------------------
# Compound Types: Tuples, Lists, Arrows, Structures, Disjoint Unions, Procs
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class TupleType(WType):
    """Flat non-associative tuple product `T1 * T2 * ...`."""
    members: Tuple[WType, ...]

    def display(self) -> str:
        if not self.members:
            return "Unit"
        if len(self.members) == 1:
            return f"(,{self.members[0].display()})"
        return "(" + " * ".join(m.display() for m in self.members) + ")"


@dataclass(frozen=True)
class ListType(WType):
    """Covariant homogeneous list type `List(elem)`."""
    elem: WType

    def display(self) -> str:
        return f"List({self.elem.display()})"


@dataclass(frozen=True)
class AssignableType(WType):
    """Immutable reference-handle type `Assignable(elem)` (Algol 68 / Harper)."""
    elem: WType

    def display(self) -> str:
        return f"Assignable({self.elem.display()})"


@dataclass(frozen=True)
class AssignableRefType(WType):
    """Concrete mutable handle singleton pointing to slot `ref_id` of element type `elem`.

    Carries generational counter `gen` (incremented on `delete` or block/region exit),
    `lifetime` (`"heap" | "local" | "static" | "region"`), and `owner_id` (lexical frame
    or region arena ID; `0` for `"heap"` and `"static"`).
    """
    ref_id: int
    elem: WType
    label: str = ""
    gen: int = 1
    lifetime: str = "heap"
    owner_id: int = 0

    def display(self) -> str:
        tag = self.label or f"#{self.ref_id}"
        lt = "" if self.lifetime == "heap" else f":{self.lifetime}"
        return f"Assignable({self.elem.display()})//[@{tag}{lt}]"


@dataclass(frozen=True)
class PointerType(WType):
    """Mutable handle `Pointer(elem)` — identical to `Assignable(elem)`
    except it does NOT implicitly convert/dereference (`no Pointer(X) convertsTo X`),
    so pointer values can be passed, stored, and moved around safely without Algol-68
    over-eager dereferencing."""
    elem: WType

    def display(self) -> str:
        return f"Pointer({self.elem.display()})"


@dataclass(frozen=True)
class PointerRefType(WType):
    """Concrete mutable handle singleton for `Pointer(elem)` (never auto-dereferenced)."""
    ref_id: int
    elem: WType
    label: str = ""
    gen: int = 1
    lifetime: str = "heap"
    owner_id: int = 0

    def display(self) -> str:
        tag = self.label or f"#{self.ref_id}"
        lt = "" if self.lifetime == "heap" else f":{self.lifetime}"
        return f"Pointer({self.elem.display()})//[@{tag}{lt}]"


@dataclass(frozen=True)
class RegionHandleType(WType):
    """Scoped arena handle passed into `withRegion { `r : ... }`."""
    region_id: int
    label: str = ""

    def display(self) -> str:
        tag = self.label or f"#{self.region_id}"
        return f"Region//[@{tag}]"


@dataclass(frozen=True)
class StreamType(WType):
    """Lazy stream type `Stream(elem)` (pure `{'`) or `ActionStream(elem)` (side-effectful `{~'`).

    Conceptually `Stream(X) = Unit => X * Stream(X)` (and `ActionStream(X) = Unit ~> X * ActionStream(X)`),
    with `Stream(X) isa ActionStream(X)` mirroring `=>> isa ~>>`.
    """
    elem: WType
    is_action: bool = False

    def display(self) -> str:
        name = "ActionStream" if self.is_action else "Stream"
        return f"{name}({self.elem.display()})"


@dataclass(frozen=True)
class StreamValueType(WType):
    """Concrete lazy stream value backed by an immutable continuation state."""
    elem: WType
    is_action: bool
    stream_id: int
    state: Any = field(compare=False, hash=False)
    label: str = ""

    def display(self) -> str:
        name = "ActionStream" if self.is_action else "Stream"
        tag = self.label or f"#{self.stream_id}"
        return f"{name}({self.elem.display()})//[{tag}]"


@dataclass(frozen=True)
class MapType(WType):
    """Persistent finite key-value map type `Map(key, val)`."""
    key: WType
    val: WType

    def display(self) -> str:
        return f"Map({self.key.display()}, {self.val.display()})"


@dataclass(frozen=True)
class MapValueType(WType):
    """Concrete immutable persistent map value `Map(key, val)//{k -> v, ...}`."""
    key: WType
    val: WType
    entries: Tuple[Tuple[WType, WType], ...]

    def display(self) -> str:
        body = ", ".join(f"{k.display()} -> {v.display()}" for k, v in self.entries[:6])
        if len(self.entries) > 6:
            body += f", ... ({len(self.entries)} entries)"
        return f"Map({self.key.display()}, {self.val.display()})//{{{body}}}"


@dataclass(frozen=True)
class FinSetType(WType):
    """Finite computable set type `FinSet(elem)` (distinct from `Set(elem) = elem =>> Prop`)."""
    elem: WType

    def display(self) -> str:
        return f"FinSet({self.elem.display()})"


@dataclass(frozen=True)
class FinSetValueType(WType):
    """Concrete immutable finite set value `FinSet(elem)//{x, ...}`."""
    elem: WType
    items: Tuple[WType, ...]

    def display(self) -> str:
        body = ", ".join(x.display() for x in self.items[:8])
        if len(self.items) > 8:
            body += f", ... ({len(self.items)} items)"
        return f"FinSet({self.elem.display()})//{{{body}}}"


@dataclass(frozen=True)
class IntervalValueType(WType):
    """Validated outward-rounded closed interval `[lo, hi]` with `lo <= hi`."""
    lo: float
    hi: float

    def display(self) -> str:
        return f"Interval[{self.lo!r}, {self.hi!r}]"


@dataclass(frozen=True)
class DistType(WType):
    """Probability distribution type `Dist(elem)` (Giry / Markov category monad)."""
    elem: WType

    def display(self) -> str:
        return f"Dist({self.elem.display()})"


@dataclass(frozen=True)
class DistValueType(WType):
    """Finite discrete probability distribution with exact rational probabilities summing to 1."""
    elem: WType
    entries: Tuple[Tuple[Any, Fraction], ...]  # canonically sorted (value, probability) pairs

    def display(self) -> str:
        inner = ", ".join(f"{v}: {p}" for v, p in self.entries)
        return f"Dist({self.elem.display()})//{{{inner}}}"


@dataclass(frozen=True)
class TensorValueType(WType):
    """Concrete dense rank-(p, q) tensor (unifying Vec, Matrix, and general Tensors).

    - `shape`: tuple of dimension sizes `(d0, d1, ...)`.
    - `variance`: tuple of `'up'` (contravariant) / `'down'` (covariant) flags matching `shape`.
      * `vec([...])` -> `shape=(n,)`, `variance=('up',)`
      * `covec([...])` -> `shape=(n,)`, `variance=('down',)`
      * `mat([[...]])` -> `shape=(m, n)`, `variance=('up', 'down')` (linear map `(1,1)`-tensor)
    - `data`: flat row-major tuple of `float` entries.
    """
    shape: Tuple[int, ...]
    variance: Tuple[str, ...]
    data: Tuple[float, ...]

    @property
    def rank(self) -> int:
        return len(self.shape)

    def flat_index(self, idxs: Tuple[int, ...]) -> int:
        pos = 0
        stride = 1
        for dim, ix in zip(reversed(self.shape), reversed(idxs)):
            pos += ix * stride
            stride *= dim
        return pos

    def get_entry(self, idxs: Tuple[int, ...]) -> float:
        return self.data[self.flat_index(idxs)]

    def display(self) -> str:
        if len(self.shape) == 1:
            tag = "Vec" if self.variance == ("up",) else "Covec"
            inner = ", ".join(repr(x) for x in self.data)
            return f"{tag}[{inner}]"
        if len(self.shape) == 2 and self.variance == ("up", "down"):
            m, n = self.shape
            rows = [
                "[" + ", ".join(repr(self.data[i * n + j]) for j in range(n)) + "]"
                for i in range(m)
            ]
            return "Mat[" + ", ".join(rows) + "]"
        vstr = ",".join("^" if v == "up" else "_" for v in self.variance)
        return f"Tensor{self.shape}({vstr})[{', '.join(repr(x) for x in self.data)}]"


@dataclass(frozen=True)
class CliffordAlgType(WType):
    """First-class Clifford Algebra descriptor `Cl(p, q, r)` or exact `ClC(p, q, r)` over Q[i]."""
    sig: Any  # wga.CliffordSig
    exact: bool = False

    def display(self) -> str:
        prefix = "C⊗" if self.exact else ""
        return f"{prefix}{self.sig.display()}"


@dataclass(frozen=True)
class MultivectorValueType(WType):
    """Concrete sparse multivector value in a Real Clifford Algebra `Cl(p, q, r)`."""
    sig: Any  # wga.CliffordSig
    terms: Tuple[Tuple[int, float], ...]  # canonically sorted (blade_mask, coeff) pairs

    def grades(self) -> FrozenSet[int]:
        return frozenset(m.bit_count() for m, _ in self.terms)

    def display(self) -> str:
        import wga as GA
        return GA.ga_display(self.sig, self.terms)


@dataclass(frozen=True)
class ExactComplexValueType(WType):
    """Exact Gaussian rational `a + b*i ∈ Q[i]` for drift-free Clifford/Lie/spinor algebra."""
    val: Any  # wga.CFrac

    def display(self) -> str:
        return self.val.display()


@dataclass(frozen=True)
class ExactMultivectorValueType(WType):
    """Exact complexified sparse multivector over Q[i] in `C ⊗ Cl(p, q, r)` (up to dim 26)."""
    sig: Any  # wga.CliffordSig
    terms: Tuple[Tuple[int, Any], ...]  # canonically sorted (blade_mask, CFrac) pairs

    def grades(self) -> FrozenSet[int]:
        return frozenset(m.bit_count() for m, _ in self.terms)

    def display(self) -> str:
        import wga as GA
        return GA.ega_display(self.sig, self.terms)


@dataclass(frozen=True)
class OscAlgType(WType):
    """First-class D-dimensional bosonic string oscillator algebra `BosonicString(p, q)`."""
    sig: Any  # wsym.OscSig

    def display(self) -> str:
        return self.sig.display()


@dataclass(frozen=True)
class OscValueType(WType):
    """Exact Wick-normal-ordered bosonic oscillator polynomial over Q[i]."""
    sig: Any  # wsym.OscSig
    terms: Tuple[Tuple[Any, Any], ...]  # wsym.OscTerms

    def display(self) -> str:
        import wsym as S
        return S.osc_display(self.sig, self.terms)


@dataclass(frozen=True)
class VirAlgType(WType):
    """First-class Virasoro universal enveloping algebra `Virasoro(c)`."""
    c_charge: Any  # wga.CFrac

    def display(self) -> str:
        return f"Virasoro({self.c_charge.display()})"


@dataclass(frozen=True)
class VirValueType(WType):
    """Exact PBW-ordered Virasoro operator polynomial over Q[i]."""
    c_charge: Any  # wga.CFrac
    terms: Tuple[Tuple[Tuple[int, ...], Any], ...]  # wsym.VirTerms

    def display(self) -> str:
        import wsym as S
        return S.vir_display(self.c_charge, self.terms)


# SI base dimension names: (L, M, T, I, Theta, N, J) -> (m, kg, s, A, K, mol, cd)
SI_DIM_NAMES: Tuple[str, ...] = ("m", "kg", "s", "A", "K", "mol", "cd")
DIM_ZERO: Tuple[int, ...] = (0, 0, 0, 0, 0, 0, 0)
DIM_LENGTH: Tuple[int, ...] = (1, 0, 0, 0, 0, 0, 0)
DIM_MASS: Tuple[int, ...] = (0, 1, 0, 0, 0, 0, 0)
DIM_TIME: Tuple[int, ...] = (0, 0, 1, 0, 0, 0, 0)
DIM_CURRENT: Tuple[int, ...] = (0, 0, 0, 1, 0, 0, 0)
DIM_TEMP: Tuple[int, ...] = (0, 0, 0, 0, 1, 0, 0)
DIM_AMOUNT: Tuple[int, ...] = (0, 0, 0, 0, 0, 1, 0)
DIM_LUM: Tuple[int, ...] = (0, 0, 0, 0, 0, 0, 1)


def format_si_dim(dim: Tuple[int, ...]) -> str:
    parts: List[str] = []
    for name, exp in zip(SI_DIM_NAMES, dim):
        if exp == 1:
            parts.append(name)
        elif exp != 0:
            parts.append(f"{name}^{exp}")
    return "·".join(parts) if parts else "1"


@dataclass(frozen=True)
class PointValueType(WType):
    """Affine Euclidean Point (a Vec(n)-torsor: `Q - P = Disp`, `P + v = Point`, `P + Q` forbidden)."""
    coords: Tuple[float, ...]

    @property
    def dim(self) -> int:
        return len(self.coords)

    def display(self) -> str:
        inner = ", ".join(repr(x) for x in self.coords)
        return f"Point[{inner}]"


@dataclass(frozen=True)
class AffineScalarValueType(WType):
    """Additive scalar torsor (e.g. `TempC` = Kelvin-torsor, `Epoch` = Second-torsor)."""
    scale: str
    value: float
    diff_dim: Tuple[int, ...]

    def display(self) -> str:
        return f"{self.scale}({self.value!r})"


@dataclass(frozen=True)
class QuantityValueType(WType):
    """Dimensional physical quantity (multiplicative R_{>0}-torsor) over scalar, Tensor, or Multivector."""
    dim: Tuple[int, ...]
    val: Any  # float | TensorValueType | MultivectorValueType

    def display(self) -> str:
        v_s = f"{self.val:.6g}" if isinstance(self.val, float) else self.val.display()
        return f"{v_s} [{format_si_dim(self.dim)}]"


@dataclass(frozen=True)
class ArrowType(WType):
    """Procedure/Action arrow type `domain kind codomain`."""
    domain: WType
    codomain: WType
    kind: str = "=>>"  # '=>', '=>>', '<=>>', '<<=>>', '~>', '~>>'

    def display(self) -> str:
        return f"({self.domain.display()} {self.kind} {self.codomain.display()})"


# Arrow subtyping hierarchy:
#   <<=>>  isa  <=>>  isa  =>>  isa  =>
#   =>>    isa  ~>>   isa  ~>   (pure functions coerce to actions)
#   =>     isa  ~>
_ARROW_SUPERS: Dict[str, Tuple[str, ...]] = {
    "<<=>>": ("<=>>", "=>>", "=>", "~>>", "~>"),
    "<=>>": ("=>>", "=>", "~>>", "~>"),
    "=>>": ("=>", "~>>", "~>"),
    "=>": ("~>",),
    "~>>": ("~>",),
    "~>": (),
    "🕱=>>": ("=>>", "=>", "🕱=>", "~>>", "~>", "🕱~>>", "🕱~>"),
    "🕱=>": ("=>", "~>", "🕱~>"),
    "🕱~>>": ("~>>", "~>", "🕱~>"),
    "🕱~>": ("~>",),
}


@dataclass(frozen=True)
class TypeValueType(WType):
    """Singleton representing a specific WType treated as a first-class value (of kind Type/Class)."""
    target: WType

    def display(self) -> str:
        return f"Type//[{self.target.display()}]"


@dataclass(frozen=True)
class ProcValueType(WType):
    """Singleton representing a specific procedure value (closure, builtin, combined proc)."""
    arrow: ArrowType
    impl: Any
    name: str = "<proc>"

    def display(self) -> str:
        return f"{self.name}:{self.arrow.display()}"


@dataclass(frozen=True)
class StructureType(WType):
    """Unified Structure type `< Parent : fields... >` — small record or large theory.

    A StructureType whose fields have all narrowed to concrete singletons is
    itself a singleton structure type (extractable with `@`).
    """
    name: str
    lineage: Tuple[str, ...]  # Nominal ancestry IDs from root parent to self
    fields: Tuple[Tuple[str, WType], ...] = ()
    base_field: Optional[str] = None
    body_ast: Any = field(default=None, compare=False, hash=False)

    def field_dict(self) -> Dict[str, WType]:
        return dict(self.fields)

    def get_field(self, field_name: str) -> Optional[WType]:
        for k, v in self.fields:
            if k == field_name:
                return v
        return None

    def with_fields(self, new_fields: Dict[str, WType], name: Optional[str] = None) -> StructureType:
        # Preserve original field order, append any new fields in order
        ordered: List[Tuple[str, WType]] = []
        seen = set()
        for k, _ in self.fields:
            ordered.append((k, new_fields[k]))
            seen.add(k)
        for k, v in new_fields.items():
            if k not in seen:
                ordered.append((k, v))
        return StructureType(
            name=name or self.name,
            lineage=self.lineage,
            fields=tuple(ordered),
            base_field=self.base_field,
            body_ast=self.body_ast,
        )

    def display(self) -> str:
        inner = "; ".join(f"{k}: {v.display()}" for k, v in self.fields)
        return f"<{self.name} : {inner}>"


@dataclass(frozen=True)
class StructureValueType(WType):
    """Concrete instantiated value `@S` of a StructureType (all data fields resolved)."""
    struct_type: StructureType
    values: Tuple[Tuple[str, WType], ...]  # Each value is a concrete/singleton WType

    def get_field(self, field_name: str) -> Optional[WType]:
        for k, v in self.values:
            if k == field_name:
                return v
        return None

    def display(self) -> str:
        inner = "; ".join(f"{k} = {v.display()}" for k, v in self.values)
        return f"@<{self.struct_type.name} : {inner}>"


@dataclass(frozen=True)
class DisjointUnionType(WType):
    """Tagged disjoint union `DisjointUnion(.tag1 -> T1, .tag2 -> T2)` (optionally recursive via `name`)."""
    variants: Tuple[Tuple[str, WType], ...]
    name: str = ""

    def get_variant(self, tag: str) -> Optional[WType]:
        for k, v in self.variants:
            if k == tag:
                return v
        return None

    def display(self) -> str:
        if self.name:
            return self.name
        inner = ", ".join(f"{k} -> {v.display()}" for k, v in self.variants)
        return f"DisjointUnion({inner})"


@dataclass(frozen=True)
class RecTypeRef(WType):
    """Recursive self-reference inside a named DisjointUnionType (e.g. `UnaryRep`, `PosBin`)."""
    name: str

    def display(self) -> str:
        return self.name


@dataclass(frozen=True)
class VariantSingletonType(WType):
    """Injected value `DU.tag(payload)` of a DisjointUnionType."""
    union_type: DisjointUnionType
    tag: str
    payload: WType

    def display(self) -> str:
        return f"{self.tag}({self.payload.display()})"


@dataclass(frozen=True)
class NamespaceType(WType):
    """First-class namespace object such as `$builtin`."""
    name: str
    entries: Any = field(compare=False, hash=False)

    def display(self) -> str:
        return self.name


@dataclass(frozen=True)
class TypeConstructorType(WType):
    """Parameterized type constructor like `List`, `Tuple`, `Set`, `Assignable`."""
    name: str
    ctor: Callable[[WType], WType] = field(compare=False, hash=False)

    def display(self) -> str:
        return self.name


# ---------------------------------------------------------------------------
# Adhesive Lattice Operations: Union & Intersection Antichains
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class UnionType(WType):
    """Canonical antichain join of >= 2 incomparable types."""
    members: FrozenSet[WType]

    def display(self) -> str:
        parts = sorted((m.display() for m in self.members))
        return "Union(" + ", ".join(parts) + ")"


@dataclass(frozen=True)
class IntersectionType(WType):
    """Canonical antichain meet of >= 2 incomparable types."""
    members: FrozenSet[WType]

    def display(self) -> str:
        parts = sorted((m.display() for m in self.members))
        return "Intersection(" + ", ".join(parts) + ")"


# ---------------------------------------------------------------------------
# Constant Parsing (.fromConstant) & Numeric Normalization
# ---------------------------------------------------------------------------

_STRING_RE = re.compile(r'^"((?:\\.|[^"\\])*)"$')
_NAT_RE = re.compile(r'^[0-9]+$')
_INT_RE = re.compile(r'^-?[0-9]+$')
_DEC_RE = re.compile(r'^-?[0-9]+(?:\.[0-9]+)?$')
_ATOM_RE = re.compile(
    r'^\.\$?[a-zA-Z\u0370-\u03ff\u1f00-\u1ffe][_a-zA-Z0-9\u0370-\u03ff\u1f00-\u1ffe]*[%?]?\'*$'
)


def _unescape_string(body: str) -> str:
    escapes = {'"': '"', '\\': '\\', 'n': '\n', 't': '\t', 'r': '\r'}
    out: List[str] = []
    i = 0
    while i < len(body):
        if body[i] == '\\' and i + 1 < len(body):
            out.append(escapes.get(body[i + 1], body[i + 1]))
            i += 2
        else:
            out.append(body[i])
            i += 1
    return ''.join(out)


def is_atom_literal(raw: str) -> bool:
    return bool(_ATOM_RE.match(raw))


def make_number_singleton(value: Any, requested_base: Optional[WType] = None) -> WType:
    """Normalize numeric values to exact Python int/Fraction with the tightest Wombat numeric base.

    Because `Nat isa Int isa Rational isa Real` in Wombat4, a value like `3`
    lives simultaneously in all four; storing it with exact `int(3)` and base
    `NAT` (or `INT` if negative, `RATIONAL` if exact non-integer Fraction)
    makes `meet(Real//[3], Nat) == Nat//[3]` exact and canonical!
    """
    if isinstance(value, bool):
        return EMPTY
    if isinstance(value, Fraction):
        if value.denominator == 1:
            value = int(value.numerator)
    elif isinstance(value, float):
        f = Fraction(value).limit_denominator(10**12)
        if float(f) == value:
            value = int(f.numerator) if f.denominator == 1 else f

    if isinstance(value, int):
        tightest = NAT if value >= 0 else INT
    elif isinstance(value, Fraction):
        tightest = RATIONAL
    else:
        tightest = REAL

    if requested_base is not None:
        if requested_base is NAT and (not isinstance(value, int) or value < 0):
            return EMPTY
        if requested_base is INT and not isinstance(value, int):
            return EMPTY
        if requested_base is RATIONAL and not isinstance(value, (int, Fraction)):
            return EMPTY
    return SingletonType(tightest, value)


def make_float64_singleton(val: Any) -> WType:
    """Create a canonical Float64 / FiniteFloat64 singleton (hashable even for NaN/±Inf)."""
    if isinstance(val, str) and val in ("nan", "posInf", "negInf"):
        return SingletonType(FLOAT64, val)
    f = float(val)
    if math.isnan(f):
        return SingletonType(FLOAT64, "nan")
    if math.isinf(f):
        return SingletonType(FLOAT64, "posInf" if f > 0 else "negInf")
    if f == 0.0:
        f = 0.0  # Canonicalize -0.0 -> 0.0 for lattice identity
    return SingletonType(FINITE_FLOAT64, f)


def parse_constant(target: WType, raw: str) -> WType:
    """Apply `target.fromConstant(raw)`, returning a SingletonType or EMPTY."""
    if target is STRING:
        m = _STRING_RE.match(raw)
        if m:
            return SingletonType(STRING, _unescape_string(m.group(1)))
        return EMPTY
    if target is ATOM:
        if _ATOM_RE.match(raw):
            return SingletonType(ATOM, raw)
        return EMPTY
    if target is NAT:
        if _NAT_RE.match(raw):
            return make_number_singleton(int(raw), NAT)
        return EMPTY
    if target is INT:
        if _INT_RE.match(raw):
            return make_number_singleton(int(raw), INT)
        return EMPTY
    if target in (RATIONAL, REAL):
        if _NAT_RE.match(raw) or _INT_RE.match(raw):
            return make_number_singleton(int(raw), target)
        if _DEC_RE.match(raw):
            return make_number_singleton(Fraction(raw), target)
        return EMPTY
    if target in (FLOAT64, FINITE_FLOAT64):
        if _NAT_RE.match(raw) or _INT_RE.match(raw) or _DEC_RE.match(raw):
            res = make_float64_singleton(float(raw))
            if target is FINITE_FLOAT64 and isinstance(res, SingletonType) and res.base is not FINITE_FLOAT64:
                return EMPTY
            return res
        return EMPTY
    if isinstance(target, SingletonType):
        parsed = parse_constant(target.base, raw)
        if parsed is EMPTY:
            return EMPTY
        return meet(parsed, target)
    if isinstance(target, FiniteSetType):
        parsed = parse_constant(target.base, raw)
        if parsed is EMPTY:
            return EMPTY
        return meet(parsed, target)
    if isinstance(target, SubsetType):
        parsed = parse_constant(target.base, raw)
        if parsed is EMPTY:
            return EMPTY
        return meet(parsed, target)
    if isinstance(target, UnionType):
        hits = [parse_constant(m, raw) for m in target.members]
        hits = [h for h in hits if h is not EMPTY]
        return join_all(hits)
    if isinstance(target, IntersectionType):
        acc: WType = ConstantType(raw)
        for m in target.members:
            acc = meet(acc, m)
            if acc is EMPTY:
                return EMPTY
        return acc
    return EMPTY


def make_finite_set(base: WType, values: Iterable[Any]) -> WType:
    """Construct a normalized FiniteSetType (`len 0 -> EMPTY`, `len 1 -> SingletonType`)."""
    norm_vals: List[Tuple[WType, Any]] = []
    for v in values:
        if base in (NAT, INT, RATIONAL, REAL):
            s = make_number_singleton(v, base)
            if s is not EMPTY and isinstance(s, SingletonType):
                norm_vals.append((s.base, s.value))
        else:
            norm_vals.append((base, v))
    if not norm_vals:
        return EMPTY
    unique_vals = frozenset(v for _, v in norm_vals)
    # Pick tightest common base
    tight_base = norm_vals[0][0]
    for b, _ in norm_vals[1:]:
        tight_base = join(tight_base, b)
    if len(unique_vals) == 1:
        only = next(iter(unique_vals))
        return SingletonType(tight_base, only)
    return FiniteSetType(tight_base, unique_vals)


def make_tuple_type(members: Iterable[WType]) -> WType:
    ms = tuple(members)
    if not ms:
        return UNIT
    if any(m is EMPTY for m in ms):
        return EMPTY
    return TupleType(ms)


# ---------------------------------------------------------------------------
# Subtyping (`isa`)
# ---------------------------------------------------------------------------

def _prim_ancestors(t: WType) -> FrozenSet[WType]:
    visited = {t}
    stack = [t]
    while stack:
        cur = stack.pop()
        for sup in _PRIM_SUPERS.get(cur, ()):
            if sup not in visited:
                visited.add(sup)
                stack.append(sup)
    return frozenset(visited)


def _is_numeric(t: WType) -> bool:
    return t in (NAT, INT, RATIONAL, REAL)


def _value_fits_numeric(val: Any, target: WType) -> bool:
    if isinstance(val, bool):
        return False
    if target is NAT:
        return isinstance(val, int) and val >= 0
    if target is INT:
        return isinstance(val, int)
    if target is RATIONAL:
        return isinstance(val, (int, Fraction))
    if target is REAL:
        return isinstance(val, (int, Fraction, float))
    return False


def is_subtype(a: WType, b: WType) -> bool:
    """Return True iff `a isa b` in the adhesive Wombat4 type lattice."""
    if a == b:
        return True
    if a is EMPTY or b is ANY:
        return True
    if b is EMPTY or a is ANY:
        return False

    # Symbolic types are only equal to themselves (or <= ANY)
    if isinstance(a, SymbolicType) or isinstance(b, SymbolicType):
        return False

    # Union on LHS: every branch must be <= b
    if isinstance(a, UnionType):
        return all(is_subtype(m, b) for m in a.members)

    # Intersection on RHS: a must be <= every conjunct
    if isinstance(b, IntersectionType):
        return all(is_subtype(a, m) for m in b.members)

    # Union on RHS: a <= some branch (sufficient; exact for atomic/singleton types)
    if isinstance(b, UnionType):
        if isinstance(a, FiniteSetType):
            return all(is_subtype(SingletonType(a.base, v), b) for v in a.values)
        return any(is_subtype(a, m) for m in b.members)

    # Intersection on LHS: some conjunct <= b
    if isinstance(a, IntersectionType):
        return any(is_subtype(m, b) for m in a.members)

    # Primitive / Kind tower
    if a in _PRIM_SUPERS or b in _PRIM_SUPERS:
        if isinstance(a, (PrimType, KindType)) and isinstance(b, (PrimType, KindType)):
            return b in _prim_ancestors(a)

    # First-class Type values: Type//[T] isa Type (or Class)
    if isinstance(a, TypeValueType):
        if b in (TYPE, CLASS):
            return True
        if isinstance(b, TypeValueType):
            return is_subtype(a.target, b.target)
        if b is STRUCTURE_TYPE_KIND and isinstance(a.target, StructureType):
            return True
        return False

    # Singletons
    if isinstance(a, SingletonType):
        if isinstance(b, SingletonType):
            return a.value == b.value and (
                is_subtype(a.base, b.base) or (_is_numeric(a.base) and _value_fits_numeric(a.value, b.base))
            )
        if isinstance(b, FiniteSetType):
            return a.value in b.values and (
                is_subtype(a.base, b.base) or (_is_numeric(a.base) and _value_fits_numeric(a.value, b.base))
            )
        if _is_numeric(a.base) and _is_numeric(b):
            return _value_fits_numeric(a.value, b)
        return is_subtype(a.base, b)

    # Finite sets
    if isinstance(a, FiniteSetType):
        if isinstance(b, FiniteSetType):
            return a.values.issubset(b.values) and is_subtype(a.base, b.base)
        return all(is_subtype(SingletonType(a.base, v), b) for v in a.values)

    # Subset types: (T // P) isa T
    if isinstance(a, SubsetType):
        if isinstance(b, SubsetType):
            return a.predicate == b.predicate and is_subtype(a.base, b.base)
        return is_subtype(a.base, b)

    # Tuples: pointwise covariant (and () == UNIT)
    if isinstance(a, TupleType) and b is UNIT:
        return len(a.members) == 0
    if a is UNIT and isinstance(b, TupleType):
        return len(b.members) == 0
    if isinstance(a, TupleType) and isinstance(b, TupleType):
        return len(a.members) == len(b.members) and all(
            is_subtype(x, y) for x, y in zip(a.members, b.members)
        )

    # Lists: covariant
    if isinstance(a, ListType) and isinstance(b, ListType):
        return is_subtype(a.elem, b.elem)

    # Assignables: handle `AssignableRefType(id, e)` isa `AssignableType(t)` when `e isa t`
    if isinstance(a, AssignableType) and isinstance(b, AssignableType):
        return a.elem == b.elem or a.elem is EMPTY or b.elem is ANY
    if isinstance(a, AssignableRefType):
        if isinstance(b, AssignableType):
            return is_subtype(a.elem, b.elem)
        if isinstance(b, AssignableRefType):
            return a.ref_id == b.ref_id and a.gen == b.gen
        return False
    # Pointers: identical subtyping to Assignables, disjoint from elem & Assignable
    if isinstance(a, PointerType) and isinstance(b, PointerType):
        return is_subtype(a.elem, b.elem)
    if isinstance(a, PointerRefType):
        if isinstance(b, PointerType):
            return is_subtype(a.elem, b.elem)
        if isinstance(b, PointerRefType):
            return a.ref_id == b.ref_id and a.gen == b.gen
        return False
    # Region handles
    if isinstance(a, RegionHandleType):
        if b is REGION:
            return True
        if isinstance(b, RegionHandleType):
            return a.region_id == b.region_id
        return False

    # Streams: covariant in elem; pure Stream(X) isa ActionStream(X)
    if isinstance(a, StreamType) and isinstance(b, StreamType):
        return is_subtype(a.elem, b.elem) and (not a.is_action or b.is_action)
    if isinstance(a, StreamValueType):
        if isinstance(b, StreamType):
            return is_subtype(a.elem, b.elem) and (not a.is_action or b.is_action)
        if isinstance(b, StreamValueType):
            return a.stream_id == b.stream_id
        return False

    # Maps & FinSets (covariant in key/val/elem)
    if isinstance(a, MapType) and isinstance(b, MapType):
        return is_subtype(a.key, b.key) and is_subtype(a.val, b.val)
    if isinstance(a, MapValueType):
        if isinstance(b, MapType):
            return is_subtype(a.key, b.key) and is_subtype(a.val, b.val)
        if isinstance(b, MapValueType):
            return a.entries == b.entries
        return False
    if isinstance(a, FinSetType) and isinstance(b, FinSetType):
        return is_subtype(a.elem, b.elem)
    if isinstance(a, FinSetValueType):
        if isinstance(b, FinSetType):
            return is_subtype(a.elem, b.elem)
        if isinstance(b, FinSetValueType):
            return a.items == b.items
        return False

    # Intervals & Probability Distributions
    if isinstance(a, IntervalValueType):
        return b is INTERVAL or b is TYPE or a == b
    if isinstance(a, DistType) and isinstance(b, DistType):
        return is_subtype(a.elem, b.elem)
    if isinstance(a, DistValueType):
        if isinstance(b, DistType):
            return is_subtype(a.elem, b.elem)
        if isinstance(b, DistValueType):
            return a.entries == b.entries and is_subtype(a.elem, b.elem)
        return False
    if isinstance(a, TensorValueType):
        if b is TENSOR or b is TYPE:
            return True
        if b is MATRIX:
            return len(a.shape) == 2
        return a == b
    if isinstance(a, MultivectorValueType):
        if b is MULTIVECTOR or b is TYPE:
            return True
        if isinstance(b, CliffordAlgType):
            return a.sig == b.sig
        return a == b
    if isinstance(a, ExactMultivectorValueType):
        if b is MULTIVECTOR or b is TYPE:
            return True
        if isinstance(b, CliffordAlgType):
            return a.sig == b.sig
        return a == b
    if isinstance(a, ExactComplexValueType):
        return b is TYPE or a == b
    if isinstance(a, CliffordAlgType):
        return b is TYPE or a == b
    if isinstance(a, PointValueType):
        return b is POINT or b is TYPE or a == b
    if isinstance(a, AffineScalarValueType):
        return b is TYPE or a == b
    if isinstance(a, QuantityValueType):
        return b is QUANTITY or b is TYPE or a == b

    # Arrows: contravariant domain, covariant codomain, arrow kind strengthening
    if isinstance(a, ArrowType) and isinstance(b, ArrowType):
        kind_ok = (a.kind == b.kind) or (b.kind in _ARROW_SUPERS.get(a.kind, ()))
        return kind_ok and is_subtype(b.domain, a.domain) and is_subtype(a.codomain, b.codomain)

    # ProcValueType isa ArrowType
    if isinstance(a, ProcValueType):
        if isinstance(b, ArrowType):
            return is_subtype(a.arrow, b)
        if isinstance(b, ProcValueType):
            return a.impl == b.impl
        return False

    # Structures: nominal lineage + fieldwise covariance
    if isinstance(a, StructureType) and isinstance(b, StructureType):
        # b's lineage must be a prefix of a's lineage
        if len(b.lineage) > len(a.lineage) or a.lineage[: len(b.lineage)] != b.lineage:
            return False
        a_fields = a.field_dict()
        for k, bv in b.fields:
            if k not in a_fields or not is_subtype(a_fields[k], bv):
                return False
        return True

    if isinstance(a, StructureValueType):
        if isinstance(b, StructureType):
            return is_subtype(a.struct_type, b)
        if isinstance(b, StructureValueType):
            return a.struct_type.lineage == b.struct_type.lineage and a.values == b.values
        return False

    # Disjoint unions & recursive self-references
    if isinstance(a, DisjointUnionType) and isinstance(b, RecTypeRef):
        return a.name == b.name
    if isinstance(a, RecTypeRef) and isinstance(b, DisjointUnionType):
        return a.name == b.name
    if isinstance(a, VariantSingletonType):
        if isinstance(b, RecTypeRef):
            return a.union_type.name == b.name
        if isinstance(b, DisjointUnionType):
            v_type = b.get_variant(a.tag)
            return v_type is not None and is_subtype(a.payload, v_type)
        if isinstance(b, VariantSingletonType):
            return a.tag == b.tag and is_subtype(a.payload, b.payload)
        return False

    return False


# ---------------------------------------------------------------------------
# Lattice Meet (`Intersection`) and Join (`Union`)
# ---------------------------------------------------------------------------

def _known_disjoint(a: WType, b: WType) -> bool:
    """True when two types are provably disjoint (their intersection is EMPTY)."""
    fa = _DISJOINT_FAMILIES.get(a)
    fb = _DISJOINT_FAMILIES.get(b)
    if fa is not None and fb is not None and fa != fb:
        return True
    # Value-bearing compound types vs ground primitives
    ground_or_prim = (PrimType, SingletonType, FiniteSetType)
    if isinstance(a, TupleType) and isinstance(b, (PrimType, ListType, ArrowType, StructureType, StructureValueType, DisjointUnionType, VariantSingletonType)):
        return not (len(a.members) == 0 and b is UNIT)
    if isinstance(b, TupleType) and isinstance(a, (PrimType, ListType, ArrowType, StructureType, StructureValueType, DisjointUnionType, VariantSingletonType)):
        return not (len(b.members) == 0 and a is UNIT)
    if isinstance(a, (StructureType, StructureValueType)) and isinstance(b, (PrimType, ListType, ArrowType, DisjointUnionType)):
        return True
    if isinstance(b, (StructureType, StructureValueType)) and isinstance(a, (PrimType, ListType, ArrowType, DisjointUnionType)):
        return True
    if isinstance(a, (ArrowType, ProcValueType)) and isinstance(b, ground_or_prim):
        return True
    if isinstance(b, (ArrowType, ProcValueType)) and isinstance(a, ground_or_prim):
        return True
    if isinstance(a, ListType) and isinstance(b, ground_or_prim):
        return True
    if isinstance(b, ListType) and isinstance(a, ground_or_prim):
        return True
    if isinstance(a, (AssignableType, AssignableRefType)) and not isinstance(b, (AssignableType, AssignableRefType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(b, (AssignableType, AssignableRefType)) and not isinstance(a, (AssignableType, AssignableRefType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(a, (PointerType, PointerRefType)) and not isinstance(b, (PointerType, PointerRefType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(b, (PointerType, PointerRefType)) and not isinstance(a, (PointerType, PointerRefType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(a, RegionHandleType) and not isinstance(b, (RegionHandleType, AnyType, SymbolicType, UnionType, IntersectionType)) and b is not REGION:
        return True
    if isinstance(b, RegionHandleType) and not isinstance(a, (RegionHandleType, AnyType, SymbolicType, UnionType, IntersectionType)) and a is not REGION:
        return True
    if isinstance(a, (StreamType, StreamValueType)) and not isinstance(b, (StreamType, StreamValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(b, (StreamType, StreamValueType)) and not isinstance(a, (StreamType, StreamValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(a, (MapType, MapValueType)) and not isinstance(b, (MapType, MapValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(b, (MapType, MapValueType)) and not isinstance(a, (MapType, MapValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(a, (FinSetType, FinSetValueType)) and not isinstance(b, (FinSetType, FinSetValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    if isinstance(b, (FinSetType, FinSetValueType)) and not isinstance(a, (FinSetType, FinSetValueType, AnyType, SymbolicType, UnionType, IntersectionType)):
        return True
    return False


def meet(a: WType, b: WType) -> WType:
    """Compute the greatest lower bound (`Intersection`) of `a` and `b` in the `isa` lattice."""
    if a == b:
        return a
    if a is EMPTY or b is EMPTY:
        return EMPTY
    if a is ANY:
        return b
    if b is ANY:
        return a

    # Subtype shortcuts
    if is_subtype(a, b):
        return a
    if is_subtype(b, a):
        return b

    # Adhesive pullback: Intersection(Float64, Real/Rational) == FiniteFloat64
    if (a is FLOAT64 and b in (RATIONAL, REAL)) or (b is FLOAT64 and a in (RATIONAL, REAL)):
        return FINITE_FLOAT64

    # Distributive law over UnionType
    if isinstance(a, UnionType):
        return join_all(meet(m, b) for m in a.members)
    if isinstance(b, UnionType):
        return join_all(meet(a, m) for m in b.members)

    # ConstantType claimed by target type via .fromConstant
    if isinstance(a, ConstantType) and isinstance(b, ConstantType):
        return a if a.raw == b.raw else EMPTY
    if isinstance(a, ConstantType):
        if isinstance(b, SymbolicType):
            return a
        return parse_constant(b, a.raw)
    if isinstance(b, ConstantType):
        if isinstance(a, SymbolicType):
            return b
        return parse_constant(a, b.raw)

    # Symbolic types act permissively when meeting concrete types;
    # when BOTH are SymbolicType, pick canonically so meet is commutative & monotone!
    if isinstance(a, SymbolicType) and isinstance(b, SymbolicType):
        return a if a.name <= b.name else b
    if isinstance(a, SymbolicType):
        return b
    if isinstance(b, SymbolicType):
        return a

    # Singleton meets
    if isinstance(a, SingletonType) and isinstance(b, SingletonType):
        if a.value != b.value:
            return EMPTY
        base = meet(a.base, b.base)
        return EMPTY if base is EMPTY else SingletonType(base, a.value)

    if isinstance(a, SingletonType):
        return _meet_singleton(a, b)
    if isinstance(b, SingletonType):
        return _meet_singleton(b, a)

    # FiniteSet meets
    if isinstance(a, FiniteSetType):
        kept = []
        for v in a.values:
            m = meet(SingletonType(a.base, v), b)
            if isinstance(m, SingletonType):
                kept.append(m.value)
        return make_finite_set(a.base, kept)
    if isinstance(b, FiniteSetType):
        return meet(b, a)

    # SubsetType meets
    if isinstance(a, SubsetType):
        new_base = meet(a.base, b)
        if new_base is EMPTY:
            return EMPTY
        if isinstance(new_base, (SingletonType, FiniteSetType, TensorValueType, MultivectorValueType, ExactMultivectorValueType, ExactComplexValueType, OscValueType, VirValueType, PointValueType, AffineScalarValueType, QuantityValueType, IntervalValueType, DistValueType, StructureValueType)):
            # Preserve SubsetType wrapper if predicate hasn't been checked yet;
            # the propagator engine evaluates predicates against singletons!
            return IntersectionType(frozenset({new_base, a}))
        return SubsetType(new_base, a.predicate, a.label)
    if isinstance(b, SubsetType):
        return meet(b, a)

    # Tuple meets (pointwise)
    if isinstance(a, TupleType) and isinstance(b, TupleType):
        if len(a.members) != len(b.members):
            return EMPTY
        return make_tuple_type(meet(x, y) for x, y in zip(a.members, b.members))

    # List meets (covariant)
    if isinstance(a, ListType) and isinstance(b, ListType):
        return ListType(meet(a.elem, b.elem))

    # Assignable meets
    if isinstance(a, AssignableType) and isinstance(b, AssignableType):
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else AssignableType(m)
    if isinstance(a, AssignableRefType) and isinstance(b, AssignableType):
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else AssignableRefType(a.ref_id, m, a.label, a.gen, a.lifetime, a.owner_id)
    if isinstance(b, AssignableRefType) and isinstance(a, AssignableType):
        return meet(b, a)
    if isinstance(a, AssignableRefType) and isinstance(b, AssignableRefType):
        if a.ref_id != b.ref_id or a.gen != b.gen:
            return EMPTY
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else AssignableRefType(a.ref_id, m, a.label or b.label, a.gen, a.lifetime, a.owner_id)
    if isinstance(a, PointerType) and isinstance(b, PointerType):
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else PointerType(m)
    if isinstance(a, PointerRefType) and isinstance(b, PointerType):
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else PointerRefType(a.ref_id, m, a.label, a.gen, a.lifetime, a.owner_id)
    if isinstance(b, PointerRefType) and isinstance(a, PointerType):
        return meet(b, a)
    if isinstance(a, PointerRefType) and isinstance(b, PointerRefType):
        if a.ref_id != b.ref_id or a.gen != b.gen:
            return EMPTY
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else PointerRefType(a.ref_id, m, a.label or b.label, a.gen, a.lifetime, a.owner_id)
    if isinstance(a, RegionHandleType) and b is REGION:
        return a
    if isinstance(b, RegionHandleType) and a is REGION:
        return b
    if isinstance(a, RegionHandleType) and isinstance(b, RegionHandleType):
        return a if a.region_id == b.region_id else EMPTY

    # Stream meets
    if isinstance(a, StreamType) and isinstance(b, StreamType):
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else StreamType(m, is_action=(a.is_action and b.is_action))
    if isinstance(a, StreamValueType) and isinstance(b, StreamType):
        if a.is_action and not b.is_action:
            return EMPTY
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else StreamValueType(m, a.is_action, a.stream_id, a.state, a.label)
    if isinstance(b, StreamValueType) and isinstance(a, StreamType):
        return meet(b, a)
    if isinstance(a, StreamValueType) and isinstance(b, StreamValueType):
        if a.stream_id != b.stream_id:
            return EMPTY
        m = meet(a.elem, b.elem)
        return EMPTY if m is EMPTY else StreamValueType(m, a.is_action, a.stream_id, a.state, a.label or b.label)

    # Map & FinSet meets
    if isinstance(a, MapType) and isinstance(b, MapType):
        mk = meet(a.key, b.key)
        mv = meet(a.val, b.val)
        return MapType(mk, mv)
    if isinstance(a, MapValueType) and isinstance(b, MapType):
        if not a.entries:
            return MapValueType(EMPTY, EMPTY, ())
        new_entries: List[Tuple[WType, WType]] = []
        for k, v in a.entries:
            mk = meet(k, b.key)
            mv = meet(v, b.val)
            if mk is EMPTY or mv is EMPTY:
                return EMPTY
            new_entries.append((mk, mv))
        kt = join_all([k for k, _ in new_entries])
        vt = join_all([v for _, v in new_entries])
        return MapValueType(kt, vt, tuple(new_entries))
    if isinstance(b, MapValueType) and isinstance(a, MapType):
        return meet(b, a)
    if isinstance(a, MapValueType) and isinstance(b, MapValueType):
        return a if a.entries == b.entries else EMPTY
    if isinstance(a, FinSetType) and isinstance(b, FinSetType):
        return FinSetType(meet(a.elem, b.elem))
    if isinstance(a, FinSetValueType) and isinstance(b, FinSetType):
        if not a.items:
            return FinSetValueType(EMPTY, ())
        new_items: List[WType] = []
        for it in a.items:
            mi = meet(it, b.elem)
            if mi is EMPTY:
                return EMPTY
            new_items.append(mi)
        return FinSetValueType(join_all(new_items), tuple(new_items))
    if isinstance(b, FinSetValueType) and isinstance(a, FinSetType):
        return meet(b, a)
    if isinstance(a, FinSetValueType) and isinstance(b, FinSetValueType):
        return a if a.items == b.items else EMPTY

    # StructureType meets (same lineage -> fieldwise meet!)
    if isinstance(a, StructureType) and isinstance(b, StructureType):
        # One lineage must be a prefix of the other
        if len(a.lineage) >= len(b.lineage) and a.lineage[: len(b.lineage)] == b.lineage:
            deeper, shallower = a, b
        elif len(b.lineage) > len(a.lineage) and b.lineage[: len(a.lineage)] == a.lineage:
            deeper, shallower = b, a
        else:
            return EMPTY
        merged: Dict[str, WType] = dict(deeper.fields)
        for k, sv in shallower.fields:
            if k in merged:
                mv = meet(merged[k], sv)
                if mv is EMPTY:
                    return EMPTY
                merged[k] = mv
            else:
                merged[k] = sv
        return deeper.with_fields(merged)

    if isinstance(a, StructureValueType) and isinstance(b, StructureType):
        ms = meet(a.struct_type, b)
        if ms is EMPTY or not isinstance(ms, StructureType):
            return EMPTY
        # Also ensure every concrete value fits the narrowed field type
        new_vals: List[Tuple[str, WType]] = []
        for k, v in a.values:
            ft = ms.get_field(k)
            nv = meet(v, ft) if ft is not None else v
            if nv is EMPTY:
                return EMPTY
            new_vals.append((k, nv))
        return StructureValueType(ms, tuple(new_vals))
    if isinstance(b, StructureValueType) and isinstance(a, StructureType):
        return meet(b, a)

    if isinstance(a, StructureValueType) and isinstance(b, StructureValueType):
        ms = meet(a.struct_type, b.struct_type)
        if ms is EMPTY or not isinstance(ms, StructureType):
            return EMPTY
        a_map = dict(a.values)
        b_map = dict(b.values)
        if set(a_map.keys()) != set(b_map.keys()):
            return EMPTY
        merged_vals: List[Tuple[str, WType]] = []
        for k, av in a.values:
            mv = meet(av, b_map[k])
            if mv is EMPTY:
                return EMPTY
            merged_vals.append((k, mv))
        return StructureValueType(ms, tuple(merged_vals))

    # Variant meets (including recursive RecTypeRef!)
    if isinstance(a, VariantSingletonType) and isinstance(b, RecTypeRef):
        return a if a.union_type.name == b.name else EMPTY
    if isinstance(b, VariantSingletonType) and isinstance(a, RecTypeRef):
        return b if b.union_type.name == a.name else EMPTY
    if isinstance(a, DisjointUnionType) and isinstance(b, RecTypeRef):
        return a if a.name == b.name else EMPTY
    if isinstance(b, DisjointUnionType) and isinstance(a, RecTypeRef):
        return b if b.name == a.name else EMPTY
    if isinstance(a, VariantSingletonType) and isinstance(b, VariantSingletonType):
        if a.tag != b.tag:
            return EMPTY
        p = meet(a.payload, b.payload)
        return EMPTY if p is EMPTY else VariantSingletonType(a.union_type, a.tag, p)
    if isinstance(a, VariantSingletonType) and isinstance(b, DisjointUnionType):
        vt = b.get_variant(a.tag)
        if vt is None:
            return EMPTY
        p = meet(a.payload, vt)
        return EMPTY if p is EMPTY else VariantSingletonType(b, a.tag, p)
    if isinstance(b, VariantSingletonType) and isinstance(a, DisjointUnionType):
        return meet(b, a)

    # ProcValueType meets ArrowType: narrow signature if compatible
    if isinstance(a, ProcValueType) and isinstance(b, ArrowType):
        if is_subtype(a.arrow, b):
            return a
        # An un-encapsulated Action (`~>`/`~>>`) can NEVER satisfy a pure arrow (`=>`/`=>>`/`<=>>`/`<<=>>`)!
        if ("~" in a.arrow.kind) and ("~" not in b.kind):
            return EMPTY
        # Allow narrowing a closure's arrow with a compatible target arrow
        dom = meet(a.arrow.domain, b.domain)
        cod = meet(a.arrow.codomain, b.codomain)
        if dom is EMPTY and a.arrow.domain is not EMPTY and b.domain is not EMPTY:
            return EMPTY
        if cod is EMPTY and a.arrow.codomain is not EMPTY and b.codomain is not EMPTY:
            return EMPTY
        return ProcValueType(ArrowType(dom, cod, b.kind), a.impl, a.name)
    if isinstance(b, ProcValueType) and isinstance(a, ArrowType):
        return meet(b, a)

    # Arrow meets Arrow
    if isinstance(a, ArrowType) and isinstance(b, ArrowType):
        kind = a.kind if (a.kind == b.kind or b.kind in _ARROW_SUPERS.get(a.kind, ())) else (
            b.kind if a.kind in _ARROW_SUPERS.get(b.kind, ()) else None
        )
        if kind is None:
            return EMPTY
        return ArrowType(join(a.domain, b.domain), meet(a.codomain, b.codomain), kind)

    # TypeValueType meets: refine inner target type via meet!
    if isinstance(a, TypeValueType) and isinstance(b, TypeValueType):
        m = meet(a.target, b.target)
        return EMPTY if m is EMPTY else TypeValueType(m)

    # Known disjoint types -> EMPTY
    if _known_disjoint(a, b):
        return EMPTY

    # Flatten IntersectionTypes into an antichain
    parts: List[WType] = []
    for x in (a, b):
        if isinstance(x, IntersectionType):
            parts.extend(x.members)
        else:
            parts.append(x)
    return _normalize_intersection(parts)


def _meet_singleton(s: SingletonType, other: WType) -> WType:
    if is_subtype(s, other):
        return s
    if isinstance(other, FiniteSetType):
        if s.value in other.values:
            base = meet(s.base, other.base)
            return EMPTY if base is EMPTY else SingletonType(base, s.value)
        return EMPTY
    if isinstance(other, SubsetType):
        mb = meet(s, other.base)
        if mb is EMPTY:
            return EMPTY
        return IntersectionType(frozenset({mb, other}))
    if _is_numeric(s.base) and _is_numeric(other):
        if _value_fits_numeric(s.value, other):
            return make_number_singleton(s.value, other)
        return EMPTY
    if isinstance(s.base, ListType) and isinstance(other, ListType) and isinstance(s.value, tuple):
        narrowed_items: List[WType] = []
        for item in s.value:
            mi = meet(item, other.elem) if isinstance(item, WType) else item
            if mi is EMPTY:
                return EMPTY
            narrowed_items.append(mi)
        elem_t = join_all(narrowed_items) if narrowed_items else EMPTY
        return SingletonType(ListType(elem_t), tuple(narrowed_items))
    if isinstance(other, IntersectionType):
        acc: WType = s
        for m in other.members:
            acc = meet(acc, m)
            if acc is EMPTY:
                return EMPTY
        return acc
    if _known_disjoint(s.base, other):
        return EMPTY
    # Concrete singletons of incompatible primitive types are disjoint
    if isinstance(other, (PrimType, TupleType, ListType, ArrowType, StructureType, StructureValueType, DisjointUnionType)):
        return EMPTY
    return IntersectionType(frozenset({s, other}))


def _normalize_intersection(parts: List[WType]) -> WType:
    # Pairwise check & antichain reduction (keep minimal elements)
    reduced: List[WType] = []
    for p in parts:
        if p is EMPTY:
            return EMPTY
        if p is ANY:
            continue
        dominated = False
        next_reduced: List[WType] = []
        for q in reduced:
            if is_subtype(q, p):
                dominated = True
                next_reduced.append(q)
            elif is_subtype(p, q):
                continue
            elif _known_disjoint(p, q):
                return EMPTY
            else:
                next_reduced.append(q)
        if not dominated:
            next_reduced.append(p)
        reduced = next_reduced
    if not reduced:
        return ANY
    if len(reduced) == 1:
        return reduced[0]
    return IntersectionType(frozenset(reduced))


def join(a: WType, b: WType) -> WType:
    """Compute the least upper bound (`Union`) of `a` and `b` in the `isa` lattice."""
    if a == b:
        return a
    if a is EMPTY:
        return b
    if b is EMPTY:
        return a
    if a is ANY or b is ANY:
        return ANY
    if is_subtype(a, b):
        return b
    if is_subtype(b, a):
        return a

    # Merge singletons / finite sets of compatible bases into FiniteSetType!
    if isinstance(a, SingletonType) and isinstance(b, SingletonType):
        if a.base == b.base or (_is_numeric(a.base) and _is_numeric(b.base)):
            base = join(a.base, b.base)
            return make_finite_set(base, (a.value, b.value))
    if isinstance(a, FiniteSetType) and isinstance(b, SingletonType):
        if a.base == b.base or (_is_numeric(a.base) and _is_numeric(b.base)):
            return make_finite_set(join(a.base, b.base), a.values | {b.value})
    if isinstance(b, FiniteSetType) and isinstance(a, SingletonType):
        return join(b, a)
    if isinstance(a, FiniteSetType) and isinstance(b, FiniteSetType):
        if a.base == b.base or (_is_numeric(a.base) and _is_numeric(b.base)):
            return make_finite_set(join(a.base, b.base), a.values | b.values)

    parts: List[WType] = []
    for x in (a, b):
        if isinstance(x, UnionType):
            parts.extend(x.members)
        else:
            parts.append(x)
    # Antichain reduction (keep maximal elements)
    reduced: List[WType] = []
    for p in parts:
        if p is EMPTY:
            continue
        if p is ANY:
            return ANY
        dominated = False
        next_reduced: List[WType] = []
        for q in reduced:
            if is_subtype(p, q):
                dominated = True
                next_reduced.append(q)
            elif is_subtype(q, p):
                continue
            else:
                next_reduced.append(q)
        if not dominated:
            next_reduced.append(p)
        reduced = next_reduced
    if not reduced:
        return EMPTY
    if len(reduced) == 1:
        return reduced[0]
    return UnionType(frozenset(reduced))


def join_all(items: Iterable[WType]) -> WType:
    acc: WType = EMPTY
    for item in items:
        acc = join(acc, item)
        if acc is ANY:
            return ANY
    return acc


def meet_all(items: Iterable[WType]) -> WType:
    acc: WType = ANY
    for item in items:
        acc = meet(acc, item)
        if acc is EMPTY:
            return EMPTY
    return acc


# ---------------------------------------------------------------------------
# Concrete / Singleton Inspection Helpers
# ---------------------------------------------------------------------------

def is_singleton(t: WType) -> bool:
    """True if `t` represents a single uniquely determined runtime value."""
    if t is UNIT or t is TOP_PROP:
        return True
    if isinstance(t, TypeValueType):
        return not isinstance(t.target, SymbolicType)
    if isinstance(t, (SingletonType, ProcValueType, NamespaceType, TypeConstructorType, AssignableRefType, PointerRefType, RegionHandleType, StreamValueType, MapValueType, FinSetValueType, IntervalValueType, DistValueType, TensorValueType, MultivectorValueType, ExactMultivectorValueType, ExactComplexValueType, CliffordAlgType, OscAlgType, OscValueType, VirAlgType, VirValueType, PointValueType, AffineScalarValueType, QuantityValueType)):
        return True
    if isinstance(t, StructureValueType):
        return True
    if isinstance(t, TupleType):
        return all(is_singleton(m) for m in t.members)
    if isinstance(t, VariantSingletonType):
        return is_singleton(t.payload)
    return False


def structure_is_singleton(st: StructureType) -> bool:
    """True if every field of `st` has narrowed to a unique value (extractable via `@`)."""
    return all(is_singleton(ft) for _, ft in st.fields)


def extract_python_value(t: WType) -> Tuple[bool, Any]:
    """If `t` is a concrete singleton, return `(True, value)`; else `(False, None)`."""
    if t is UNIT:
        return True, ()
    if t is TOP_PROP:
        return True, True
    if isinstance(t, SingletonType):
        return True, t.value
    if isinstance(t, TupleType) and all(is_singleton(m) for m in t.members):
        vals = []
        for m in t.members:
            ok, v = extract_python_value(m)
            if not ok:
                return False, None
            vals.append(v)
        return True, tuple(vals)
    if isinstance(t, StructureValueType):
        d: Dict[str, Any] = {}
        for k, v in t.values:
            ok, pv = extract_python_value(v)
            d[k] = pv if ok else v
        return True, d
    return False, None
