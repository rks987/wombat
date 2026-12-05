# Wombat4 AI Coding Guide

Compact canonical reference for writing Wombat4 code and proofs. Targets the **intended Wombat4 design** (not the incomplete current prototype parser in `src/`).

---

## 1. Mental Model & Execution

- **Expressions all the way down.** A file is an expression; statements are expressions separated by `;`.
- **Identifiers are immutable.** Mutable state is an `Assignable` (value is an immutable reference/handle, accessed via actions).
- **Execution = narrowing types down a lattice.** Every expression has a type in a bounded order lattice. Compilation (execution before time 0) and runtime narrow types downward:
  - Singleton subset type `T // { : $ =% v }` = evaluated value `v`.
  - `Empty` (empty subset) = failure.
- **Failure is normal control flow ("look elsewhere").** Every evaluation context targets **success**, **failure**, or **don't care**:
  - Targeting success: `x = y` constrains `x` and `y` to be equal.
  - Targeting failure: `x = y` constrains `x` and `y` to be unequal.
  - Don't care: `x = y` only checks without constraining.
  - Prefix `|` forces **success targeting** (low precedence, extends to the next `;`). Unrelated to infix `|` (pipe).
- **Concurrency & `;`.** Pure subexpressions advance concurrently as constraints arrive. `a ; b` discards `a`'s value and returns `b`, propagates failure of `a`, and sequences **actions** left-to-right.
- **Opportunistic compile-time proving.** The compiler narrows types and discharges proof obligations as soon as possible, short-circuiting disjunctions (e.g. `HardProp Or% (0 =% 0)` succeeds immediately via the right branch). If an essential proof obligation cannot be closed automatically, the compiler requests user advice rather than crashing.
- **Reflective types.** *All values know their types, and all indexed types know their indices.* Consequently, type and `Prop` constructors (e.g. `List`, `Isa%`, `Rel%`) are embeddings (`<=>>`).
- **Backwards execution.** Embeddings (`<=>>`, `<<=>>`) run both forward and backward. Ordinary procedures may also run backward during pattern matching (failed reverse attempts on non-embeddings are ignored).

---

## 2. Lexical Rules & Naming

| Element | Rule / Convention | Examples |
| :--- | :--- | :--- |
| Plain identifier | Non-digit start (`[A-Za-z]` or Greek), then `[_A-Za-z0-9]`/Greek, optional `%` or `?`, then 0+ primes `'` | `x`, `Eq%`, `Eq%'`, `isZero?`, `α'` |
| New identifier | Prefix `` ` `` (breaks on left). Introduces a fresh name in current scope. | `` `x ``, `` Nat`n ``, `` List(X)`lx `` |
| New free identifier | Prefix `` `` `` (breaks on left). Implicit `foreach` over smallest enclosing statement covering all coupled uses. | `` ``T:Type ``, `` f ``x = ... `` |
| Wildcard | `_` — anonymous/ignored value | `(zero, succ _)` |
| Atom literal | `.` + identifier (type `Atom`). Used for property access and tags. | `.addMonoid`, `.left` |
| Number / String | Decimal literals, double-quoted strings (`\"`, `\\`) | `42`, `3.14`, `"hi"` |
| Comment | `#` to end of line | `# note` |
| Pragma | `{% ... %}` — compiler / proof hints | `{% apply comp %}` |

**Suffix & casing conventions:**
- Trailing `%`: `Prop`-related (`Eq%`, `Isa%`, `And%`, `=%`).
- Trailing `?`: `Bool`-returning (`=?`, `<?`, `in?`).
- Trailing `'`: primes always come **after** `%`/`?` and break on the right.
- `Capitalized`: Types and `Prop` constructors (`Nat`, `Monoid`, `Isa%`, `NewType`).
- `camelCase`: values, functions, and declaration operators (`isa`, `convertsTo`, `isEqual`, `implementedBy`).

**Special `$` identifiers** (replaces all `__dunder__` names and old `` `$ ``):
- `$in` (or `$`): closure input argument.
- `$out`: closure output value (constraining `$out` to a singleton determines the return value; body's final value is then ignored).
- `$self`: the type being defined inside `NewType < : ... >`.
- `$base`: the carrier type field inside algebraic/interface structures (`$base = `T:Type`).
- `$spec`: property giving a `NewType`'s defining specification structure (`Nat.$spec`).
- `$TypeOf`: returns the type of a value (`$TypeOf(x)`).
- `$builtin`: namespace of primitive types and axioms (`$builtin.Type`, `$builtin.Equality`).

---

## 3. Operators & Expressions

Most syntax is user- or library-defined operators mapping to procedure calls (declared with `` `{ spec } = proc ``, or `` ``{ spec } = val `` for 0-operand value operators).

### Core Expression Forms
- **Call**: `f(x)` (juxtaposition) or `f x` (space). Reverse call / pipe: `x | f` (low precedence, left-assoc).
- **Type as procedure**: `T(x)` constrains `x:T` and returns `T` (used in closure headers like `Nat`n`). When passed an `Atom`, `T.p` returns property `.p` of `T`.
- **Type constraint**: `x : T` constrains `x` to `T` and returns `x`. Multi-target: `x :, y : T`.
- **Grouping**: `( expr )` (syntactic only).
- **Tuples**:
  - `()` = `unit : Unit = Tuple[]`
  - `,x` = 1-tuple (`Tuple[T]`)
  - `a, b, c` = repeating, **non-associative** n-tuple (`Tuple[A,B,C]`, distinct from `(a,b),c`)
  - `A * B * C` = repeating, **non-associative** tuple-type product (`Tuple[A,B,C]`). (In the library, `*` takes a list of operands without assuming associativity for types; use `×` for binary algebraic multiplication.)
- **Lists & Sets**: `[] : List Empty`, `[a, b, c]`, `[head | tail]`, `Set[a, b, c]`, `∅` (empty set).
- **Named value**: `.tag -> expr` (produces `NamedValue($TypeOf(expr))`).

### The 4-Way Operator Family
Applies uniformly to `<`, `<=`, `>`, `>=`, `=`, `≠`, `:`, `in`:

| Form | Semantics | Example |
| :--- | :--- | :--- |
| `x op y` | Succeeds returning left operand (or unified value for `=`), else fails | `x < y`, `x = 3`, `x : Nat` |
| `x op? y` | Returns `Bool` (`==` is an alias for `=?`) | `x == y`, `x <? y`, `x :? Nat` |
| `x op% y` | Returns a `Prop` type (`=%` operates in `Intersection` of operand types) | `x =% y`, `x ≠% 0`, `T in% ST` |
| `x @op% y` | Returns witness of `x op% y`, or fails | `x @=% y`, `a @<% b` |

Comparison operators chain (`a < b <= c`, `a =% b =% c`). `:` / `:%` / `:?` share precedence `(18, 9)`.

### Singleton Extraction (`@`)
- `@T` extracts the unique value of a type `T` that has exactly one value (commonly a `Prop` witness or a fully constrained structure), failing if `T` is empty or has >1 value.

### `foreach`
```wombat
foreach X:Type, Y:Type, p:Isa%(X,Y) do
  ...
od
```
Executes a family of declarations/constraints, or evaluates to the `Set` of non-failing results (note `Set(Type)` converts to `Union` of that set where a type is required).

---

## 4. Procedures, Closures, Branching & Actions

### Procedure Arrows
| Arrow | Meaning |
| :--- | :--- |
| `X => Y` | Partial pure function (may fail) |
| `X =>> Y` | Total pure function (never fails) |
| `X ~> Y` | Partial impure action (time-dependent) |
| `X ~>> Y` | Total impure action |
| `X <=>> Y` | Embedding: total forward `.to`, partial inverse `.rev` (`f⁻¹`); inverses where defined |
| `X <<=>> Y` | Isomorphism: total forward and total reverse |
| `🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>` | Evil variants (peek under the hood; evilness removable by proving semantic compliance) |

Functions coerce to actions automatically. An embedding `f : X <=>> Y` coerces to `.to` when called forward; use `f⁻¹` or `f.rev` for the reverse direction, and `f.injective` for the `Prop` witness `∀%{ X`u * X`v =>> Prop : (f u =% f v) Implies% (u =% v) }`.

### Closures
The colon `:` is **always required**. Three forms:
```wombat
{ InputType arrow OutputType : body }   # full form
{ InputType : body }                    # arrow and output type inferred
{ : body }                              # input Any/inferred, arrow & output inferred
```
- **Decorating types**: `{ List(X)`lx =>> Vector(lx.len, X) : ... }` binds `lx` for both the dependent output type and the body.
- **Constraining `$out` / bidirectional code**:
  ```wombat
  `swap = { Int`x * Int`y <<=>> Int`a * Int`b :
    (a, b) = (y, x);
    (x, y) = (b, a);
  };
  ```
  If `$out` (or decorated output identifiers) is narrowed to a singleton, that value is returned and the body's trailing expression is ignored; otherwise the body's result is unified with `$out`.

### Branching & Combining (No `if` / `case` Needed)
Wombat replaces `if`, `switch`, and `case` with piping into combined procedures:
- **`f + g` (commutative combine)**: calls compatible branches, ignores failures; if multiple succeed, their results **must agree** (compile/proof obligation). Forms a commutative monoid with unit `@(Empty =>> Empty)`.
- **`f ~ g` (ordered fallback)**: tries `f`; if `f` fails, tries `g`. Non-commutative monoid with the same unit `@(Empty =>> Empty)`.

```wombat
# Order-independent pattern matching (arms must agree on overlap)
`isZero = { Nat`n =>> Bool :
  n | ({ : $ = Nat.zero ; Bool.true } + { : $ = Nat.succ _ ; Bool.false })
};

# Ordered fallback (e.g. catching failure in Totalise)
`Totalise = { (``X => ``Y)`f =>> (X =>> Total(Y)) :
  { X`x =>> Total(Y) :
    x | ({ : Total(Y).succeed(f $) } ~ { : Total(Y).fail(unit) })
  }
};
```

### Actions & Time
Action calls have start and end `TimeOrder`s (unique total order across calls). Action calls separated by `;` are ordered left-to-right. Pure expressions between actions run outside time.

---

## 5. Structures, Types & Interfaces

### Pure Structure Types
```wombat
< : body >           # no parent
< Parent : body >    # Parent MUST be a StructureType
```
- The colon `:` is **always required**.
- The body's final value is ignored (typically ends with `;`).
- Non-free identifiers introduced in the body become externally accessible properties via dot notation (`s.field`). Fields may depend on earlier fields (dependent records).
- A structure type is a `Prop` iff all its fields are `Prop`s.
- Constraining all fields still yields a *type* (with 1 value); instantiate with `@< Parent : ... >`.

```wombat
`Magma = < : $base = `T:Type ; `op : T * T =>> T ; >;
`Semigroup = < Magma :
  `assoc : ∀%{ T`x * T`y * T`z =>> Prop : op(x, op(y, z)) =% op(op(x, y), z) } ;
>;
`Monoid = < Semigroup :
  `unit : T ;
  `twoSidedUnit : ∀%{ T`x =>> Prop : op(x, unit) =% x =% op(unit, x) } ;
>;
```

### Defining New Types (`NewType` & `implementedBy`)
Non-structure types are specified by a structure unique up to unique isomorphism (accessible via `T.$spec`):
```wombat
`Nat = NewType < :
  `Nat = $self ;
  `zero : Nat ;
  `succ : Nat <=>> Nat ;
  `succNotZero : ∀%{ Nat`n =>> Prop : Neq%(Nat)(succ n, zero) } ;
  `induct : ∀%{ (Nat =>> Prop)`p =>> Prop :
    (p(zero) And% ∀%{ Nat`n =>> Prop : p(n) Implies% p(succ n) })
    Implies% ∀%{ Nat`n =>> Prop : p(n) }
  } ;
>;
```
Attach a model (implementation) in either of two ways:
1. **Spec instance**:
   ```wombat
   Nat implementedBy @< Nat.$spec : Nat = List(Unit) ; zero = [] ; ... > ;
   ```
2. **Quotient model** `(RepType, Equivalence, RepType =>> T)`:
   ```wombat
   Rational implementedBy (
     `UnNormRat = < : `n:Int ; `d:Int ; `dNot0 : d ≠% 0 ; >,
     @< Equivalence(UnNormRat) : Rel%(``x, ``y) = (x.n × y.d =% y.n × x.d) ; >,
     { UnNormRat`u =>> Rational : ... }
   ) ;
   ```
Primitive types and their axiomatic properties come from `$builtin.*`.

### Interfaces & Post-Hoc Property Extension
`Behaviour` / `conformsTo` are **retired**. Interfaces are ordinary Structure types (like `Monoid`, `Distinguishable`) attached as type properties (e.g. `.addMonoid`, `.mulMonoid`).
- To add derived properties to an existing `NewType` while keeping structures pure, extend its `$spec` and equate the resulting type via `isEqual` (type isomorphism):
  ```wombat
  `NatWithAdd = NewType < Nat.$spec :
    `addNat : Nat * Nat =>> Nat ;
    ...
    `addMonoid = @< Monoid : T = Nat ; op = addNat ; unit = zero ; ... > ;
  >;
  Nat isEqual NatWithAdd ;
  ```
- Polymorphic library operators dispatch via the type lattice:
  - `x + y` dispatches to `Union($TypeOf(x), $TypeOf(y)).addMonoid.op(x, y)` (covering numbers, strings, and procedure combination).
  - `x × y` dispatches to `Union($TypeOf(x), $TypeOf(y)).mulMonoid.op(x, y)`.

---

## 6. Type Lattice, Subsets & Conversions

- **`isa` (subtyping via embedding)**:
  ```wombat
  Int isa Rational by { Int`n <=>> Rational : n / 1 } ;  # yields Isa%(Int, Rational)
  ```
  Closed reflexively and transitively. Lower types convert up infallibly and inherit all properties; higher types convert down fallibly.
- **Distributive bounded lattice**:
  - LUB: `Union(S)` / `X ∪ Y` / `⋃ S` (backed by `UnionType` on antichains).
  - GLB: `Intersection(S)` / `X ∩ Y` / `⋂ S` (backed by `IntersectionType`).
  - Bottom: `Empty = Union(∅) = Union[]` (no values; all properties via combine).
  - Top: `Any = Intersection(∅) = Intersection[]` (all values; no properties except attempted downcast).
- **Subset (refinement) types**:
  ```wombat
  `PosInt = Int // { : $ >% 0 } ;   # shorthand for Int // { Int`n =>> Prop : n >% 0 }
  ```
  Inherits all properties from its parent type. Implication between predicates creates `isa` relations. For `S = T // P`, `S.witness : S`x =>> P(x)` extracts the predicate witness for a member, and `S.from : (T`x * P(x)) =>> S` packs a value with its proof.
- **`convertsTo` (one-way conversions)**:
  ```wombat
  X convertsTo Y by { X =>> Y : ... } ;   # yields ConvertsTo%(X, Y)
  ```
  Reflexive and transitive. `Isa%(X, Y)` converts to `ConvertsTo%(X, Y)`. Multiple conversions between overlapping source/destination types are allowed provided every conversion diamond **agrees** (equal in the intersection of target types).
- **Unified conversion rule (`X` -> `Y`)**:
  1. Let `ConvertsToY = Union { B | ConvertsTo%(B, Y) }`.
  2. Convert `X` down to `Intersection(X, ConvertsToY)` (may fail).
  3. Convert from there to `Y`.
- **Standard collection conversion chain**: `Tuple` -> `List` -> `MultiSet` -> `Set` -> subset `Type`.

---

## 7. Propositions, Equality & Proofs

- **`Prop` is a subtype of `Type`** (`Prop isa Type`) whose types have 0 or 1 value (proof irrelevance: `foreach P:Prop, p:P, q:P do @Eq%(P)(p, q) od`).
- **Equality**:
  - `Relation(``X:Type, ``Y:Type) = < : `Rel% : X * Y <=>> Prop ; >`
  - `Equivalence(``T:Type)` extends `Relation(T, T)` with `refl%`, `sym%`, `trans%`.
  - `Equality : Type`T =>> Equivalence(T) = $builtin.Equality`; `Eq%(T) = Equality(T).Rel%`; `Neq%(T)(x, y) = Not%(Eq%(T)(x, y))`.
  - `Decidable(T, TP)` provides `decideWitness`, `decideBool`, `decideSucceed` (defining any one derives the other two).
  - `Distinguishable(T) = Decidable(T * T, Eq%(T))` (holds for primitive/data types; not for general procedures or approximate numbers).
  - Function equality is extensional: equal inputs yield equal outputs (for partial functions `X => Y`, via `Totalise` to `Total(Y)`).
  - Infix `x =% y` compares in `Intersection($TypeOf(x), $TypeOf(y))`.
  - Equality witness combinators on `eq : Eq%(T)(x, y)`: `eq.sym : Eq%(T)(y, x)`, `eq.trans(eq2) : Eq%(T)(x, z)`, `eq.bothSides(f) : Eq%(U)(f x, f y)`, and `eq.subst(P, px) : P(y)`.

### Canonical `Prop` Connectives & Proof API

| Proposition | Intro / Constructor | Elim / Use |
| :--- | :--- | :--- |
| Any `P : Prop` | `@P` (compiler proves / extracts witness) | value of type `P` |
| `P And% Q` | `p and% q` | `pq.left`, `pq.right` |
| `P Or% Q` | `toOr p` or `toOr q` (symmetric; agree by proof irrelevance) | `pq.elim({ P`p =>> C : ... }, { Q`q =>> C : ... })` for any `C : Prop` |
| `Not% P` | witness of `Not% P` | `contradict(p, np) : Empty` (auto-upcasts to any target type/Prop) |
| `P Implies% Q` | `toImplies% { P`p =>> Q : ... }` (`(P=>>Q) <<=>> (P Implies% Q)`) | `imp.given(p)` (or `toImplies%⁻¹(imp)(p)`) |
| `P Iff% Q` | `l2r and% r2l` | `.left`, `.right` |
| `∀%{ X`x =>> Prop : P(x) }` | `toForAll% { X`x =>> P(x) : ... }` (`(X`x=>>P(x)) <<=>> ∀% P`) or `@∀%{...}` | `allP.at(x)` (`= toForAll%⁻¹(allP)(x)`) |
| `∃%{ X`x =>> Prop : P(x) }` | `toExists%(x, px)` (infers `P` from context) | `(`x, `px) = exP.pickOne` (narrows `x` to `X // P`, no arbitrary concrete choice) |
| `∃!%{ X`x =>> Prop : P(x) }` | derived as `∃%{ X`x =>> Prop : P(x) And% ∀%{ X`x' =>> Prop : P(x') Implies% (x' =% x) } }` (uses `toExists%`) | `x = ex1P.pickIt` (narrows `x` to singleton `X // P`; `(X // P).witness(x)` recovers `P(x)`) |

**Compile-time existential picking**: `.pickOne` on `∃%{ X`x =>> Prop : P(x) }` does not commit to an arbitrary concrete element — it yields an abstract value whose type is narrowed down the lattice to the subset `X // P` (preserving referential transparency, analogous to TLA+ `CHOOSE`). `.pickIt` on `∃!%` is the special case where `X // P` is a singleton type, allowing reduction all the way to the unique value.

### Proof Pragmas (Optional Compiler Hints)
- `{% apply name %}` — unfold/apply definition `name`.
- `{% reverseApply name %}` — fold definition `name`.
- `{% axiom name %}` — invoke named axiom/rule.
- `{% lemma.at(a, b) %}` — supply lemma instantiation to bridge a step.

### Core Proof Obligations Checked by Compiler
1. **Diamond compatibility** whenever `isa` or `convertsTo` is added.
2. **Prop witnesses** whenever `@P` or a `Prop`-typed field is required.
3. **Branch agreement** whenever `+` combines procedures with overlapping domains.

---

## 8. Standard Core Types

| Category | Types |
| :--- | :--- |
| Universe / Meta | `Type`, `Prop`, `Empty`, `Any`, `Atom`, `Unit` (`unit`) |
| Primitive / Numeric | `Bool` (`Bool.true`, `Bool.false`), `Nat`, `Int`, `Rational`, `Real`, `String` |
| Containers | `Tuple`, `List`, `MultiSet`, `Set`, `Vector(len, T)`, `DisjointUnion`, `NamedValue`, `Total` |
| Algebraic / Logic | `Relation`, `Equivalence`, `Decidable`, `Distinguishable`, `Magma`, `Semigroup`, `Monoid`, `Addable`, `Multiplyable`, `Exponentiationable` |
| Effects / State | `TimeOrder`, `Assignable` |

---

## 9. Common Pitfalls for AI Coders

1. **Always include `:`** in structures (`< : ... >`, `< P : ... >`) and closures (`{ : ... }`, `{ T : ... }`, `{ T =>> U : ... }`). Never write bare `{ expr }` or `< `x:Nat; >`.
2. **Use `$` specials, never dunders or `` `$ ``**: write `$in` (or `$`), `$out`, `$self`, `$base`, `$spec`, `$TypeOf`, `$builtin.*`.
3. **Use `|` with `+` or `~` for branching**, not `if ... then ... else` or `case ... of [...]`. Use `+` when arms agree on overlap; use `~` when order/fallback matters.
4. **Distinguish `=` vs `=%` vs `@=%` vs `==`/`=?`**:
   - `=` unifies/constrains (returns value or fails),
   - `=%` is the equality `Prop` type,
   - `@=%` produces a witness of `=%`,
   - `==` / `=?` returns `Bool`.
5. **Distinguish `*` vs `×`**: `A * B * C` is flat `Tuple[A, B, C]` (non-associative); use `×` for algebraic multiplication.
6. **Primes come last**: write `Eq%'` (not `Eq'%`), because `%`/`?` precedes `'`.
7. **Keep structures pure**: `< Parent : ... >` only takes a `StructureType` parent. To extend a `NewType`, use `NewType < T.$spec : ... >` + `isEqual`.
8. **Instantiate fully constrained structures with `@`**: `< Monoid : ... >` is still a *type*; `@< Monoid : ... >` is its value.
9. **Use `<=>>` for injective type/Prop constructors** (indexed types know their indices) and `=>>` for ordinary total functions.
10. **Open / unfinalized area**: A universe-level system (likely mugen-style) is not yet designed; currently `Type : Type` is a known temporary loophole.
