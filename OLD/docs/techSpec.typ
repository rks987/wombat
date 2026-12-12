#set document(title: "Wombat4 Technical Specification")
#set heading(numbering: "1.1")

= Wombat4 Technical Specification

Wombat (design version 4) is a general-purpose programming language designed to unify practical software engineering with formal mathematical statements and proofs.

== Design Heritage and Philosophy

Wombat4 draws selectively on ideas from landmark languages and mathematical logic:
- *Algol 68 (and assembly languages):* Identifiers stand for immutable values. Mutable state is represented by an `Assignable` (Robert Harper's terminology) — an immutable reference handle accessed through time-ordered actions. In honour of Algol 68, some block brackets use reversed keywords (e.g., `foreach ... do ... od`).
- *Simula 67 & Python:* A structure type is formed from an expression whose introduced bindings remain externally accessible via dot notation (atom lookup). Every type in Wombat is either a `StructureType` or a rigid `NewType` characterised by a unique specification structure.
- *Curry–Howard with Proof-Irrelevant `Prop`:* Propositions are types with at most one value (`Prop`), where an inhabitant witnesses truth and occupies zero bits at runtime. Proposition-related names and operators carry a trailing `%` by convention (e.g., `Eq%`, `Isa%`, `And%`, `Implies%`, `=%`).
- *Agda-inspired User-Defined Operators:* Nearly all syntax is defined as mixfix/repeating operators mapping to procedure calls, giving mathematical notation first-class status.
- *Set-like Type Lattice:* Types sit in a bounded distributive order lattice (`isa`, `Union`, `Intersection`, `Empty`, `Any`) intended to mirror how sets are used in everyday mathematics (and TLA+), where sets are characterised by their defining properties rather than arbitrary untyped encodings. This lattice also replaces ad-hoc interfaces, traits, or typeclasses.

*A philosophical note on infinity:* Physically, computers only manipulate finite representations. Unlimited mathematical objects (such as `Nat`, `Real`, or functions `Nat =>> Rational`) are realised through finite algorithms acting on finite data. So we are restricted to dealing with computable entities, of which there are only a
countable infinity. This is no problem for practical programming work. To do mathematics beyond that, for example
to get to a mathematical universe where there are an uncountable infinity of `Real` numbers, then one needs to 
assert the existence of some noncomputable entity as an axiom, or as an input proposition value to a procedure,
and deduce the consequences. See https://wombatlang.blogspot.com/2025/11/the-nature-of-infinite-things.html. 

= Syntax, Tokens, and Operators

== Lexical Rules

- *Plain identifiers:* Start with an ASCII letter or Greek letter, followed by letters, digits, or `_`, with an optional `%` (`Prop`-related) or `?` (`Bool`-returning), followed by zero or more trailing primes `'` (which always follow `%`/`?`, e.g. `Eq%'`, `isZero?'`).
- *New identifiers:* A leading backtick #raw("`") introduces a fresh identifier in the current scope (e.g. #raw("`x"), #raw("Nat`n")). A double backtick #raw("``") introduces a fresh *free* identifier with an implicit `foreach` spanning the smallest enclosing statement covering all coupled uses (e.g. #raw("``T:Type")). Sequences of backticks break on the left; sequences of primes break on the right.
- *Wildcard:* `_` denotes an anonymous ignored value.
- *Special `$` identifiers:* Reserved compiler intrinsics begin with `$`:
  - `$in` (or `$`): closure input parameter,
  - `$out`: closure output value,
  - `$self`: the type being defined inside a `NewType` specification,
  - `$base`: the carrier type field inside algebraic/interface structures,
  - `$spec`: property returning a `NewType`'s defining specification structure,
  - `$TypeOf`: returns the minimal canonical type of a value,
  - `$TBS`: placeholder proof witness ("to be supplied", analogous to `sorry` in Lean),
  - `$builtin`: namespace of primitive types and axioms.
- *Constants and atoms:* Decimal numbers (`42`, `3.14`), double-quoted strings (`"hi"`), and `Atom` literals (`.` followed by an identifier, e.g. `.addMonoid`, `.left`). Numeric and string literals are claimed by types exposing a `.fromConstant` property.
- *Comments & pragmas:* `#` introduces a line comment. `{% ... %}` encloses compiler, proof, or representation pragmas (e.g. `{% apply name %}`, `{% useImpl List.ArrayList %}`).
- *Universe suffixes:* Any identifier or operator may carry an optional tight universe suffix (`↑`, ASCII `^^`, or superscript digits `⁰¹²`) immediately after primes — see Appendix B.

== User-Defined Operators

Nearly all syntax is expressed as operators consisting of *suboperators* (keywords or symbol tokens) interspersed with operand slots. An operator with $n$ mandatory suboperators has $n + 1$ slots (one before the first suboperator and one after each), each either expecting an operand or not. After any mandatory suboperator, there may be optional (0 or 1) or repeating (0 or more) suboperators (for example, `,` for tuples and `*` for tuple types are repeating, non-associative operators; unary prefix `,x` creates a 1-tuple `Tuple[T]`).

- *Procedure call:* Tight juxtaposition (`f(x)`, `T.prop`, #raw("Nat`n")) binds tighter than space-separated application (`f x`). When two operands are adjacent, an implicit space suboperator is inserted for procedure call (consequently, an operator ending without an operand cannot share its final suboperator with one expecting a trailing operand).
- *Types as procedures:* A type `T` applied to a non-`Atom` value `x` constrains `x : T` and returns `T` (used in decorated closure heads such as #raw("Nat`n")). Applied to an `Atom` `.p`, `T.p` returns property `.p` of `T`.
- *Grouping:* `( expr )` is purely syntactic grouping. `()` is the 0-tuple `unit : Unit = Tuple[]`.
- *The 4-way operator family:* Relational operators (`<`, `<=`, `>`, `>=`, `=`, `≠`, `:`, `in`) come in four uniform forms (and comparisons chain, e.g. `a < b <= c`):
  1. `x op y` — succeeds returning the left operand (or unified value for `=`), else fails,
  2. `x op? y` — returns `Bool` (`==` is an alias for `=?`),
  3. `x op% y` — returns a `Prop` type,
  4. `x @op% y` — extracts a witness of `x op% y`, or fails.
Equality compares in the `Intersection` of operand types. Most operators happen in the `Union` of the types, and
that also works for equality, however the definition of equality in `UnionType` is to move the values to
the `Intersection` of the marked types, so it is efficient to go there directly.

= Expressions, Execution, and Targeting

A Wombat file is an expression, and it is expressions all the way down, separated by `;`.

- *Execution is type narrowing:* Every expression has a type in Wombat's bounded type lattice. Compilation (execution before time `0`) and runtime execution both narrow expression types downward:
  - Narrowing to a singleton subset type `T // { : $ =% v }` represents a successfully evaluated value `v`.
  - Narrowing to `Empty` represents failure.
- *Failure is normal control flow ("look elsewhere"):* Because expressions can fail and trigger alternative branches, every evaluation context targets one of three modes:
  - *Target success:* `x = y` constrains `x` and `y` to be equal.
  - *Target failure:* `x = y` constrains `x` and `y` to be unequal.
  - *Don't care:* `x = y` checks equality without adding constraints.
  Prefix `|` forces *success targeting* at low precedence up to the next `;` (distinct from infix pipe `x | f`, which passes `x` to procedure `f`).
- *Concurrency and `;`:* Pure subexpressions execute outside time and advance concurrently as constraints arrive. `a ; b` discards `a`'s value, propagates failure of `a`, returns `b`, and sequences *actions* left-to-right.
- *Reflective types:* All values know their types (`$TypeOf`), and all indexed types and `Prop`s know their indices; accordingly, indexed type and `Prop` constructors are embeddings (`<=>>`).

= Procedures, Closures, Branching, and Actions

== Procedure Arrows

Every procedure takes one input type (often a tuple) and produces one output type:

#table(
  columns: (auto, auto),
  inset: 6pt,
  align: left,
  [*Arrow*], [*Meaning*],
  [`X => Y` / `X =>> Y`], [Partial / total pure function (executes outside time)],
  [`X ~> Y` / `X ~>> Y`], [Partial / total impure action (time-dependent; pure functions coerce to actions)],
  [`X <=>> Y`], [Embedding: total forward `(X <=>> Y).to(f) : X =>> Y`, partial reverse `(X <=>> Y).rev(f)` or `f⁻¹ : Y => X`, inverses where defined, with injectivity witness `(X <=>> Y).injective(f)`],
  [`X <<=>> Y`], [Isomorphism: total forward and total reverse],
  [`🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>`], [Evil variants permitted to peek under a `NewType`'s abstraction; evilness is discharged by proving semantic compliance with the declared specification],
)

Note that `.to`, `.rev`, and `.injective` are properties of the *embedding type* `(X <=>> Y)`, never of the procedure value `f` (writing `f.to` would invoke `f` with the `Atom` `.to`).

== Closures and Backwards Execution

Non-primitive procedures are written as closures; the colon `:` is always required:
```
{ InputType arrow OutputType : body }
{ InputType : body }
{ : body }
```
- *Decorated types:* Input and output types may bind identifiers used in dependent types and in the body, e.g. #raw("{ List(X)`lx =>> Vector(lx.len, X) : ... }").
- *Output constraints & bidirectional code:* Constraining `$out` (or decorated output identifiers) to a singleton determines the return value, in which case the body's trailing expression is ignored; otherwise the trailing expression unifies with `$out`.
- *Running backwards:* Embeddings (`<=>>`, `<<=>>`) execute both forward and backward. Ordinary procedures may also be run backward during pattern matching (failed reverse attempts on non-embeddings are ignored rather than causing failure). Supplying reverse constraints explicitly makes inversion reliable, e.g.:
```
`factorial = { Nat`n =>> Nat`fn :
  fn = n | ({ Nat 0 : 1 } + { Nat(`m+1) : n × factorial(m) });
  `f2n = fn | (
    { : $ > 1 ; { Nat`k * Nat`f => Nat :
        (k, f) | ({ : k = f ; k } ~ { : f2n(k+1, f/k) })
    } }
  + { : $ < 2 ; { Nat`k * Nat`f => Nat//[0,1] : n } }
  );
  n = f2n(2, fn);
};
```

== Branching via Combine (`+`) and Fallback (`~`)

Wombat replaces `if`, `switch`, and `case` with piping into combined procedures:
- *Commutative combine (`f + g`):* Evaluates compatible branches and ignores failures; whenever multiple branches succeed on the same input, their results *must agree* (a compiler proof obligation). Forms a commutative monoid with identity `@(Empty =>> Empty)`.
- *Ordered fallback (`f ~ g`):* Tries `f`; only if `f` fails does it try `g`. Forms a non-commutative monoid with the same identity `@(Empty =>> Empty)`.

```
`isZero = { Nat`n =>> Bool :
  n | ({ : $ = Nat.zero ; Bool.true } + { : $ = Nat.succ _ ; Bool.false })
};
```

= Structures, Rigid `NewType`s, and Quotients

== Pure Structure Types

A pure structure type has the form `< : body >` or `< Parent : body >`, where `Parent` must be a `StructureType` and `:` is always required. The body's final value is ignored; non-free identifiers introduced in the body become externally accessible properties via dot notation (`s.field`). Fields may depend on earlier fields (dependent records).

```
`Magma = < : $base = `T : Type; `op : T * T =>> T; >;
`Semigroup = < Magma :
  `assoc : ∀%{ T`x * T`y * T`z =>> Prop : op(x, op(y, z)) =% op(op(x, y), z) };
>;
`Monoid = < Semigroup :
  `unit : T;
  `twoSidedUnit : ∀%{ T`x =>> Prop : op(x, unit) =% x =% op(unit, x) };
>;
```

- A structure type is a `Prop` iff all of its fields are `Prop`s (effectively conjunction).
- Constraining all fields still yields a *type* (with one value); the singleton extraction operator `@` extracts its unique value: `@< Monoid : T = Nat; op = addNat; ... >`.
- A child structure sits below its parent in the `isa` hierarchy when it only adds constraints (such as `Prop` fields) or derived properties; adding unconstrained data fields with `≥2` possible values creates an incomparable type.
- Every structure exposes `.ids` (name-type pairs of its exposed identifiers) and `.$restriction` (additional constraints).

== Equivalence and Quotient Types

```
`Relation (``X:Type, ``Y:Type) = < : `Rel% : X * Y <=>> Prop; >;
`Equivalence (``T:Type) = < Relation(T, T) :
  `refl%  : ∀%{ T`x =>> Prop : Rel%(x, x) };
  `sym%   : ∀%{ T`x * T`y =>> Prop : Rel%(x, y) Implies% Rel%(y, x) };
  `trans% : ∀%{ T`x * T`y * T`z =>> Prop : (Rel%(x, y) And% Rel%(y, z)) Implies% Rel%(x, z) };
>;
`Equality : Type`T =>> Equivalence(T) = $builtin.Equality;
`Eq%(``T:Type) = Equality(T).Rel%;
`QuotientType : (Type`T * Equivalence(T)) <=>> Type = $builtin.QuotientType;
```

Values of `QuotientType(T, E)` are equivalence classes in `Set(T)`. Quotients do not automatically preserve properties of `T` (e.g., an arbitrary quotient of a group need not remain a group); any operation defined on a quotient implementation must prove it respects the equivalence relation `E`.

== Rigid `NewType` Specifications and Implementations

Non-structure types are defined by a *rigid* specification structure — unique up to *unique* isomorphism — meaning that for any two models of the specification there exists a unique structure-preserving isomorphism between them (see Appendix A for the mathematical boundary and multi-implementation semantics):

```
`NewTypeData = < :
  `ST: StructureType;
  `Spec : Type`Implementation =>> ST;
  `Unique : ∀%{ Spec(``I1)`s1 * Spec(``I2)`s2 =>> Prop :
    ∃!%{ StructureIsomorphism(s1, s2)`i =>> Prop : i =% i }
  };
> = $builtin.NewTypeData;
```

For example, `Nat` is specified predicatively via its constructors and universal-property recursor (`foldUnique`, from which induction and Dedekind's uniqueness theorem follow):
```
`NatSpec = { Type`Impl =>> StructureType : < :
  `Nat = Impl;
  `zero : Nat;
  `succ : Nat <=>> Nat;
  `succNotZero : ∀%{ Nat`n =>> Prop : Neq%(Nat)(succ n, zero) };
  `foldUnique : ∀%{ Type`A * A`z * (A =>> A)`step =>> Prop :
    ∃!%{ (Nat =>> A)`h =>> Prop :
      (h(zero) =% z) And% ∀%{ Nat`n =>> Prop : h(succ n) =% step(h n) }
    }
  };
  `induct : ∀%{ (Nat =>> Prop)`p =>> Prop :
    (p(zero) And% ∀%{ Nat`n =>> Prop : p(n) Implies% p(succ n) })
    Implies% ∀%{ Nat`n =>> Prop : p(n) }
  };
> };
`Nat = NewType @< NewTypeData : Spec = NatSpec; Unique = natSpecUniqueIso >;
```

- *Models (`implementedBy`):* Concrete implementations attach to a `NewType` either as a direct spec instance (`Nat implementedBy NatBinary`) or as a quotient model (`Rational implementedBy (UnNormRat, UnNormEquiv, toRat)`). Primitive types come from `$builtin.*` with axiomatic properties.
- *Post-hoc extension (`isEqual`):* Derived operations and algebraic interfaces (e.g. `.addMonoid`, `.mulMonoid`) are attached without mutating structures by extending `T.$spec` and equating the resulting `NewType` via `isEqual`. Polymorphic operators (`+`, `×`) dispatch via the type lattice (e.g. `Union($TypeOf(x), $TypeOf(y)).addMonoid.op(x, y)`).
- *Computability:* Wombat permits specifications whose mathematical universe exceeds computable values (such as `Real`, defined via convergent sequences of rationals quotiented by zero-limit difference). Runtime implementations realise computable elements, while proofs reason over the full mathematical specification.

= The Type Lattice, Subsets, and Conversions

== Subtyping via `isa` and Distributive Bounded Lattice

Subtyping is defined by declared embeddings:
```
Int isa Rational by { Int`n <=>> Rational : n / 1 };
```
This witnesses `Isa%(Int, Rational)`. Lower types convert upward infallibly and inherit all properties from higher types; higher types convert downward fallibly. Reflexive and transitive closure yields a partial order, completed to a bounded distributive lattice (per universe level; see Appendix B) via `Union` (`∪`, `⋃`, LUB) and `Intersection` (`∩`, `⋂`, GLB):

- If `X isa Y`, then `Union(X, Y) = Y` and `Intersection(X, Y) = X` (reducing finite sets to antichains).
- `Union` and `Intersection` flatten nested occurrences of themselves, and `Intersection` distributes over `Union`: `Intersection(X, Union(Y, Z)) = Union(Intersection(X, Y), Intersection(X, Z))`.
- `UnionType` values carry an internal memory (inaccessible to non-evil code) of which member type they originated from; two values are equal in a `UnionType` iff both convert down to the `Intersection` of their originating types and are equal there.
- `IntersectionType` inherits the properties of every type in its set; its values are the `Union` of all types below every member of the set.
- *Bottom (`Empty = Union(∅)`):* No values and *all* properties (formed by combining all compatible definitions across the universe level).
- *Top (`Any = Intersection(∅)`):* All values of the universe level and no properties other than attempted downcast.
- *Infinite chains:* Upward chains yield a `Union` whose values are in any member and properties are in all; downward chains yield an `Intersection` whose values are in all members and properties are in any (handled via proofs over their generating procedures).

Covariant lifting over collections uses `foreach`, allowing `[] : List(Empty)` to upcast to any `List(T)`:
```
foreach X:Type, Y:Type, p:Isa%(X, Y) do
  List(X) isa List(Y) by { List(X)`lx <=>> List(Y)`ly :
    ly = map({ X`x =>> Y : x : Y }, lx);
    lx = map({ Y`y => X : y : X }, ly);
  };
od
```

== Subset (Refinement) Types

For any type `T` and predicate `P : T =>> Prop`, `T // P` is a subtype of `T` inheriting all of `T`'s properties (shorthand: `PosInt = Int // { : $ >% 0 }`). Logical implication between predicates induces `isa` edges. For `S = T // P`, #raw("S.witness : S`x =>> P(x)") extracts the predicate witness, and #raw("S.from : (T`x * P(x)) =>> S") packs a value with its proof.

Two distinguished subset types drive execution:
- Singletons `T // { : $ =% v }` (fully evaluated values, including constants such as `42`),
- `Empty` (failed evaluations).

A convenient abbreviation is to supply a `Set(T)` instead of a procedure. As always `Set`s are usually given as `List`s which
convert to `Set`s. So for a singleton `Nat` we can write `Nat//[42]`. 

== One-Way Conversions (`convertsTo`) and the Universal Conversion Rule

One-way conversions are declared with `X convertsTo Y by { X =>> Y : ... }`, witnessing `ConvertsTo%(X, Y)` (reflexive and transitive, not symmetric). Every `Isa%(X, Y)` implies `ConvertsTo%(X, Y)`. Standard collection conversions form the chain `Tuple -> List -> MultiSet -> Set -> subset Type`.

*Universal Conversion Rule (`X` to `Y`):*
1. Let `ConvertsToY = Union { B | ConvertsTo%(B, Y) }`.
2. Convert the value from `X` down to `Intersection(X, ConvertsToY)` (may fail).
3. Convert from there up to `Y` (always succeeds).

*Diamond compatibility (compiler proof obligation):* Whenever multiple conversion paths exist between overlapping source and destination types, every conversion diamond must agree (yield equal results in the intersection of target types).

= Propositions, Equality, and Proofs

- *Proof irrelevance:* A `Prop` type has 0 or 1 value (#raw("∀%{ P`p * P`q =>> Prop : p =% q }")), and `Prop↑ℓ isa Type↑ℓ` (Appendix B).
- *Equality (`Eq%`, `Neq%`):* Every type `T` defines `Eq%(T)` and `Neq%(T)`. Function equality is extensional:
  ```
  foreach X:Type, Y:Type, f:(X =>> Y), g:(X =>> Y) do
    Eq%(X =>> Y)(f, g) =
      ∀%{ X`x1 * X`x2 =>> Prop : Eq%(X)(x1, x2) Implies% Eq%(Y)(f x1, g x2) };
  od
  ```
  (Partial functions compare via `Totalise` into `Total(Y)`.) Infix `x =% y` compares in `Intersection($TypeOf(x), $TypeOf(y))`. Equality witnesses provide `.sym`, `.trans(...)`, `.bothSides(f)`, and `.subst(P, px)`.
- *`Decidable` and `Distinguishable`:* `Decidable(T, TP)` relates `decideWitness`, `decideBool`, and `decideSucceed` (defining any one derives the other two). `Distinguishable(T) = Decidable(T * T, Eq%(T))` holds for primitive and data types (not general procedures or approximate numbers).
- *Canonical proof combinators:*
  - `@P` proves/extracts the witness of `P : Prop`.
  - `P And% Q`: intro `p and% q`; elim `.left`, `.right`.
  - `P Or% Q`: symmetric intro `toOr p` / `toOr q`; elim `pq.elim(f, g)` into any `Prop`.
  - `Not% P`: elim `contradict(p, np) : Empty` (upcasts to any target type).
  - `P Implies% Q`: `toImplies%` (`(P =>> Q) <<=>> (P Implies% Q)`); elim `imp.given(p)`.
  - `∀%`: `toForAll%`; elim `allP.at(x)`.
  - `∃%`: `toExists%(x, px)`; elim #raw("(`x, `px) = exP.pickOne") (narrows `x` to abstract subset `X // P`, preserving referential transparency without committing to a concrete element).
  - `∃!%`: derived unique existence; elim `ex1P.pickIt` (narrows to singleton `X // P`).

= Actions, Time, and Execution

- *`TimeOrder`:* Every action call (`~>`, `~>>`) carries distinct start and end `TimeOrder` stamps, forming a total order across calls. Action calls separated by `;` are ordered left-to-right; pure expressions between actions run outside time.
- *Compilation vs. Runtime:* Compilation is simply the portion of type narrowing and opportunistic proving performed before time `0`. The compiler tracks dependency edges between expressions so that, at runtime, whenever an action completes, every waiting expression narrows and advances immediately.
- *Core compiler proof obligations:* (1) diamond compatibility for `isa`/`convertsTo`, (2) `Prop` witnesses wherever required, (3) branch agreement for `+` combines, (4) `NewTypeData.Unique` rigidity, and (5) semantic compliance when discharging `🕱` evil arrows.

#pagebreak()
= Appendix A: Multiple Implementations, Rigidity, and Representation Independence

Wombat4 separates a type's *specification* (`T.$spec`) from its *implementations* (`T implementedBy ...`). Because pure Wombat code can only observe a `NewType` through its specification properties (and derived properties attached via `isEqual`), a single abstract type may have multiple concrete implementations simultaneously — chosen or switched by pragmas, compiler specialization, or adaptive runtime policies (for example, representing `List(X)` as a linked cons-list, dynamic array, chunked array, or finger tree/rope depending on operation frequencies).

This appendix formalises *when* freely swappable implementations are sound, where the mathematical boundary lies, and how Wombat's `NewType`, `StructureType`, `isEqual`, and evil-arrow (`🕱`) mechanisms enforce it.

== A.1 Why *Unique* Isomorphism (Rigidity) Is Required

Between any two models `ns1`, `ns2` of `NatSpec`, Dedekind's uniqueness theorem establishes not merely *some* isomorphism, but a *unique* structure-preserving isomorphism (`∃!%`). Categorically, the groupoid of models of `NatSpec` is *contractible*: every model has only the trivial automorphism (`id`).

Uniqueness — not mere existence — of the isomorphism is essential for multi-implementation execution:
- *Unambiguous transport:* When the compiler or runtime migrates a value from implementation `M1` to implementation `M2`, there is exactly one canonical transport map `iso(M1, M2) : M1 <<=>> M2`.
- *Automatic diamond commutation:* If a value migrates along `M1 -> M2 -> M3` versus directly `M1 -> M3`, or round-trips `M1 -> M2 -> M1`, the compositions `iso(M2, M3) ∘ iso(M1, M2)` and `iso(M1, M3)` are both spec-isomorphisms, so by uniqueness they are *necessarily equal* (and `iso(M2, M1) ∘ iso(M1, M2) = id`).
- *No $O(k^2)$ pairwise compatibility proofs:* Registering $k$ implementations of a rigid `NewType` requires only $k$ proofs that each model satisfies `T.$spec`, never $O(k^2)$ cross-model coherence proofs.
- *Fast verified converters:* Even if the canonical uniqueness proof is non-computational, any fast hand-written converter `fast : M1 =>> M2` proved to be a `T.$spec`-homomorphism is *automatically* equal to the canonical isomorphism by uniqueness (`fastConvert`).

Accordingly, `NewTypeData.Unique` requires `∃!%` (unique `StructureIsomorphism`), not merely `∃%`.

== A.2 Stuff, Structure, and Property: The Vector Space Boundary

Not every mathematical specification whose models are mutually isomorphic is rigid. The exact boundary is illuminated by the *Stuff, Structure, and Property* hierarchy (John Baez, James Dolan, Toby Bartels, and Michael Shulman), which classifies what a forgetful functor $U : cal(E) -> cal(B)$ discards by the truncation level of its fibers:

- *Forgets nothing (Equivalence):* $U$ is full, faithful, and essentially surjective. Fibers are *contractible* (unique up to unique isomorphism). Two implementations of a rigid `NewType` (such as `Nat` or `List(X)`) sit here.
- *Forgets at most Property:* $U$ is full and faithful. Fibers are *propositions* (0 or 1 value — Wombat's `Prop`). Examples: being finite-dimensional, being an Abelian group, or satisfying an equational law.
- *Forgets at most Structure:* $U$ is faithful (not full). Fibers are *sets* of distinct choices. Examples: equipping a set with a group operation or topology, or *choosing an ordered basis* for a vector space.
- *Forgets Stuff:* $U$ is not faithful. Fibers are *groupoids* with non-trivial automorphisms or unlabelled extra data.

Finite-dimensional vector spaces provide the canonical warning example:
- Every $n$-dimensional vector space $V$ over a field $k$ is isomorphic to $k^n$ (so `FinVect_k` is equivalent to `Mat_k`).
- However, the isomorphism $V tilde.equiv k^n$ is *not unique*: the set of isomorphisms is a torsor for $G L_n (k)$. Picking an isomorphism $V tilde.equiv k^n$ is literally *choosing a basis* — adding extra *structure*.
- Consequently, an *unbased* $n$-dimensional vector space `Vect(k, n)` fails `NewTypeData.Unique`. If two implementations of `Vect(k, 3)` existed without a basis in the spec, migrating `Impl1 -> Impl2 -> Impl1` could silently apply an arbitrary invertible $3 times 3$ matrix.

The same phenomenon appears in other symmetric specifications:
- An unlabelled 2-element set has automorphism group $ZZ slash 2 ZZ$ (swap); naming `true` and `false` in `Bool` kills the swap automorphism and makes `Bool` rigid.
- The complex numbers specified merely as $RR[x] slash (x^2 + 1)$ without naming a root of $-1$ admit complex conjugation ($i mapsto -i$); naming `i : Complex` in the spec makes `Complex` rigid.
- An unlabelled $n$-element set has symmetry group $S_n$; fixing a bijection with `0..n-1` (`Fin(n)`) makes it rigid.
- An affine space without a chosen origin has the affine group as automorphisms; fixing an origin rigidifies it into a vector space (and fixing a basis rigidifies that into `CoordVect(k, n)`).

== A.3 Classification of Pure Types in Wombat4

Every pure mathematical specification in Wombat4 falls into one of three categories:

1. *Rigid specifications (unique up to unique isomorphism) — valid `NewType`s with freely swappable implementations.*
   Any type characterised by a *universal property* (initial algebras, terminal coalgebras, limits, colimits, free constructions, quotients by canonical equivalences) is automatically rigid via a single generic categorical theorem (`initialUniqueIso` / `initialAlgebraUniqueIso` in `wlib/spec/rigidity.wh`):
   - *Named finite & primitive types:* `Empty` (initial), `Unit` (terminal), `Bool` (`Unit + Unit` with named tags), `Char`.
   - *Inductive types (initial algebras / free structures):* `Nat` (initial algebra of $1 + X$), `List(X)` (free monoid on `X`), `String`, `Vector(n, X)`, algebraic trees. For `List(X)`, cons-lists, dynamic arrays, chunked arrays, ropes, finger trees, and slices are all uniquely isomorphic models of `ListSpec(X)`.
   - *Unordered / quotient containers:* `MultiSet(X)` (free commutative monoid), `Set(X)` (free join-semilattice), `Map(K, V)` (finite partial functions). Hash tables, balanced search trees, sorted arrays, and bitsets are all uniquely isomorphic models of `Set(X)` — provided the spec exposes no order-leaking operation (an operation such as `toList : Set(X) =>> List(X)` without a `TotalOrder(X)` is not preserved by the isomorphism and must require `TotalOrder(X)`, be an impure `Action`, or be marked evil `🕱`).
   - *Standard numbers & coordinated spaces:* `Int` (initial ring), `Rational` (field of fractions of `Int`), `Real` (Dedekind-complete ordered field — every ordered-field automorphism of $RR$ is the identity), `Complex` (with distinguished `i`), `CoordVect(k, n)` (vector space with distinguished basis — dense array, sparse CSR, SIMD, and GPU layouts are all uniquely isomorphic).
   - *Coinductive types (terminal coalgebras):* infinite `Stream(X)` under bisimulation equality (thunked cons-cells, `Nat =>> X`, or state-machine unfolds).
   - *Type formers:* `Tuple`, `DisjointUnion`, `StructureType`, `SubsetType`, and `X =>> Y` (under extensional equality: closures, lookup tables, memoised arrays).

2. *Categorical but non-rigid specifications (isomorphic, not uniquely) — NOT freely swappable as a standalone `NewType`.*
   Examples: unbased `Vect(k, n)`, unlabelled $n$-element sets, unrooted affine spaces. Two clean design patterns apply:
   - *Rigidify:* Add minimal distinguishing structure (e.g., a basis, `i`, or an origin) so `Aut(M) = 1`, placing the type in Category 1.
   - *Stay coordinate-free (parametric / `StructureType`):* Keep the type as an abstract `StructureType` parameter. Pure code written against abstract `Vect` is automatically invariant under linear isomorphisms (the compiler forbids coordinate indexing). Representation switching of a concrete instance is still valid *within a scope* provided a single explicit isomorphism (change-of-basis matrix) is carried coherently across all boundaries.

3. *Non-categorical specifications (models are not even mutually isomorphic).*
   Examples: `Monoid`, `Semigroup`, `Group`, `Ring`, `Category`, general `Vect(k)`. These are algebraic interfaces — in Wombat4 they are `StructureType`s, never `NewType`s.

== A.4 Representation Independence, Fast Overrides, and Practical Boundaries

Making multi-implementation types work in practice relies on four invariants enforced by Wombat4:

1. *Representation independence and reflection:* Pure non-evil code may only inspect a `NewType` through `T.$spec` and derived properties attached via `isEqual`. `$TypeOf(x)` MUST return the abstract `NewType` (e.g. `List(Nat)`), never the hidden backing implementation (e.g. `RopeList(Nat)`).
2. *Fast per-implementation overrides via `🕱` (`fastOverride`):* Minimal specs make rigidity easy to prove, while derived operations (`len`, `append`, `index`, `reverse`) are attached via `isEqual`. To realise the asymptotic advantages of an implementation (e.g. $O(1)$ `index` on `ArrayList`, $O(log n)$ `append`/`split` on `RopeList`), an implementation provides fast overrides written with evil arrows (`🕱=>>`) that inspect the concrete layout, and discharges evilness by proving extensional agreement with the spec's derived definitions.
3. *Partial / bounded models are subset types:* Machine-bounded types such as `Int64` and `Nat64` are *not* models of `IntSpec`/`NatSpec`. Instead, they are subset types (`Nat // { : $ <% 2^64 }`). Wombat's type-narrowing lowers expressions directly to unboxed machine registers whenever compile-time bounds prove containment. Similarly, IEEE-754 `Float64` is a distinct approximate type rather than a model of `Real`, while exact computable real representations are uniquely isomorphic via lazy streaming transducers.
4. *Time, `Assignable`, and external environment:* Pure functions execute outside `TimeOrder` and cannot observe execution time or memory layout. Only `Action`s — interacting with clocks, memory metrics, I/O, or FFI — can observe representation differences, so FFI/I/O boundaries explicitly pin a concrete representation. For mutable cells (`Assignable(T)`), cell identity is preserved across time, while the *pure value stored inside the cell* may still be migrated transparently between implementations of a rigid `T`.

#pagebreak()
= Appendix B: The Universe System (`mugen` Displacement Algebras)

To eliminate Russell's and Girard's paradoxes, Wombat4 stratifies types across a hierarchy of universe levels modelled on `mugen` displacement algebras (Favonia, Angiuli, and Mullanix, POPL 2023; generalising Conor McBride's *Crude but Effective Stratification*).

The design follows three principles:
1. *Sensible defaulting:* Universe levels are inferred and generalised automatically via typical ambiguity, so explicit level annotations are almost never needed.
2. *Uniform explicitness:* When explicit levels or shifts *are* needed, a single tight lexical suffix (`↑`, ASCII `^^`, or superscript digits) attaches uniformly to *any* identifier or operator.
3. *Harmony with Wombat's lattice and reflection:* Cumulativity is expressed directly through `isa`, and `Prop` is predicatively stratified so reflective embeddings (`<=>>`) remain sound.

== B.1 Displacement Algebras and Cumulative Lattice Structure

Universe levels form a `mugen` displacement algebra: a strict partial order with base level `0`, strict successor $ell + 1$, join $ell_1 union.sq ell_2$, and a monoid of *displacements* (shifts $+0, +1, +d, dots$) acting strictly monotonically on levels.

- *Strict stratification:* For every level $ell$, `Type↑ℓ : Type↑(ℓ+1)`. No universe is a member of itself.
- *Cumulativity via `isa`:* Every universe embeds into the next via Wombat's existing subtyping lattice:
  ```
  Type↑ℓ isa Type↑(ℓ+1)
  Prop↑ℓ isa Prop↑(ℓ+1)
  ```
  Small types such as `Nat : Type↑0` automatically convert up to `Type↑1` where needed (e.g. `[Nat, Type↑0] : List(Type↑1)`), while `$TypeOf(Nat)` continues to report the minimal canonical type `Type↑0`.
- *Per-level bounded lattice:* Each universe level $ell$ has its own distributive lattice with bottom `Empty↑ℓ`, top `Any↑ℓ`, join `Union↑ℓ` (`∪`), and meet `Intersection↑ℓ` (`∩`).

== B.2 Predicative `Prop↑ℓ` and Reflective Embeddings

Because Wombat treats indexed type and `Prop` constructors as reflective embeddings (`<=>>`), an impredicative `Prop : Type↑0` would violate Cantor's theorem by injecting `Type↑1 * Type↑1` into `Prop↑0`. Wombat4 therefore stratifies `Prop` predicatively:
- For every level $ell$, `Prop↑ℓ isa Type↑ℓ` and `Prop↑ℓ : Type↑(ℓ+1)`.
- `Eq%(T) : T * T <=>> Prop↑ℓ` for `T : Type↑ℓ` (safe since `Prop↑ℓ : Type↑(ℓ+1)`).
- `Isa%↑ℓ : Type↑ℓ * Type↑ℓ <=>> Prop↑(ℓ+1)` and `ConvertsTo%↑ℓ : Type↑ℓ * Type↑ℓ <=>> Prop↑(ℓ+1)`.
- Quantifiers `∀%` and `∃%` over `X : Type↑ℓ` with body in `Prop↑k` live in `Prop↑(ℓ ⊔ k)`.
- Inductive `NewType` specs (`NatSpec`, `ListSpec(X)`) use universal-property recursors (`foldUnique`), keeping all rigidity proofs completely predicative.

== B.3 Level Typing Rules for Wombat4 Constructs

Let `A : Type↑ℓ₁` and `B : Type↑ℓ₂`:

#table(
  columns: (auto, auto),
  inset: 6pt,
  align: left,
  [*Construct*], [*Resulting Universe*],
  [`Type↑ℓ`, `Prop↑ℓ`], [`Type↑(ℓ+1)`],
  [Ground types (`Unit`, `Bool`, `Atom`, `Nat`, `Int`, `Rational`, `Real`, `String`, `TimeOrder`)], [`Type↑0`],
  [`Empty↑ℓ`, `Any↑ℓ`], [`Type↑ℓ`],
  [`A ∪ B`, `A ∩ B`, `A * B`, `DisjointUnion(.a -> A, .b -> B)`], [`Type↑(ℓ₁ ⊔ ℓ₂)`],
  [`Union(S)` for `S : Set(Type↑ℓ)`], [`Type↑ℓ`],
  [Arrows (`=>`, `=>>`, `~>`, `~>>`, `<=>>`, `<<=>>`, `🕱...`) from `A` to `B`], [`Type↑(ℓ₁ ⊔ ℓ₂)`],
  [Containers (`List(A)`, `Set(A)`, `MultiSet(A)`, `Vector(n, A)`, `Assignable(A)`)], [`Type↑ℓ₁`],
  [Subset `A // P` for `P : A =>> Prop↑k`], [`Type↑(ℓ₁ ⊔ k)` (or `Type↑ℓ₁` when `k ≤ ℓ₁`)],
  [Quotient `QuotientType(A, E)` (`E.Rel% : A * A <=>> Prop↑ℓ₁`)], [`Type↑ℓ₁`],
  [Structure `< : f₁:F₁; ...; fₙ:Fₙ; >` (`Fᵢ : Type↑ℓᵢ`)], [`Type↑(ℓ₁ ⊔ ... ⊔ ℓₙ)`],
  [`NewType` from `Spec : Type↑ℓ =>> StructureType↑(ℓ+1)`], [`Type↑ℓ`],
  [`∀%`, `∃%` over `X : Type↑ℓ` with body in `Prop↑k`], [`Prop↑(ℓ ⊔ k)`],
  [`And%`, `Or%`, `Implies%`, `Iff%` on `Prop↑ℓ₁`, `Prop↑ℓ₂`], [`Prop↑(ℓ₁ ⊔ ℓ₂)`],
)

For example, `Magma` has field `T : Type↑ℓ` (whose type lives in `Type↑(ℓ+1)`) and `op : T * T =>> T` (in `Type↑ℓ`), so `Magma↑ℓ : Type↑(ℓ+1)`. Similarly, `TypeCat` (`Ob = Type↑ℓ : Type↑(ℓ+1)`, `Hom = (X =>> Y) : Type↑ℓ`, lifted via cumulativity) automatically sits in `Category↑(ℓ+1)`.

== B.4 Inference, Defaulting, and Displacement Arity

1. *Fresh metavariables (typical ambiguity):* Every unannotated occurrence of `Type`, `Prop`, `Empty`, `Any`, or any polymorphic definition/operator receives fresh level/displacement metavariable(s).
2. *Constraint graph & cycle detection:* Typing emits weighted difference/join constraints (`u + 1 ≤ v`, `u ≤ v`, `u ⊔ v ≤ w`) into a `mugen` constraint graph. Any strictly positive cycle (`u < ... < u`) is rejected immediately as a universe paradox with a trace of the circular chain.
3. *Auto-generalisation vs. ground defaulting:*
   - *Inside definitions:* Unconstrained level variables are automatically generalised as implicit `mugen` displacement parameters. By default, a definition receives a *single* displacement parameter (`Category↑+1`, with cumulativity lifting smaller fields such as `Hom` when needed); multi-level tuples (`Category↑(1, 0)`) are supported when requested explicitly.
   - *At ground / top-level expressions:* Unconstrained level variables default to the minimal valid level (topological longest-path from `0`).
   - *Separate compilation:* `.wi` interfaces export each symbol's minimal `mugen` displacement signature.

== B.5 Uniform Explicit Syntax on Any Identifier or Operator

When explicit levels or shifts are desired, a tight right-breaking suffix (no leading whitespace, placed *after* `%`/`?` and trailing primes `'`) attaches to *any* identifier or operator:

- *Primary Unicode marker:* `↑<level-spec>` (e.g. `Type↑0`, `Category↑+1`, `=>>↑u`, `∀%↑(u+1)`).
- *ASCII fallback:* `^^<level-spec>` (e.g. `Type^^0`, `Category^^+1`, `=>>^^u`; zero conflict with binary `^` exponentiation).
- *Superscript digit shorthand:* Unicode superscripts `⁰`, `¹`, `²`, ... as sugar for `↑0`, `↑1`, `↑2` (e.g. `Type⁰`, `Type¹`, `Prop⁰`).

Supported `<level-spec>` forms:
- *Absolute level:* `↑0`, `↑1`, `↑2` (or `⁰`, `¹`, `²`).
- *Relative `mugen` displacement:* `↑+1`, `↑+2`, `↑+d` (shifts all universe parameters of the symbol by `+k`).
- *Level variable binding & reference:* reuses Wombat's backtick conventions — #raw("↑`u") (new local level variable), #raw("↑``u") (implicit `foreach` level variable), `↑u` (reference).
- *Compound expression or multi-level tuple:* `↑(u+1)`, `↑(u ⊔ v)`, `↑(1, 0)`.

*Attachment rules:*
- *Identifiers:* `Type↑0`, `Prop↑u`, `Category↑+1`, `Category↑(1, 0)`, `Eq%'↑1`, `id↑1(Type↑0)`.
- *Single-token operators:* `=>>↑1`, `<=>>↑u`, `∀%↑1`, `∃%↑u`, `∪↑1`, `//↑1`, `=%↑1`, `+↑1`, `∅↑0`.
- *Multi-suboperator operators:* attach to the opening/primary suboperator — `<↑1 : ... >`, `{↑u ... =>> ... : ... }`, `isa↑1`, `convertsTo↑1`, `foreach↑u ... do ... od`.
- *User-defined operators:* work automatically with zero extra declarations.

*Lexer & parser architecture:* The lexer (`src/lexer.py`) recognises the optional universe suffix on both identifiers and `OperatorOnly` tokens, stores the parsed level expression in `Token.level_annot`, and keeps `TokTT.text` as the bare base name. Consequently, `src/woperator.py` needs *zero* duplicate operator entries for levelled variants, and `src/compiler.py` propagates `Token.level_annot` directly onto AST nodes.

#pagebreak()
= Appendix C: Separate Compilation, Compiler, and Runtime Implications

This appendix outlines how Wombat4's rigid multi-implementation `NewType`s and `mugen` universes integrate with separate compilation, compiler optimization, and runtime execution.

== C.1 Separate Compilation Scheme (`%^package`, `%^import`, `%^export`)

Compilation units split into *specification interfaces* (`.wh` -> `.wi`) and *implementation/program units* (`.w` -> `.wo`):
- *Interface units (`.wh` -> `.wi`):* Declare `%^package`, `%^import`, `%^export`, lexical/operator grammar, `StructureType` interfaces, rigid `NewType` specs (`$spec` + `Unique`), derived properties (`isEqual`), `isa`/`convertsTo` rules, and exported `Prop` signatures plus minimal `mugen` displacement signatures. They commit to *no* concrete representation.
- *Implementation units (`.w` -> `.wo`):* Import spec interfaces and provide `implementedBy` models, `🕱`-discharged `fastOverride` kernels, verified `fastConvert` homomorphisms, pragmas, and executable code — compiled independently without seeing other implementations of the same `NewType`.
- *Link & Coherence Phase:* Merges `.wi` and `.wo` units. Crucially, `implementedBy` on a rigid `NewType` has *no orphan problem*: independently compiled implementations (`ConsList`, `ArrayList`, `RopeList`) compose at link time with zero conflict because `NewTypeData.Unique` guarantees every conversion diamond commutes automatically. Cross-unit `isa`, `convertsTo`, `isEqual`, and `+` diamonds are verified by the linker's proof checker.

== C.2 Compiler Pipeline (Two-Level IR and Representation Selection)

1. *Semantic IR (SIR):* Operates purely on abstract `NewType`s, subset refinements, and verified algebraic laws (proof witnesses are erased to 0 bits after checking). Algebraic optimizations (fusion, constant folding, lattice narrowing) run safely here.
2. *Representation-Assigned IR (RIR):* Assigns every `NewType` SSA value one of:
   - `Static(Impl_k)` — zero-overhead pinned representation with direct calls to `Impl_k`'s verified `fastOverride` kernels (guided by pragmas such as `{% useImpl List.ArrayList %}` or flow-sensitive cost-model analysis across def-use chains),
   - `Unboxed(MachineRep)` — bounded subset lowering (e.g. `Nat64` -> unboxed 64-bit register),
   - `Dynamic(T)` — boxed representation capable of holding any registered implementation of `T` and migrating at runtime (`{% implPolicy adaptive %}`).
3. *Verified converters & fusion:* Any `fastConvert` proved to be a `T.$spec`-homomorphism is automatically promoted as the computational realization of the unique isomorphism, and adjacent producer-converter-fold chains may be deforested.

== C.3 Runtime Environment and Adaptive Migration

Dynamic values of a rigid `NewType` `T` use a lightweight tagged header `(AbstractTypeId(T), RepId, Stats)` plus payload (with inline small-value optimization for small integers or short sequences):
- *Abstract reflection:* `$TypeOf` inspects only `AbstractTypeId(T)`, never `RepId`.
- *Dispatch:* Unary operations use per-type dispatch tables accelerated by inline caches. Binary operations (`append`, `eq`) take a fast same-`RepId` path, check for specialized cross-rep kernels (e.g. wrapping an `ArrayList` as a leaf chunk inside a `RopeList` in $O(log n)$), or convert the smaller operand via the link-time `ConverterTable`.
- *Amortized adaptive migration:* To prevent thrashing on $O(n)$ conversions, runtime migration follows a competitive ski-rental / hysteresis rule: migrate an object (or patch its allocation site) only once cumulative excess slow-path work exceeds a small constant multiple of conversion cost. Because pure Wombat values are immutable, in-place migration is a safe benign race; inside `Assignable(T)` cells, migration updates the stored payload/tag while preserving cell identity and `TimeOrder`.
- *Lazy coinductive conversion & FFI pinning:* Infinite types (`Stream(X)`, computable `Real`) convert via lazy streaming transducers rather than eager materialization. External `Action`s (I/O, GPU DMA, C FFI) pin an explicit ABI layout (`{% pinRep ... %}`) at the boundary.
