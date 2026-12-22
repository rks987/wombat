#set document(title: "Wombat4 Technical Specification")
#set page(margin: (x: 2.2cm, y: 2.2cm), numbering: "1")
#set text(
  font: ("Libertinus Serif", "STIX Two Text", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
  size: 10.5pt,
)
#show raw: set text(
  font: ("DejaVu Sans Mono", "Noto Sans Mono", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
)
#set heading(numbering: "1.1")

= Wombat4 Technical Specification

Wombat (design version 4) is a general-purpose programming language designed to unify practical software engineering with formal mathematical statements and proofs. Its pure mathematical core is the internal language (Mitchell–Bénabou language) of an *Elementary Topos* with adhesive subtyping and a Kelly/Lawvere hierarchy of *Types*, *Classes*, and *Structures* — while keeping all of that foundational machinery invisible to the ordinary programmer.

== Design Heritage and Philosophy

Wombat4 draws selectively on ideas from landmark languages and category theory:
- *Algol 68 (and assembly languages):* Identifiers stand for immutable values. Mutable state is represented by an `Assignable` (Robert Harper's terminology) — an immutable reference handle accessed through time-ordered actions. In honour of Algol 68, some block brackets use reversed keywords (e.g., `foreach ... do ... od`).
- *Simula 67 & Python:* A `Structure` is formed from an expression whose introduced bindings remain externally accessible via dot notation (atom lookup). Every type in Wombat is either a small `Structure` (a finite-limit record), a rigid `NewType` characterised up to unique isomorphism by a large `Structure` (a categorical sketch/theory), or a primitive builtin.
- *Mercury:* Has a lot of interesting ideas that I should re-examine. The one that made it into wombat is procedures that can run forward and backward. As in Mercury, even `2+x=5` will work.
- *Elementary Topos & Subobject Classifier (`Prop` = $Omega$):* Propositions live inside the small topos as the subobject classifier `Prop` with truth values `⊤` (`$Top`) and `⊥` (`$Bottom`), proof irrelevance, and propositional extensionality. Proposition-related names and operators carry a trailing `%` by convention (e.g., `Eq%`, `Isa%`, `And%`, `Implies%`, `=%`).
- *Category Theory (Kelly, Lawvere, Mac Lane):* Ordinary programming lives in small sets (`Type`) and truth values (`Prop`). Large collections such as `Type` itself, `Monoid`, and `Ob(Category)` are *Classes* (`Class`), preventing Russell's paradox without cluttering code with universe numbers. Under the hood, `Class` floats smoothly via a `mugen` size-stratification engine so higher constructions (`CAT`, functor categories) never hit a 2-level wall.
- *Agda-inspired User-Defined Operators:* Nearly all syntax is defined as mixfix/repeating operators mapping to procedure calls, giving mathematical notation first-class status.
- *Adhesive Type Lattice:* Types sit in a bounded distributive order lattice (`isa`, `Union`, `Intersection`, `Empty`) whose joins and meets along `isa` monomorphisms (`<=>>`) are adhesive pushouts and pullbacks in the topos. This lattice also replaces ad-hoc interfaces, traits, or typeclasses.
- *Ben Hutchison*, co-founder and organizer of the Melbourne Compose discussion group on functional programming, 
 was kind enough to invite me to talk, and his feedback led to the current design where there is no interface 
 (trait behaviour) system, and that work is all handled now 
 in the type hierarchy and type properties.
- *Google's Gemini Neon(high)*. I got stuck in the design because of my lack of understanding of mathematical 
  logic and computer science. Neon solved those problems in our discussions, and then wrote all the code 
  beyond the initial syntax.

*A philosophical note on infinity:* Physically, computers only manipulate finite representations. Unlimited mathematical objects (such as `Nat`, `Real`, or functions `Nat =>> Rational`) are realised through finite algorithms acting on finite data. So we are restricted to dealing with computable entities, of which there are only a countable infinity. This is no problem for practical programming work — indeed, Wombat's pure topos has a direct computable model in Hyland's *Effective Topos* ($bold("Eff")$), alongside its classical model in $bold("Set")$. To do mathematics beyond computable entities — for example, to work in a mathematical universe with an uncountable infinity of `Real` numbers — one asserts the existence of a noncomputable entity or classical principle as an axiom, or as an input proposition to a procedure, and deduces the consequences. See https://wombatlang.blogspot.com/2025/11/the-nature-of-infinite-things.html.

= Syntax, Tokens, and Operators

== Lexical Rules

- *Plain identifiers:* Start with an ASCII letter or Greek letter, followed by letters, digits, or `_`, with an optional `%` (`Prop`-related) or `?` (`Bool`-returning), followed by zero or more trailing primes `'` (which always follow `%`/`?`, e.g. `Eq%'`, `isZero?'`).
- *New identifiers:* A leading backtick #raw("`") introduces a fresh identifier in the current scope (e.g. #raw("`x"), #raw("Nat`n")). A double backtick #raw("``") introduces a fresh *free* identifier with an implicit `foreach` spanning the smallest enclosing statement covering all coupled uses (e.g. #raw("``T:Type")). Sequences of backticks break on the left; sequences of primes break on the right.
- *Wildcard:* `_` denotes an anonymous ignored value.
- *Special `$` identifiers:* Reserved compiler intrinsics begin with `$`:
  - `$in` (or `$`): closure input parameter,
  - `$out`: closure output value,
  - `$self`: the carrier/structure being defined inside a `Structure` or `NewType` spec,
  - `$base`: the carrier type field inside algebraic/interface structures,
  - `$spec`: property returning a `NewType`'s defining specification structure,
  - `$TypeOf`: returns the minimal canonical type of a value,
  - `$Top` (`⊤`): canonical always-inhabited truth proposition (`Prop`),
  - `$Bottom` (`⊥`): canonical always-empty false proposition (`Prop`),
  - `$TBS`: placeholder proof witness ("to be supplied", analogous to `sorry` in Lean),
  - `$builtin`: namespace of primitive types and axioms.
- *Constants and atoms:* Decimal numbers (`42`, `3.14`), double-quoted strings (`"hi"`), and `Atom` literals (`.` followed by an identifier, e.g. `.addMonoid`, `.left`). Numeric and string literals are claimed by types exposing a `.fromConstant` property.
- *Comments & pragmas:* `#` introduces a line comment. `{% ... %}` encloses compiler, proof, or representation pragmas (e.g. `{% apply name %}`, `{% useImpl List.ArrayList %}`).
- *Explicit size suffixes (rare):* When doing higher category theory (`CAT`, conglomerates), any identifier or operator may carry an optional tight size/displacement suffix (`↑`, ASCII `^^`, or superscript digits `⁰¹²`) immediately after primes — see Appendix B.

== User-Defined Operators

Nearly all syntax is expressed as operators consisting of *suboperators* (keywords or symbol tokens) interspersed with operand slots. An operator with $n$ mandatory suboperators has $n + 1$ slots (one before the first suboperator and one after each), each either expecting an operand or not. After any mandatory suboperator, there may be optional (0 or 1) or repeating (0 or more) suboperators (for example, `,` for tuples and `*` for tuple types are repeating, non-associative operators; unary prefix `,x` creates a 1-tuple `Tuple[T]`).

- *Procedure call (`[" "]`):* There is a single implicit space/juxtaposition suboperator, represented by `[" "]`, with no distinction between `f(x)`, `f x`, `T.prop`, and #raw("Nat`n"). It arises strictly whenever an operand expecting nothing after it is followed by an operand expecting nothing before it (so `2+3` and `2 + 3` parse identically). Because `[" "]` is an ordinary suboperator, other operators may also use `[" "]` as a suboperator (parenthesize a procedure call whenever `[" "]` has a different meaning inside an enclosing operator). Consequently, an operator ending without an operand cannot share its final suboperator with one expecting a trailing operand.
- *Types as procedures:* A type `T` applied to a non-`Atom` value `x` constrains `x : T` and returns `T` (used in decorated closure heads such as #raw("Nat`n")). Applied to an `Atom` `.p`, `T.p` returns property `.p` of `T`.
- *Grouping:* `( expr )` is purely syntactic grouping. `()` is the 0-tuple `unit : Unit = Tuple[]`.
- *The 4-way operator family:* Relational operators (`<`, `<=`, `>`, `>=`, `=`, `≠`, `:`, `in`) come in four uniform forms (and comparisons chain, e.g. `a < b <= c`):
  1. `x op y` — succeeds returning the left operand (or unified value for `=`), else fails,
  2. `x op? y` — returns `Bool` (`==` is an alias for `=?`),
  3. `x op% y` — returns a `Prop` value in $Omega$,
  4. `x @op% y` — extracts a witness of `x op% y`, or fails.
  Equality compares in the `Intersection` of operand types. Most operators happen in the `Union` of the types, and that also works for equality; however, the definition of equality in `UnionType` is to move the values down to the `Intersection` of their originating types, so it is efficient to go there directly.

= Expressions, Execution, and Targeting

A Wombat file is an expression, and it is expressions all the way down, separated by `;`.

- *Execution is type narrowing:* Every expression has a type in Wombat's type lattice. Compilation (execution before time `0`) and runtime execution both narrow expression types downward:
  - Narrowing to a singleton subset type `T // [v]` (i.e. `T // { : $ =% v }`) represents a successfully evaluated value `v`.
  - Narrowing to `Empty` represents failure.
- *Failure is normal control flow ("look elsewhere"):* Because expressions can fail and trigger alternative branches, every evaluation context targets one of three modes:
  - *Target success:* `x = y` constrains `x` and `y` to be equal.
  - *Target failure:* `x = y` constrains `x` and `y` to be unequal.
  - *Don't care:* `x = y` checks equality without adding constraints.
  Prefix `|` forces *success targeting* at low precedence up to the next `;` (distinct from infix pipe `x | f`, which passes `x` to procedure `f`).
- *Concurrency and `;`:* Pure subexpressions execute outside time and advance concurrently as constraints arrive. `a ; b` discards `a`'s value, propagates failure of `a`, returns `b`, and sequences *actions* left-to-right.
- *Reflective values:* Every runtime value knows its canonical abstract `Type` (`$TypeOf(x)`), and type constructors on `Type` (such as `List`, `Set`, `Tuple` at the `Class` level) remember their parameter types. Truth values in `Prop` ($Omega$), by contrast, are extensional rather than syntactic name-tables (see Section 7 and Appendix B).

= Procedures, Closures, Branching, and Actions

== Procedure Arrows

Every procedure takes one input type (often a tuple) and produces one output type:

#block(breakable: false)[
#table(
  columns: (auto, auto),
  inset: 6pt,
  align: left,
  [*Arrow*], [*Meaning*],
  [`X => Y` / `X =>> Y`], [Partial / total pure function (morphism in the topos; executes outside time)],
  [`X ~> Y` / `X ~>> Y`], [Partial / total impure action (time-dependent; pure functions coerce to actions)],
  [`X <=>> Y`], [Embedding (monomorphism): total forward `(X <=>> Y).to(f) : X =>> Y`, partial reverse `(X <=>> Y).rev(f)` or `f⁻¹ : Y => X`, inverses where defined, with injectivity witness `(X <=>> Y).injective(f)`],
  [`X <<=>> Y`], [Isomorphism: total forward and total reverse],
  [`🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>`], [Evil variants permitted to peek under a `NewType`'s abstraction; evilness is discharged by proving semantic compliance with the declared specification],
)
]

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
  + { : $ < 2 ; { Nat`k * Nat`f => Nat//[0, 1] : n } }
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

== Unified `Structure`s: From `Complex` to `Monoid` to `Category`

A `Structure` has the form `< : body >` or `< Parent : body >`, where `Parent` is a `Structure` and `:` is always required. The body's final value is ignored; non-free identifiers introduced in the body become externally accessible properties via dot notation (`s.field`). Fields may depend on earlier fields (dependent records).

One unified syntax covers the entire mathematical gamut, with size determined *automatically* by the fields (see Appendix B):

1. *Small `Structure` (all fields live in `Type`) — directly a small `Type`, automatically rigid!*
   A small `Structure` is a finite limit (dependent product) inside the topos $cal(E)$. Because limits with named projections are unique up to unique isomorphism, small `Structure`s are *automatically rigid* and usable directly as `Type`s with zero `NewType` ceremony:
   ```
   `Complex = < : `re : Real; `im : Real; >;
   `i = @< Complex : re = 0; im = 1; >;
   ```
   (And if multiple concrete layouts such as Cartesian vs. Polar are desired, `Complex` can equally be wrapped behind an abstract `NewType` specification.)

2. *Large `Structure` (at least one field has type `Type` or `Class`) — a categorical Theory/Sketch in `Class`!*
   ```
   `Magma = < : $base = `T : Type; `op : T * T =>> T; >;
   `Semigroup = < Magma :
     `assoc : ∀%{ T`x * T`y * T`z =>> Prop : op(x, op(y, z)) =% op(op(x, y), z) };
   >;
   `Monoid = < Semigroup :
     `hasUnit% : ∃!%{ T`u =>> Prop : ∀%{ T`x =>> Prop : op(x, u) =% x =% op(u, x) } };
   >;
   ```
   A large `Structure` `S` does not merely collect bare tuples — it defines a *Category of Models* `Mod(S)` whose objects are instances of `S` and whose morphisms are structure-preserving homomorphisms (`StructureHom(s1, s2)` and `StructureIso(s1, s2)` automatically induced by `S`'s `.ids` fields). `SmallCategory` (`Ob : Type`) is a large `Structure` in `Class`; `Category` (`Ob : Class`, `Hom : Ob * Ob =>> Type`) is a very-large `Structure` whose size floats silently via `mugen`.

General `Structure` rules:
- A structure is a `Prop` iff all of its fields are `Prop`s (effectively conjunction).
- Constraining all fields still yields a *type* (with one value); the singleton extraction operator `@` extracts its unique value: `@< Monoid : T = Nat; op = addNat; ... >`.
- A child structure sits below its parent in the `isa` hierarchy when it only adds constraints (`Prop` fields) or derived properties; adding unconstrained data fields with `≥2` possible values creates an incomparable structure.
- Every structure exposes `.ids` (name-type pairs of its exposed identifiers) and `.$restriction` (additional constraints).

== Equivalence and Quotient Types

```
`Relation (``X:Type, ``Y:Type) = < : `Rel% : X * Y =>> Prop; >;
`Equivalence (``T:Type) = < Relation(T, T) :
  `refl%  : ∀%{ T`x =>> Prop : Rel%(x, x) };
  `sym%   : ∀%{ T`x * T`y =>> Prop : Rel%(x, y) Implies% Rel%(y, x) };
  `trans% : ∀%{ T`x * T`y * T`z =>> Prop : (Rel%(x, y) And% Rel%(y, z)) Implies% Rel%(x, z) };
>;
`Equality : Type`T =>> Equivalence(T) = $builtin.Equality;
`Eq%(``T:Type) = Equality(T).Rel%;
`QuotientType : (Type`T * Equivalence(T)) <=>> Type = $builtin.QuotientType;
```

In an Elementary Topos, every equivalence relation is *effective* (it has a coequalizer whose kernel pair is the relation itself). Values of `QuotientType(T, E)` are equivalence classes in `Set(T)`. Quotients do not automatically preserve operations on `T`; any operation defined on a quotient implementation must prove it respects the equivalence relation `E`.

== Rigid `NewType` Specifications and Implementations

A large `Structure` `Spec` (with carrier `$base : Type`) defines a small `NewType : Type` whenever its category of models `Mod(Spec)` is *contractible* — i.e., between any two models `s1, s2 : Spec`, there exists a *unique* structure-preserving isomorphism (`Unique%(T) = ∃!%{ T _ =>> Prop : ⊤ }`):

```
`Unique% (``T:Type) : Prop = ∃!%{ T _ =>> Prop : ⊤ };

`NewTypeData = < :
  `Spec : StructureType;   # a large Structure with `$base : Type`
  `Unique : ∀%{ Spec`s1 * Spec`s2 =>> Prop : Unique%(StructureIso(s1, s2)) };
> = $builtin.NewTypeData;
```

Because `Prop` is the small subobject classifier $Omega$ of the topos (Section 7), *Dedekind's classic 4-axiom specification of `Nat`* (as in Emily Riehl's presentation and `tests/big/natUniqueIso.w`) works directly inside the internal logic of any Elementary Topos — no extra recursor axiom is required:
```
`NatSpec = < :
  $base = `Nat : Type;
  `zero : Nat;
  `succ : Nat <=>> Nat;
  `succNotZero : ∀%{ Nat`n =>> Prop : Neq%(Nat)(succ n, zero) };
  `induct : ∀%{ (Nat =>> Prop)`p =>> Prop :
    (p(zero) And% ∀%{ Nat`n =>> Prop : p(n) Implies% p(succ n) })
    Implies% ∀%{ Nat`n =>> Prop : p(n) }
  };
>;
`Nat = NewType @< NewTypeData : Spec = NatSpec; Unique = natSpecUniqueIso >;
```

- *Models (`implementedBy`):* Concrete implementations attach to a `NewType` either as a model of `T.$spec` (`Nat implementedBy NatBinary`) or as a quotient model (`Rational implementedBy (UnNormRat, UnNormEquiv, toRat)`). Primitive types come from `$builtin.*` with axiomatic properties.
- *Post-hoc extension (`isEqual`):* Derived operations and algebraic interfaces (e.g. `.addMonoid`, `.mulMonoid`) are attached without mutating structures by extending `T.$spec` and equating the resulting `NewType` via `isEqual`. Polymorphic operators (`+`, `×`) dispatch via the type lattice (e.g. `Union($TypeOf(x), $TypeOf(y)).addMonoid.op(x, y)`).

= The Adhesive Type Lattice, Subsets, and Conversions

== Subtyping via `isa` and Adhesive Pushouts/Pullbacks

Subtyping is defined by declared monomorphisms (embeddings):
```
Int isa Rational by { Int`n <=>> Rational : n / 1 };
```
This witnesses `Isa%(Int, Rational)`. Lower types convert upward infallibly and inherit all properties from higher types; higher types convert downward fallibly. Reflexive and transitive closure yields a partial order, completed to a distributive lattice via `Union` (`∪`, `⋃`, LUB) and `Intersection` (`∩`, `⋂`, GLB):

- *Adhesive topos semantics:* Every Elementary Topos is an *adhesive category* (Lack & Sobociński): pushouts along monomorphisms (`<=>>`) preserve monomorphisms and form van Kampen squares. Accordingly:
  - `UnionType(Y, Z)` is the *pushout* of `Y ← (Y ∩ Z) → Z` along `isa` embeddings: values from `Y` and `Z` are glued precisely along their common intersection `Y ∩ Z` (so if `X isa Y` and `X isa Z`, two values in `UnionType(Y, Z)` are equal iff they come from the same `X` value).
  - `IntersectionType(Y, Z)` is the *pullback* of `Y → (Y ∪ Z) ← Z`, inheriting the properties of both `Y` and `Z`.
- *Reduction rules:* If `X isa Y`, then `Union(X, Y) = Y` and `Intersection(X, Y) = X` (reducing finite sets to antichains). `Union` and `Intersection` flatten nested occurrences, and `Intersection` distributes over `Union`.
- *Bottom (`Empty = Union(∅) : Type`) & `Combinable`:* The initial object `0` of the topos — no values and *all* compatible properties. Combining matching properties across types (for `Empty.<prop>`, `Union(A, B).<prop>`, or explicit `s1 + s2`) is governed by the standard `Combinable` structure (#raw("< : $base = `T:Type; `combine : T * T => T; `idem%; `comm%; `assoc%; >")), attached as `.combinable` with canonical derivations:
  - *`Distinguishable` types* (`Nat`, `Int`, `Rational`, `Real`, `FiniteFloat64`, `Bool`, `String`, `Atom`, `Unit`): combine requires equality (`=` — fails on disagreement on overlapping carriers; disjoint carriers in a union combine into `Union` and narrow uniquely in any typed context).
  - *Procedures (`=>`):* combine via commutative `+`.
  - *Compound `Structure`s & `Tuple`s:* combine field-by-field / element-by-element recursively via each field's `.combinable`.
  - *`Type`:* combine by `Union`; *`Prop`:* combine by `And%`.
  Thus `Empty.addMonoid.op` dispatches cleanly across both `Nat` and `String` while `Empty.addMonoid.T` is `Union(Real, String)` and `hasUnit%` combines cleanly by `And%` (with `.unit` derived on concrete carriers by topos definite description — so `(Nat.addMonoid + Nat.mulMonoid).unit` and `.op(2, 3)` fail cleanly on the overlapping carrier `Nat`), and `Float64` exposes no `.combinable` (since `NaN` breaks reflexivity).
- *Top (`Any = Intersection(∅) : Class`):* All typed values across all `Type`s, with no properties other than attempted downcast. Because there is no small universal set in a topos, `Any` lives at `Class` (for any finite program, finite joins stay small in `Type`).
- *Infinite chains:* Upward chains yield a colimit `Union` whose values are in any member and properties are in all; downward chains yield a limit `Intersection` whose values are in all members and properties are in any (handled via proofs over their generating procedures).

Covariant lifting over collections uses `foreach`, allowing `[] : List(Empty)` to upcast to any `List(T)`:
```
foreach X:Type, Y:Type, p:Isa%(X, Y) do
  List(X) isa List(Y) by { List(X)`lx <=>> List(Y)`ly :
    ly = map({ X`x =>> Y : x : Y }, lx);
    lx = map({ Y`y => X : y : X }, ly);
  };
od
```

== Subset (Refinement) Types (`//`)

In a topos, every characteristic map `P : T =>> Prop` classifies a unique subobject `T // P ↣ T` (the pullback of `⊤ : 1 -> Prop` along `P`). `T // P` inherits all of `T`'s properties (shorthand: `PosInt = Int // { : $ >% 0 }`), and implication between predicates induces `isa` edges. For `S = T // P`, #raw("S.witness : S`x =>> P(x)") extracts the predicate witness, and #raw("S.from : (T`x * P(x)) =>> S") packs a value with its proof.

Two distinguished subset types drive execution:
- Singletons `T // { : $ =% v }` (fully evaluated values, including constants such as `42`),
- `Empty` (failed evaluations).

A convenient abbreviation is to supply a `Set(T)` instead of a predicate procedure. As always, `Set`s are usually given as `List`s which convert to `Set`s — so for a singleton `Nat` we can write `Nat//[42]`, and for `{0, 1}` we can write `Nat//[0, 1]`.

== One-Way Conversions (`convertsTo`) and the Universal Conversion Rule

One-way conversions are declared with `X convertsTo Y by { X =>> Y : ... }`, witnessing `ConvertsTo%(X, Y)` (reflexive and transitive, not symmetric). Every `Isa%(X, Y)` implies `ConvertsTo%(X, Y)`. Standard collection conversions form the chain `Tuple -> List -> MultiSet -> Set -> subset Type`.

*Universal Conversion Rule (`X` to `Y`):*
1. Let `ConvertsToY = Union { B | ConvertsTo%(B, Y) }`.
2. Convert the value from `X` down to `Intersection(X, ConvertsToY)` (may fail).
3. Convert from there up to `Y` (always succeeds).

*Diamond compatibility (compiler proof obligation):* Whenever multiple conversion paths exist between overlapping source and destination types, every conversion diamond must agree (yield equal results in the intersection of target types).

= Propositions (`Prop` = $Omega$), Equality, and Proofs

- *Subobject classifier (`Prop : Type`):* `Prop` is the small object $Omega$ of truth values in the topos, with:
  - `⊤` (`$Top`) — always witnessed (truth; `@⊤` succeeds),
  - `⊥` (`$Bottom`) — always empty (falsity; `Not% P = P Implies% ⊥`),
  - *Proof irrelevance:* every `P : Prop` has 0 or 1 witness (#raw("∀%{ P`p * P`q =>> Prop : p =% q }")),
  - *Propositional extensionality:* `(P Iff% Q) Iff% (P =% Q)`,
  - *Decidable truth values:* `Bool isa Prop` (`Bool.true ↦ ⊤`, `Bool.false ↦ ⊥`), where `Decidable(T, P)` means `P : T =>> Prop` factors through `Bool ↣ Prop`.
- *Equality (`Eq%`, `Neq%`):* Every `T : Type` defines `Eq%(T) : T * T =>> Prop` and `Neq%(T)(x, y) = Not%(Eq%(T)(x, y))`. Function equality is extensional:
  ```
  foreach X:Type, Y:Type, f:(X =>> Y), g:(X =>> Y) do
    Eq%(X =>> Y)(f, g) =
      ∀%{ X`x1 * X`x2 =>> Prop : Eq%(X)(x1, x2) Implies% Eq%(Y)(f x1, g x2) };
  od
  ```
  Partial functions compare via `Totalise` into the partial-map classifier `Total(Y)` (where `DisjointUnion(.succeed -> Y, .fail -> Unit)` classifies decidable runtime failure, and general partiality in a topos is `Σ_{P:Prop} (P =>> Y)`). Infix `x =% y` compares in `Intersection($TypeOf(x), $TypeOf(y))`. Equality witnesses provide `.sym`, `.trans(...)`, `.bothSides(f)`, and `.subst(P, px)`.
- *`Distinguishable`:* `Distinguishable(T) = Decidable(T * T, Eq%(T))` holds for primitive and inductive data types (their diagonal is complemented in the topos), and does not hold for general procedures or `Real`.
- *Canonical Mitchell–Bénabou proof combinators:*
  - `@P` proves/extracts the witness of `P : Prop` (`@⊤` always succeeds; `@⊥` always fails).
  - `P And% Q`: intro `p and% q`; elim `.left`, `.right`.
  - `P Or% Q`: symmetric intro `toOr p` / `toOr q`; elim `pq.elim(f, g)` into any `Prop`.
  - `Not% P` (`= P Implies% ⊥`): elim `contradict(p, np) : Empty` (upcasts to any target type).
  - `P Implies% Q`: `toImplies%` (`(P =>> Q) <<=>> (P Implies% Q)`); elim `imp.given(p)`.
  - `∀%`: `toForAll%`; elim `allP.at(x)`. Over any small `X : Type`, #raw("∀%{ X`x =>> Prop : P(x) } : Prop") stays small!
  - `∃%`: `toExists%(x, px)`; elim #raw("(`x, `px) = exP.pickOne") introduces a local variable in `X // P` that may eliminate into any `Prop` (or into a value proved independent of the witness, preserving constructive topos soundness without requiring the Axiom of Choice).
  - `∃!%`: derived unique existence; elim `ex1P.pickIt` extracts the unique morphism/value (100% constructively valid in every Elementary Topos!).

= Actions, Time, and Temporal Logic (TLA+)

Pure expressions (`=>`, `=>>`) live timelessly inside the small topos $cal(E)$. Interaction with mutable state, concurrency, and the external world is mediated by *Actions* (`~>`, `~>>`), ordered by `TimeOrder` and specified/verified using *Temporal Logic of Actions (TLA+)* embedded directly in Wombat's small `Prop` ($Omega$).

== `TimeOrder`, Actions (`~>`, `~>>`), and Sequencing (`;`)

- *`TimeOrder`:* A primitive linear order in `Type` (`TimeOrder : Type`). Every executed action call carries distinct start and end stamps in `TimeOrder`, forming a total order across executed calls. Pure expressions between actions have no `TimeOrder` stamp and execute concurrently outside time.
- *Pure-to-action coercion:* Pure functions embed automatically into actions: `(X =>> Y) isa (X ~>> Y)` and `(X => Y) isa (X ~> Y)`.
- *Sequencing (`;`):* In `a ; b`, `a`'s value is discarded, failure of `a` propagates, and `b`'s value is returned. Whenever `a` and `b` are actions, `;` imposes `end(a) < start(b)` in `TimeOrder`; when `a` and `b` are pure, they remain timeless and may advance concurrently.
- *Transactional partial actions (`~>`):* If a partial action fails (narrows to `Empty`), any tentative mutable-state updates performed inside that failing branch are rolled back, preserving clean failure-driven branching with `+` and `~`.

== Mutable State: `Assignable(X)`, `Pointer(X)`, Lifetimes, and Memory Safety

Following Algol 68 and Robert Harper, identifiers always denote *immutable values*. Mutable state is represented by an immutable reference handle in `Type`. Experience with Algol 68 showed that over-eager implicit dereferencing makes moving, storing, and passing pointer values awkward; Wombat4 therefore provides *two* twin handle constructors (`Assignable : Type <=>> Type` and `Pointer : Type <=>> Type`), combined with four explicit lifetimes and borrow-checker-free memory safety:

- *`Assignable(X)` — implicit dereferencing (`Assignable(X) convertsTo X`):* In direct homage to Algol 68's dereferencing coercion and Wombat's Universal Conversion Rule (Section 6.3), every `Assignable(X)` converts automatically to `X` by executing a read action at the current `TimeOrder`:
  ```
  foreach X:Type do
    Assignable(X) convertsTo X by Assignable(X).get;
  od
  ```
  Thus an assignable counter `c : Assignable(Nat)` may be read directly wherever a `Nat` is expected (e.g. `c + 1` or `n = c`), while explicit `c.get` remains available when a procedure value is needed.
- *Ban on `Assignable(Assignable(X))`:* To eliminate ambiguous double-dereferencing, `Assignable(Assignable(X))` is *statically forbidden* (as is viewing a `Pointer(Assignable(X))` via `.asAssignable`). Both `Assignable(Pointer(X))` (a re-seatable variable holding an explicit pointer, which auto-derefs at most once to `Pointer(X)`) and `Pointer(Pointer(X))` (explicit multi-level indirection) are permitted.
- *`Pointer(X)` — explicit dereferencing only (no `convertsTo X`):* `Pointer(X)` is structurally identical to `Assignable(X)` (supporting `:=`, `+:=`, `-:=`, `×:=`, `.get`, `.set`, `.isAlive`, `.lifetime`, and transactional rollback on `~>`), *except* that `Pointer(X)` does *not* implicitly convert to `X`. Writing `p + 1` or `n : Nat = p` is a type error (one writes `p.get + 1` explicitly), making pointer-to-pointer handles (`Pointer(Pointer(Nat))`), lists of pointers, and pointer-moving procedures completely immune to accidental dereferencing. Explicit `.asPointer` and `.asAssignable` views switch between the two handle types over the exact same underlying slot (preserving generation and lifetime).
- *Four Lifetimes & Zero-Friction Memory Safety (No Borrow Checker):* Rather than imposing Rust/Mojo-style borrow-checking annotations on every function signature, Wombat4 guarantees zero dangling pointers and zero silent use-after-free across four complementary allocation lifetimes:
  1. *`static` (program lifetime):* `static T init` / `static Pointer(T) init` allocates program-lifetime mutable state. It never dangles and cannot be manually `delete`d.
  2. *`local` (lexical block lifetime):* `local T init` / `local Pointer(T) init` allocates block-scoped state freed automatically when its enclosing closure exits. Lexical non-escape is enforced: a `local` reference cannot be returned from its enclosing block (directly or nested in a tuple/list/structure) and cannot be stored into any longer-lived slot (`static`, `heap`, or outer `local`/`region`). Any closure that captures a `local` handle and runs after block exit fails deterministically with `use-after-free`. Manual `delete` is rejected.
  3. *`new` + `delete` (generational heap handles):* `new T init` / `new Pointer(T) init` allocates a heap slot carrying a monotonic generation counter; every handle stores `(ref_id, gen)`. Calling `delete(p)` (`~> Unit`) increments the slot's generation counter transactionally (rolling back if a speculative `~` branch fails!). Any subsequent read, write, or compound update through `p` or any alias fails cleanly with `use-after-free`; a second `delete(p)` fails with `double-delete`; `isAlive(p)` / `p.isAlive` inspects liveness as a `Bool`.
  4. *#raw("withRegion { `r : ... }") (scoped arenas):* `withRegion` creates a scoped arena handle `r : Region` (`r.new(T, init)`, `r.new(Pointer(T), init)`, or `regionNew(r, T, init)`). Arbitrary aliasing and cyclic `Pointer` graphs are freely permitted *within* the same region (and outer regions may be referenced from inner regions). When `withRegion` exits, no handle belonging to `r` (nor `r` itself) may escape, and the entire arena is invalidated in bulk via generation bump.
- *Local Effect Encapsulation (`~>>` $arrow$ `=>>`, `~>` $arrow$ `=>`):* A closure whose stateful operations are strictly confined to fresh `local` and/or `withRegion` slots created inside its body — carrying no external `Assignable`/`Pointer`/`Region`/`ActionStream` in its domain or codomain, never touching captured outer mutable references, `static`, `new`, `delete`, or un-encapsulated external actions — does not interact with the caller's `TimeOrder` or external state. Wombat4 therefore promotes such closures automatically from `~>>` to pure `=>>` (and `~>` to `=>`) and isolates their private `TimeOrder` trace (analogous to Haskell's `ST` / Koka's local heap effect, with zero monad boilerplate). For example, #raw("sum = { List(Nat)`l ~>> Nat : `s = local Nat 0; for `i in l do s +:= i od; s }") promotes automatically to `List(Nat) =>> Nat` and can be called safely inside pure expressions and pure #raw("{' ... }") streams.
- *Assignment and compound updates (`:=`, `+:=`, `-:=`, `×:=`):* Writing to an `Assignable(X)` or `Pointer(X)` uses Algol 68's `:=` operator (`x := v`, an action updating `x`'s stored value at the action's `TimeOrder` step). Assigning `a1 := a2` between two `Assignable`s copies the stored value via auto-deref, whereas a `Pointer` on the right-hand side is never auto-dereferenced (use `p1 := p2.get` to copy values, or `pp := p` to move a pointer into `Assignable(Pointer(X))` or `Pointer(Pointer(X))`). Compound update operators (`x +:= d`, `x -:= d`, `x ×:= d`) perform an atomic read-modify-write step.
- *Interaction with rigid `NewType`s:* Inside an `Assignable(T)` or `Pointer(T)` for a rigid `NewType` `T` (such as `Assignable(Nat)` or `Assignable(List(X))`), handle identity and `TimeOrder` are strictly preserved while the stored immutable value of type `T` may still migrate transparently between concrete implementations (Appendix A.4 and C.3).

== Lazy Streams: `Stream(X)`, `ActionStream(X)`, `yield`, and `for`

A stream of `X` is coinductively `Stream(X) = Unit => X * Stream(X)`: stepping a stream either yields the next value paired with the continuation stream, or signals clean exhaustion when the stream ends. Rather than forcing manual continuation plumbing, Wombat4 provides generator syntax and a `for` consumer with strict purity and totality guarantees:

- *Pure vs. Side-Effectful Generators (#raw("{'") vs. #raw("{~'")):*
  - A *pure* generator starts with a primed brace #raw("{' X : ... yield(x) ... }") (or #raw("{' : ... }") with inferred element type) and produces a `Stream(X)`. Pure generators are statically forbidden from mutating `Assignable`/`Pointer` state, allocating refs, or consuming `ActionStream`s; stepping a pure `Stream(X)` is referentially transparent.
  - A *side-effectful* generator starts with #raw("{~' X : ... yield(x) ... }") and produces an `ActionStream(X)` (with `Stream(X) isa ActionStream(X)`, mirroring `=>> isa ~>>`). Pulling elements from an `ActionStream(X)` is an `Action` ordered in `TimeOrder` and participates in transactional rollback under `~`.
- *Non-Failing Totality Requirement (Clean Exit $eq.not$ Error):*
  - Because end-of-stream is represented by clean generator exit, *the expression containing `yield` must be unable to fail* (enforced statically by rejecting `@⊥`, unguarded fail-or-left guards, unguarded partial `=>`/`~>` calls, and guards appearing after `yield` inside a `~` branch; conditional filtering uses a total `~` fallback whose final branch cannot fail, or `Totalise`).
  - If an unexpected runtime failure ever occurs inside a generator (e.g. a use-after-free in #raw("{~'")), it propagates as a hard failure and is *never* swallowed as normal end-of-stream.
- *Consuming & Composing Streams (`for`, `yieldFrom`, `take`, `.next`):*
  - #raw("for `x in s do body od") (or typed #raw("for X`x in s do body od")) consumes any `Stream(X)`, `ActionStream(X)`, or `List(X)`. Inside a generator, `for` and `yieldFrom(s)` compose *lazily* (supporting infinite streams such as `natsFrom(0)` with $O(1)$ tail delegation); inside an action block, `for` executes sequentially in `TimeOrder`; as a pure expression over a finite stream/list, it returns `List(Y)`.
  - Streams also expose `.next` (and callable `s()` matching `Unit => X * Stream(X)`), `.isEmpty`, `.toList` (for finite streams), `take(n, s)`, and lazy `takeStream(n, s)`.

== Temporal Logic and TLA+ Verification inside the Topos

Rather than bolting an external logic onto the language, Leslie Lamport's *Temporal Logic of Actions (TLA+)* embeds directly inside Wombat's small topos $cal(E)$ over `TimeOrder` and the subobject classifier `Prop` ($Omega$):

- *Behaviors:* For a state space `S : Type` (such as a small `Structure` of state variables or a snapshot of `Assignable` cells), a *behavior* is an infinite trace indexed by `TimeOrder`: `Behavior(S) = TimeOrder =>> S`.
- *State predicates:* `StateProp(S) = S =>> Prop` — an ordinary subobject of `S`.
- *Step predicates (TLA+ actions):* `StepProp(S) = (S * S) =>> Prop` — a relation between pre-state `s` and post-state `s'`. Because Wombat's lexical rules (Section 2.1) already permit trailing primes `'` on identifiers, post-state variables are written directly as `x'` (e.g. `count' =% count + 1`).
- *Temporal propositions:* `TempProp(S) = Behavior(S) =>> Prop` — a predicate on behaviors. Because `TimeOrder`, `S`, and `Prop` ($Omega$) all live in `Type` (size `0`), quantifying over `TimeOrder` keeps every temporal proposition inside small `Prop`, with zero size escalation and zero risk of paradox.

Following Wombat's `%` convention for `Prop`-valued constructs, the TLA+ temporal operators are:

#block(breakable: false)[
#table(
  columns: (auto, auto),
  inset: 6pt,
  align: left,
  [*Operator / Name*], [*Meaning (for behavior $sigma$ at time $t$)*],
  [`□% P` / `Always%(P)`], [Safety / invariance: $forall t' >= t. P(sigma|_(t'))$ ($P$ holds now and at all future times)],
  [`◇% P` / `Eventually%(P)`], [Liveness / reachability: $exists t' >= t. P(sigma|_(t'))$ (dual `Not%(□%(Not% P))`)],
  [`◇□% P` / `EventuallyAlways%(P)`], [Stabilization / persistence: $P$ eventually becomes permanently true],
  [`□◇% P` / `AlwaysEventually%(P)`], [Recurrence / responsiveness: $P$ holds infinitely often],
  [`P ↝% Q` / `LeadsTo%(P, Q)`], [Progress: `□%(P Implies% ◇% Q)` — whenever $P$ holds, $Q$ eventually holds],
  [`P Until% Q` / `P WeakUntil% Q`], [Strong until ($P$ holds until $Q$ eventually holds) and weak until (or $P$ forever)],
  [`[A]_v` / `StepStutter(A, v)`], [Stuttering step: `A Or% (v' =% v)` — either an `A`-step or `v` is unchanged],
  [`⟨A⟩_v` / `StepStrict(A, v)`], [Non-stuttering step: `A And% (v' ≠% v)` — an `A`-step that changes `v`],
  [`Enabled%(A)`], [State predicate holding at `s` iff #raw("∃%{ S`s' =>> Prop : A(s, s') }")],
  [`WF%(v, A)`], [Weak fairness: `◇□%(Enabled% ⟨A⟩_v) Implies% □◇% ⟨A⟩_v`],
  [`SF%(v, A)`], [Strong fairness: `□◇%(Enabled% ⟨A⟩_v) Implies% □◇% ⟨A⟩_v`],
)
]

A canonical TLA+ specification takes the form `Spec = Init And% □%[Next]_v And% Fairness`:

```
`CounterState = < : `n : Nat; `done : Bool; >;

`CounterInit : StateProp(CounterState) =
  { CounterState`s =>> Prop : (s.n =% 0) And% (s.done =% Bool.false) };

`CounterStep : StepProp(CounterState) =
  { CounterState`s * CounterState`s' =>> Prop :
    ((s.n <% 10) And% (s'.n =% s.n + 1) And% (s'.done =% Bool.false))
    Or%
    ((s.n =% 10) And% (s'.n =% s.n) And% (s'.done =% Bool.true))
  };

`CounterVars = { CounterState`s =>> Nat * Bool : (s.n, s.done) };

`CounterSpec : TempProp(CounterState) =
  CounterInit And% □%[CounterStep]_CounterVars And% WF%(CounterVars, CounterStep);

# Safety (always n <= 10) and Liveness (eventually always done = true):
`CounterSafe% = CounterSpec Implies% □%{ CounterState`s =>> Prop : s.n <=% 10 };
`CounterLive% = CounterSpec Implies% ◇□%{ CounterState`s =>> Prop : s.done =% Bool.true };

# Imperative realization using Assignable(Nat) and implicit dereferencing:
`runCounter = { Unit ~>> Nat :
  `c = new Nat 0;
  c +:= 1;          # atomic read-modify-write action
  c                 # Assignable(Nat) convertsTo Nat (reads current value)
};
```

- *Stuttering invariance & refinement (the stateful counterpart of rigidity):* In pure Wombat, rigid `NewType`s permit freely swapping concrete implementations because pure code cannot observe internal representation. In stateful and concurrent Wombat, stuttering invariance (`[Next]_v`) plays the exact dual role: a faster implementation (an amortized resize, a multi-step lock-free update, or an in-place adaptive migration inside `Assignable(T)`) may perform extra internal micro-steps that leave the abstract state projection `v` unchanged and still satisfy *refinement* (`ImplSpec Implies% AbstractSpec`) via a refinement mapping into `S`.
- *Inductive proof rules inside Wombat's proof checker:*
  - *Inductive Invariance (`INV1`):* To prove `Spec Implies% □% Inv`, it suffices to prove the base case `Init Implies% Inv` and step preservation `(Inv And% [Next]_v) Implies% Inv'`.
  - *Liveness & Progress (`↝%`):* Proved via transitivity of `↝%`, fairness (`WF%`/`SF%`), and well-founded descent (e.g. a variant into `Nat`).
- *Executable verification (Trace Monitor & Finite-State Model Checking):* Every execution of Wombat actions records a `TimeOrder`-stamped behavior trace that can be monitored directly against `□%`, `◇%`, `◇□%`, `□◇%`, `↝%`, and `Until%`. For finite-state specifications, a built-in TLC-style model checker explores reachable states (respecting `WF%`/`SF%`) to check safety invariants and liveness properties, reporting minimal counterexample traces or fair lassos upon violation.

== Compilation, Runtime, and Core Proof Obligations

- *Compilation vs. Runtime:* Compilation is simply the portion of type narrowing and opportunistic proving performed before time `0`. The compiler tracks dependency edges between expressions (a lattice-narrowing actor/propagator network) so that, at runtime, whenever an action completes, every waiting expression narrows and advances immediately.
- *Core compiler proof obligations:* (1) diamond compatibility for `isa`/`convertsTo`, (2) `Prop` witnesses wherever required, (3) branch agreement for `+` combines, (4) `NewTypeData.Unique` contractibility, (5) semantic compliance when discharging `🕱` evil arrows, and (6) declared TLA+ safety, liveness, and stuttering-refinement obligations.

= Approximate Numbers, Floating Point, Intervals, and Probability

Exact numeric types (`Nat isa Int isa Rational isa Real`) satisfy `CommutativeMonoid` and field axioms, justifying exact associative operators `+`, `×`, `-`, `/`. In particular, `Nat` defines a *partial* subtraction `subNat : Nat * Nat => Nat` that succeeds iff $a >= b$ and fails when $a < b$ (so `3 - 5` fails on `Nat`). Because `Nat isa Int` and `-` combines `Nat`'s partial subtraction with `Int`'s total subtraction (`subInt : Int * Int =>> Int`), the expression `3 - 5` evaluates to `-2 : Int`: it succeeds in an `Int` (or `Rational`/`Real`) context, and fails cleanly in any `Nat` context (such as #raw("`n : Nat = 3 - 5") or passing `3 - 5` to a `Nat` parameter, where a surrounding `~` branch can handle the failure). Approximate and uncertain quantities do *not* satisfy those algebraic laws, so Wombat4 refuses to let them hijack `+` or `×`, separating them into three honest layers:

== Machine Floating Point (`Float64`, `FiniteFloat64`) and Repeating Choice Chains (`+'`/`-'`, `×'`/`/'`)

IEEE-754 floating-point arithmetic violates associativity for both addition (`(1e16 + 1) + 1 ≠ 1e16 + (1 + 1)`) and multiplication (double rounding and overflow/underflow), and `NaN` violates reflexive `Eq%`. Accordingly:

- *Honest lattice placement:* `Float64` separates finite dyadic values from non-finite sentinels (`Float64.posInf`, `Float64.negInf`, `Float64.nan`). Every finite binary float $m dot 2^e$ is an exact dyadic rational, giving the exact pullback:
  `FiniteFloat64 isa Rational` and `FiniteFloat64 isa Float64` (i.e. `Intersection(Float64, Real) = FiniteFloat64`).
  Converting the other way (`Real` -> `Float64`) is always an explicit rounding operation, never a silent `isa`.
- *No fake `Monoid`:* `Float64` does *not* expose `.addMonoid` or `.mulMonoid`; using exact `+` or `×` on `Float64` is a type error.
- *Repeating non-associative choice chains (`+'`/`-'` and `×'`/`/'`):* Just as comparison chains (`a < b <= c`) choose a suboperator in each repeating slot, approximate additive chains `["+'"|"-'" repeating1 prepend]` and multiplicative chains `["×'"|"/'" repeating1 prepend]` pass the entire sequence of chosen operators and operands at once (no associativity axiom):
  - `a +' b -' c +' d` passes `(("+'", "-'", "+'"), (a, b, c, d))` in a single call, allowing an exact-accumulation backend (Shewchuk / Kulisch superaccumulator with exact IEEE-754 sign flips) with a *single* final rounding — dramatically more accurate than naive left-to-right binary rounding.
  - `a ×' b /' c` likewise passes all factors and divisors at once for exact-rational cancellation followed by a *single* final rounding (so `10.0 /' 3.0 ×' 3.0` evaluates to `10.0`).
  - Explicitly nested `(a +' b) -' c` visibly marks an intermediate rounding boundary.

== Validated Enclosures (`Interval`)

An outward-rounded `Interval(lo, hi)` (with `lo <=% hi`) carries a provable soundness guarantee in `Prop`: whenever $x in [l_1, u_1]$ and $y in [l_2, u_2]$, the exact sum $x + y$ is guaranteed to lie inside `I1 +' I2` (computed by rounding exact lower bounds toward $-infinity$ and upper bounds toward $+infinity$ once across an entire `+'`/`-'` or `×'`/`/'` chain). Exact-rational intervals form a genuine `CommutativeMonoid` (Minkowski sum), while float-backed intervals use the repeating `+'`/`-'` and `×'`/`/'` chains. Like all bare set enclosures, independent intervals exhibit the *dependency problem* (`I -' I` widens rather than cancelling to `0`), which leads directly to the probabilistic layer.

== Probability Distributions (`Dist`) and Correlated Random Variables (`RV`)

Proper approximate numbers are probability distributions, yet two marginal distributions `dx : Dist(Real)` and `dy : Dist(Real)` *cannot* be combined naively under `+` because marginals omit their *joint* correlation: independent sums convolve ($P_X * P_Y$, $"Var"(X + Y) = "Var"(X) + "Var"(Y)$), whereas correlated self-subtraction $X - X$ must collapse to the point mass $delta_0$ ($"Var" = 0$).

Following *Markov Categories* (Fritz, Perrone, Patterson — a core pillar of modern categorical probability):
- *Bare `Dist(T)` (marginal distribution):* Does *not* expose `+` or `+'`. It exposes only operations well-defined on marginals: `Dist.dirac`, `Dist.uniform`, `Dist.categorical`, `Dist.expectation`, `Dist.variance`, explicit independent convolution `Dist.convolveAdd`, and `Dist.pushforward`.
- *Correlated uncertain values = Random Variables `RV(Ω, T) = (Ω =>> T)`:* Over a shared probability space `(Ω, μ : Dist(Ω))`, random variables *do* form an honest pointwise `Ring` / `CommutativeMonoid` (`(X + Y)(ω) = X(ω) + Y(ω)`). Correlations cancel automatically (`X - X = 0`), and `Dist.pushforward(μ, rv)` recovers the resulting marginal distribution:

```
# Repeating `+'`/`-'` & `×'`/`/'` choice chains use single final rounding:
`big : Float64 = 10000000000000000.0;
`one : Float64 = 1.0;
`flatSum   = big +' one +' one;      # 10000000000000002.0 (exact single rounding!)
`nestedSum = (big +' one) +' one;    # 10000000000000000.0 (explicit inner rounding)
`cancelSum = big +' one -' big +' one;  # 2.0 (exact Shewchuk sum across +' and -')
`cancelMul = (10.0 : Float64) /' (3.0 : Float64) ×' (3.0 : Float64);  # 10.0

# Correlated RV vs independent Dist convolution:
`coin = Dist.uniform([0, 1]);
`corrZero = Dist.pushforward(coin, { Real`x =>> Real : x - x });  # Dirac(0), Var = 0
`indepSum = Dist.convolveAdd(coin, coin);                         # {0:1/4, 1:1/2, 2:1/4}
```

#pagebreak()
#set heading(numbering: none)
= Appendix A: Multiple Implementations, Rigidity, and Representation Independence

Wombat4 separates a `NewType`'s *specification* (`T.$spec`) from its *implementations* (`T implementedBy ...`). Because pure Wombat code can only observe a `NewType` through its specification properties (and derived properties attached via `isEqual`), a single abstract type may have multiple concrete implementations simultaneously — chosen or switched by pragmas, compiler specialization, or adaptive runtime policies (for example, representing `List(X)` as a linked cons-list, dynamic array, chunked array, or finger tree/rope depending on operation frequencies).

== A.1 Contractible Model Categories (Rigidity)

Every large `Structure` `Spec` determines a *Category of Models* `Mod(Spec)` (objects = models of `Spec`; morphisms = `StructureHom`). A `Spec` is *rigid* when `Mod(Spec)` is *contractible* (equivalent to the terminal category $bold(1)$): between any two models `s1`, `s2`, there is a *unique* structure-preserving isomorphism (`Unique%(StructureIso(s1, s2))`), and every model has only the trivial automorphism (`id`).

Uniqueness — not mere existence — of the isomorphism is essential for multi-implementation execution:
- *Unambiguous transport:* Migrating a value from implementation `M1` to `M2` uses the unique canonical isomorphism `iso(M1, M2) : M1 <<=>> M2`.
- *Automatic diamond commutation:* For any `M1 -> M2 -> M3` vs. `M1 -> M3` or round-trip `M1 -> M2 -> M1`, the compositions are spec-isomorphisms and therefore *necessarily equal* (`iso(M2, M3) ∘ iso(M1, M2) = iso(M1, M3)` and `iso(M2, M1) ∘ iso(M1, M2) = id`).
- *No $O(k^2)$ pairwise compatibility proofs:* Registering $k$ implementations requires only $k$ model proofs.
- *Fast verified converters (`fastConvert`):* Any fast hand-written converter `fast : M1 =>> M2` proved to be a `T.$spec`-homomorphism is *automatically* equal to the canonical isomorphism by uniqueness.

== A.2 Stuff, Structure, and Property: The Vector Space Boundary

Not every categorical specification whose models are mutually isomorphic is rigid. The exact boundary is classified by *Stuff, Structure, and Property* (John Baez, James Dolan, Toby Bartels, and Michael Shulman) via the fibers of a forgetful functor $U : cal(E) -> cal(B)$:

- *Forgets nothing (Equivalence):* $U$ is full, faithful, and essentially surjective; fibers are *contractible*. Rigid `NewType` models (`Nat`, `List(X)`) sit here.
- *Forgets at most Property:* $U$ is full and faithful; fibers are *propositions* (`Prop`). Examples: finite-dimensionality, commutativity.
- *Forgets at most Structure:* $U$ is faithful (not full); fibers are *sets*. Examples: equipping a set with a group operation, or *choosing an ordered basis* for a vector space.
- *Forgets Stuff:* $U$ is not faithful; fibers are *groupoids* with non-trivial automorphisms or extra objects.

Finite-dimensional vector spaces provide the canonical warning example:
- Every $n$-dimensional vector space $V$ over a field $k$ is isomorphic to $k^n$ (`FinVect_k` $tilde.equiv$ `Mat_k`).
- However, the isomorphism $V tilde.equiv k^n$ is *not unique*: the space of isomorphisms is a torsor for $G L_n (k)$. Picking an isomorphism is literally *choosing a basis* (extra *structure*).
- Consequently, an *unbased* `Vect(k, n)` fails `NewTypeData.Unique`: migrating `Impl1 -> Impl2 -> Impl1` could silently apply an arbitrary invertible matrix.

Similarly, an unlabelled 2-element set has swap symmetry $ZZ slash 2 ZZ$ (broken by naming `true` and `false` in `Bool`), $RR[x] slash (x^2+1)$ without named `i` has complex conjugation (broken by naming `i : Complex`), and an unlabelled $n$-element set has symmetry $S_n$ (broken by `Fin(n)`).

== A.3 Classification of Pure Specifications in Wombat4

1. *Rigid specifications (contractible `Mod(Spec)`) — valid `NewType`s with freely swappable implementations:*
   - *Small `Structure`s:* Every small `Structure` (e.g. #raw("Complex = < : `re : Real; `im : Real; >")) is a finite limit in the topos and is *automatically rigid*.
   - *Universal-property `NewType`s:* `Empty`, `Unit`, `Bool`, `Char`, `Nat` (Dedekind/Lawvere NNO), `List(X)` (free monoid — cons-list, dynamic array, rope, finger tree), `String`, `Vector(n, X)`, `MultiSet(X)` (free commutative monoid), `Set(X)` (free join-semilattice — hash set, balanced tree, bitset, provided no order-leaking op is exposed without `TotalOrder(X)`), `Map(K, V)`, `Int`, `Rational`, `Real`, `Complex` (with distinguished `i`), `CoordVect(k, n)` (with distinguished basis — dense array, sparse CSR, SIMD, GPU buffer), and coinductive `Stream(X)` under bisimulation.
2. *Connected non-contractible specs (isomorphic, not uniquely):* Unbased `Vect(k, n)`, unlabelled $n$-sets, unrooted affine spaces. Either *rigidify* (add a basis, `i`, or origin) or keep as an abstract large `Structure` (enforcing coordinate-freedom by parametricity; switching representations of a concrete instance requires carrying a single fixed change-of-basis isomorphism coherently).
3. *Non-categorical specs (non-isomorphic models):* `Magma`, `Monoid`, `Group`, `Ring`, `Field`, `Vect(k)`, `Category`. These are large `Structure`s (theories), never `NewType`s.

== A.4 Representation Independence, Fast Overrides, and Practical Boundaries

1. *Abstract reflection:* Pure non-evil code observes a `NewType` only through `T.$spec` and `isEqual` extensions. `$TypeOf(x)` MUST return the abstract `NewType` (`List(Nat)`), never the hidden implementation (`RopeList(Nat)`).
2. *Fast overrides via `🕱` (`fastOverride`):* Implementations supply asymptotic fast paths (e.g. $O(1)$ `ArrayList.index`, $O(log n)$ `RopeList.append`) using evil arrows (`🕱=>>`) and discharge evilness by proving extensional agreement with the spec's derived definitions.
3. *Partial / bounded models are subset types:* `Int64` and `Nat64` are subset types (`Nat // { : $ <% 2^64 }`), lowered to unboxed machine words whenever type narrowing proves range containment. IEEE-754 `Float64` is a distinct approximate type, whereas exact computable `Real` representations convert via lazy streaming transducers.
4. *Time, `Assignable`, and I/O:* Pure functions run inside the timeless topos and cannot observe wall-clock speed or memory layout. Only `Action`s observe time or cross FFI/I/O boundaries (which explicitly pin a representation). Inside an `Assignable(T)` cell, cell identity is preserved while the pure value stored in it may still migrate freely between implementations of a rigid `T`.

#pagebreak()
= Appendix B: Types, Classes, and Hidden `mugen` Size Stratification

Wombat4 presents category-theoretic *size* in the natural mathematical vocabulary of Kelly, Lawvere, and Mac Lane — *Types*, *Propositions*, *Classes*, and *Structures* — while backing `Class` with an open-ended `mugen` displacement algebra (Favonia, Angiuli, and Mullanix, POPL 2023; Algebraic Set Theory of Joyal & Moerdijk; Shulman's *Set Theory for Category Theory*) completely hidden from ordinary programmers.

== B.1 The Three-Tier Mathematical Picture

1. *Small Topos $cal(E)$ (`Type` and `Prop` = $Omega$) — all ordinary programmers ever see:*
   - Ground types (`Empty`, `Unit`, `Bool`, `Nat`, `Int`, `Rational`, `Real`, `String`, `TimeOrder`), small `Structure`s (`Complex`, `UnNormRat`), rigid `NewType`s (`List(X)`, `Set(X)`), subsets `T // P`, quotients `QuotientType`, and arrows `X =>> Y` all live in `Type` (size `0`).
   - `Prop` ($Omega$) lives *inside* `Type` (size `0`), with `⊤`, `⊥`, `Bool isa Prop`, propositional extensionality, and impredicative small quantification (`∀%`, `∃%` over any `X : Type` stay in `Prop`).
2. *Large Collections (`Class`, size `1`) — where `Type`, `Any`, and algebraic `Structure`s live:*
   - `Type : Class` (never `Type : Type` — blocking Russell's paradox immediately!).
   - Every small `Type` embeds into `Class` (`Type` is a small `Class`).
   - `Any : Class` (the class of all values of all `Type`s).
   - Large `Structure`s with fields of type `Type` (`Magma`, `Monoid`, `Vect(F)`, `SmallCategory`, `NatSpec`, `ListSpec(X)`) live in `Class`.
3. *Floating Conglomerates (`Class↑+1`, size `2+`) — solving the NBG 2-level wall silently:*
   - In strict 2-level set/class theory (NBG), one cannot form `CAT` (the 2-category of locally small categories like `TypeCat`, `Mon`, `Vect`) or functor categories `[C^op, Type]` for large `C`.
   - In Wombat4, `Class` is *floating / shift-polymorphic* under `mugen`: `Category` (`Ob : Class`, `Hom : Ob * Ob =>> Type`) sits naturally at `Class↑+1` (a conglomerate), and `CAT` floats automatically to `Class↑+2` — with *zero* annotations required!

== B.2 Size Stratification Rules

#table(
  columns: (auto, auto),
  inset: 6pt,
  align: left,
  [*Construct*], [*Size / Home*],
  [Ground types, `Empty`, `Prop` ($Omega$), `⊤`, `⊥`, small `Structure`s (`Complex`), rigid `NewType`s], [`Type` (size `0`)],
  [`∀%`, `∃%`, `∃!%` over small `X : Type` into `Prop`; `And%`, `Or%`, `Implies%`, `Eq%(T)`], [`Prop : Type` (size `0`)],
  [`List(X)`, `Set(X)`, `MultiSet(X)`, `Assignable(X)`, `X // P`, `QuotientType(X, E)` for `X : Type`], [`Type` (size `0`)],
  [`A ∪ B`, `A ∩ B`, `A * B`, `A =>> B` for `A, B : Type`], [`Type` (size `0`)],
  [`Type`, `Any`, large `Structure`s mentioning `Type` (`Magma`, `Monoid`, `SmallCategory`, `NatSpec`)], [`Class` (size `1`)],
  [`Class`, locally small `Category` (`Ob : Class`, `Hom : Type`)], [`Class↑+1` (size `2`)],
  [General `< : f₁:F₁; ...; fₙ:Fₙ; >` with field types at sizes $s_1, ..., s_n$], [size $max(s_1, ..., s_n)$],
  [General `Class↑k`], [`Class↑(k+1)` (strictly stratified; `Class↑k isa Class↑(k+1)`)],
)

== B.3 Automatic Defaulting & Rare Explicit Suffixes

- *Sensible defaulting:* Unannotated `Class` and polymorphic structures/definitions receive fresh `mugen` displacement metavariables, checked via weighted difference/join constraints (`src/wuniverse.py`). Any strictly positive cycle (`Type : Type`, `Class : Class`, Russell's `T :% T`) raises `UniverseCycleError` with a full trace. Inside polymorphic definitions, free shifts are automatically generalised; at ground top level, unconstrained sizes default to their minimal valid level (`Type` = `0`, `Class` = `1`).
- *Uniform explicit suffix (for higher category theory only):* When a mathematician explicitly distinguishes conglomerates or locally small categories, a tight suffix after `%`/`?` and `'` attaches to *any* identifier or operator:
  - Unicode primary `↑<spec>` (`Class↑+1`, `Category↑(1, 0)`, `=>>↑1`, `<↑1 : ... >`),
  - ASCII fallback `^^<spec>` (`Class^^+1`, `=>>^^1`),
  - Superscript digits `⁰¹²` (`Class¹`, `Class²`).
  The lexer (`src/lexer.py`) stores the parsed `LevelExpr` in `Token.level_annot` while leaving `TokTT.text` bare, so `woperator.py` requires zero duplicate operator entries.

#pagebreak()
= Appendix C: Separate Compilation, Compiler, and Runtime Implications

== C.1 Separate Compilation Scheme (`%^package`, `%^import`, `%^export`)

Compilation units split into *specification interfaces* (`.wh` -> `.wi`) and *implementation/program units* (`.w` -> `.wo`):
- *Interface units (`.wh` -> `.wi`):* Declare `%^package`, `%^import`, `%^export`, lexical/operator grammar, `Structure` interfaces, rigid `NewType` specs (`$spec` + `Unique`), derived properties (`isEqual`), `isa`/`convertsTo` rules, and exported `Prop` & `mugen` size signatures. They commit to *no* concrete representation.
- *Implementation units (`.w` -> `.wo`):* Import spec interfaces and provide `implementedBy` models, `🕱`-discharged `fastOverride` kernels, verified `fastConvert` homomorphisms, pragmas, and executable code — compiled independently without seeing other implementations of the same `NewType`.
- *Link & Coherence Phase:* Merges `.wi` and `.wo` units. Crucially, `implementedBy` on a rigid `NewType` has *no orphan problem*: independently compiled implementations (`ConsList`, `ArrayList`, `RopeList`) compose at link time with zero conflict because contractibility (`Unique`) guarantees every conversion diamond commutes automatically. Cross-unit `isa`, `convertsTo`, `isEqual`, and `+` diamonds are verified by the linker's proof checker.

== C.2 Compiler Pipeline (Two-Level IR and Representation Selection)

1. *Semantic IR (SIR):* Operates purely on abstract `Type`s, `NewType`s, subset refinements, and topos laws (`Prop` witnesses are erased to 0 bits after verification). Algebraic optimizations (fusion, constant folding, lattice narrowing) run safely here.
2. *Representation-Assigned IR (RIR):* Assigns every `NewType` SSA value one of:
   - `Static(Impl_k)` — zero-overhead pinned representation with direct calls to `Impl_k`'s verified `fastOverride` kernels (guided by pragmas such as `{% useImpl List.ArrayList %}` or flow-sensitive cost-model analysis),
   - `Unboxed(MachineRep)` — bounded subset lowering (e.g. `Nat64` -> unboxed 64-bit register),
   - `Dynamic(T)` — boxed representation capable of holding any registered implementation of `T` and migrating at runtime (`{% implPolicy adaptive %}`).
3. *Verified converters & fusion:* Any `fastConvert` proved to be a `T.$spec`-homomorphism is promoted as the computational realization of the unique isomorphism, and adjacent producer-converter-fold chains may be deforested.

== C.3 Runtime Environment and Adaptive Migration

Dynamic values of a rigid `NewType` `T` use a lightweight tagged header `(AbstractTypeId(T), RepId, Stats)` plus payload (with inline small-value optimization for small integers or short sequences):
- *Abstract reflection:* `$TypeOf` inspects only `AbstractTypeId(T)`, never `RepId`.
- *Dispatch:* Unary operations use per-type dispatch tables accelerated by inline caches. Binary operations (`append`, `eq`) take a fast same-`RepId` path, check for specialized cross-rep kernels (e.g. wrapping an `ArrayList` as a leaf chunk inside a `RopeList` in $O(log n)$), or convert the smaller operand via the link-time `ConverterTable`.
- *Amortized adaptive migration:* To prevent thrashing on $O(n)$ conversions, runtime migration uses a competitive ski-rental / hysteresis bound: migrate an object (or patch its allocation site) only once cumulative excess slow-path work exceeds a small constant multiple of conversion cost. Because pure Wombat values are immutable, in-place migration is a safe benign race; inside `Assignable(T)` cells, migration updates the stored payload/tag while preserving cell identity and `TimeOrder`.
- *Lazy coinductive conversion & FFI pinning:* Infinite types (`Stream(X)`, computable `Real`) convert via lazy streaming transducers. External `Action`s (I/O, GPU DMA, C FFI) pin an explicit ABI layout (`{% pinRep ... %}`) at the boundary.

#pagebreak()
= Appendix D: How to Create Your Own Environment

Because nearly all syntax in Wombat4 is user-definable via mixfix and repeating operators, domain communities do not need to compromise the strict mathematical core (`wlib/wombat.wh`) to enjoy natural, idiomatic notation. Instead, a domain environment is simply a reusable `.wh` header (modeled on `wlib/sciw.wh`, documented in `docs/sciw.typ`) that layers custom operators, numeric policies, and domain types cleanly on top of `wombat.wh`.

== D.1 Anatomy of a Domain Environment Header (`myenv.wh`)

A typical environment header follows five steps:

1. *Include the core language:* Start with `%/include wombat.wh` and declare `%^package my.domain`. All core topos types, closures, `Structure`s, `Action`s, and TLA+ rules are already parsed and bound before your overrides take effect.
2. *Rebind operators safely (`%^overrideOperator`):* To change the meaning or arity of an existing infix operator (for example, turning binary `+`/`-` into a single-rounding repeating choice chain, or giving `*` domain-specific multiplication), clear its prior registration first with `%^overrideOperator "+" "-" "*" "/"`, then immediately declare your replacement operator using standard Wombat syntax. Already-parsed core definitions in `builtin.wh` keep their original bindings untouched (isolated via fresh internal override IDs), and `wlib/wombat.wh` stays 100% strict for files that do not include your header.
3. *Preserve core type syntax where shared:* If your environment overrides `*`, dispatch `Type * Type` to tuple-type construction (`TupleType`) and value operands to your domain product — that way standard Wombat closure signatures (#raw("{ Float64`x * Float64`y =>> Float64 : ... }")) continue to work verbatim without special-case syntax.
4. *Add domain operators and choice chains:* Use Wombat's repeating choice slots (`["op1"|"op2" repeating1 prepend]`) whenever non-associative or multi-operand operations benefit from seeing the whole expression at once (e.g. Shewchuk exact summation, comparison chains, or Geometric Algebra wedge `∧` / tensor outer product `⊗`), and reserve single-letter capital identifiers (such as `A`, `N`, `V`) for user variables by grouping short constants inside a namespace structure (as `sciw.wh` does with `SI.N`, `SI.J`, `SI.K`).
5. *Export and test:* Finish with `%^export all` (or an explicit export list), check the header with `wombat.py --lint --check-sizes`, and verify that core `wombat.wh` programs remain unaffected.

== D.2 Minimal Worked Example (Custom Operator & Domain Helper)

The snippet below illustrates defining a custom repeating operator (`⊕`) and a prefix convenience operator inside a domain environment (see `wlib/sciw.wh` and `examples/sciw_ga_tensor_units.w` for a full-scale scientific environment with matrices, tensors, Geometric Algebra, torsors, and SI units):

```
# Custom domain environment snippet layered directly on wombat.wh:
`{(75)["⊕"](75)} = { Nat`a * Nat`b =>> Nat : (a + b) × 2 };
`{["twice"](95)} = { Nat`x =>> Nat : x + x };
`demoEnv = twice (3 ⊕ 4);   # twice ((3 + 4) × 2) = 28
```
