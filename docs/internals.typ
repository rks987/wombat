#set document(title: "Wombat4 Internals")
#set page(margin: (x: 2.2cm, y: 2.2cm), numbering: "1")
#set text(
  font: ("Libertinus Serif", "STIX Two Text", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
  size: 10.5pt,
)
#show raw: set text(
  font: ("DejaVu Sans Mono", "Noto Sans Mono", "Symbola", "Noto Sans Symbols 2", "Noto Sans Math"),
)
#show raw.where(block: true): it => block(
  fill: luma(246),
  stroke: 0.5pt + luma(215),
  inset: 8pt,
  radius: 4pt,
  width: 100%,
  text(size: 8.8pt, it),
)
#set heading(numbering: "1.1")

#let type_entry(name, tag: none, a: [], b: [], c: [], d: [], e: [], f: []) = {
  block(
    above: 1.0em,
    below: 0.9em,
    stroke: (left: 2pt + luma(175)),
    inset: (left: 9pt, top: 2pt, bottom: 2pt),
  )[
    #block(sticky: true, below: 0.35em)[
      #text(size: 11.2pt, weight: "bold")[#name]
      #if tag != none [
        #h(0.5em)
        #text(size: 9pt, fill: luma(90))[— #tag]
      ]
    ]
    #set par(leading: 0.58em)
    #list(
      marker: none,
      indent: 0pt,
      body-indent: 0pt,
      spacing: 0.35em,
      [*(a) Defining properties:* #a],
      [*(b) Additional properties:* #b],
      [*(c) `isa` / `convertsTo` relationships:* #c],
      [*(d) Implementation(s):* #d],
      [*(e) Important values:* #e],
      [*(f) Other important details:* #f],
    )
  ]
}

#align(center)[
  #text(size: 18pt, weight: "bold")[Wombat4 Internals]
  #v(0.3em)
  #text(size: 10.5pt, style: "italic", fill: luma(80))[
    Builtin & Internal Types, Runtime Representations, and Compiler Architecture
  ]
]
#v(0.6em)

This document catalogs the internal architecture of Wombat4 — bridging the mathematical specification (`wlib/builtin.wh`, `wlib/spec/*.wh`, `docs/techSpec.typ`), the self-hosted compiler (`compiler_w/`), and the zero-UB C99 runtime (`runtime/wombat_rt.{h,c}`).

= Builtin and Internal Types

Wombat4's type universe is organized into a small Elementary Topos $cal(E)$ (`Type`, size `0`, containing the subobject classifier `Prop` = $Omega$), a large world of `Class`es (size `1`, containing `Type`, `Any`, and algebraic `Structure`s), and floating higher conglomerates (`Class↑+1`, size `2+`) managed silently by the `mugen` difference-constraint solver (`compiler_w/typecheck.wh`). At runtime, compiled Wombat4 values are carried by the tagged union `WVal` (18 `WTag` variants) with 64-bit `WObjHdr` reference-counted slab headers (`runtime/wombat_rt.h`).

For every builtin and internal type below, we record:
*(a)* defining properties (the specification or axiomatic core),
*(b)* additional properties (derived operations, algebraic interfaces, and runtime fields/methods),
*(c)* `isa` and `convertsTo` relationships in the adhesive type lattice,
*(d)* concrete implementation(s) (both spec/library models and current C99 runtime lowering),
*(e)* important distinguished values of the type, and
*(f)* other important semantic, verification, or implementation details.

== Summary Map of Builtin and Internal Types

#text(size: 8.8pt)[
#table(
  columns: (1.6fr, 0.75fr, 1.15fr, 1.25fr),
  inset: 4pt,
  align: left,
  table.header(
    [*Type / Family*], [*Size / Home*], [*Runtime `WTag`*], [*Primary Definition*],
  ),
  [`Class` (`Class↑k`)], [`Class↑(k+1)`], [`W_TYPE` (erased)], [`wlib/builtin.wh`, `compiler_w/typecheck.wh`],
  [`Type`, `Any`], [`Class`], [`W_TYPE` (erased)], [`wlib/builtin.wh`],
  [`Empty`, `Unit`, `Prop`], [`Type`], [`W_UNIT` / erased], [`wlib/builtin.wh`, `compiler_w/proof_core.wh`],
  [`StructureType`, `QuotientType`], [`Class`], [`W_STRUCT` / `W_TYPE`], [`wlib/builtin.wh`],
  [`UnionType`, `IntersectionType`], [`Class`], [`W_TYPE` (erased)], [`wlib/builtin.wh`],
  [`SubsetType` (`//`), `DisjointUnion`, `NewTypeData`], [`Type` / `Class`], [Base / `W_VARIANT`], [`wlib/builtin.wh`],
  [`Atom`, `Bool`, `String`], [`Type`], [`W_ATOM`, `W_BOOL`, `W_STR`], [`wlib/builtin.wh`, `wlib/std/string.wh`],
  [`Nat`, `Int`, `Rational`, `Real`], [`Type`], [`W_INT` (exact `Nat`/`Int`)], [`wlib/builtin.wh`, `wlib/spec/nat.wh`],
  [`FiniteFloat64`, `Float64`, `Interval`, `Dist`], [`Type`], [`W_FLOAT` (`Float64`)], [`wlib/builtin.wh`, `wlib/spec/approx.wh`],
  [Arrows (`=>`, `=>>`, `<=>>`, `<<=>>`, `~>`, `~>>`, `🕱...`)], [`Type` / `Class`], [`W_CLOSURE`], [`wlib/builtin.wh`, `wlib/wombat.wh`],
  [`Tuple`, `List`, `Vector`, `MultiSet`, `Set`], [`Type`], [`W_TUPLE`, `W_LIST`], [`wlib/builtin.wh`, `wlib/spec/list.wh`],
  [`Map`, `FinSet`, `Float64Array`], [`Type`], [`W_MAP`, `W_FINSET`, `W_F64ARR`], [`wlib/std/map.wh`, `wlib/std/math.wh`],
  [`TimeOrder`, `Assignable`, `Pointer`, `Region`], [`Type`], [`W_REF`, `W_REGION`], [`wlib/builtin.wh`, `wlib/spec/temporal.wh`],
  [`Stream`, `ActionStream`], [`Type`], [`W_STREAM`], [`wlib/builtin.wh`, `wlib/wombat.wh`],
  [Runtime & Compiler Internals (`WVal`, `WRes`, `WObjHdr`, `AstNode`, `PTerm`, `PFormula`, `TypeSig`)], [Internal], [C99 / Self-hosted Wombat], [`runtime/wombat_rt.h`, `compiler_w/*.wh`],
)
]

// =========================================================================
== Universe Classifiers, Topos Extremes, and Type Constructors
// =========================================================================

#type_entry(
  [`Class` (floating `Class↑k`)],
  tag: [`$builtin.Class : Class↑+1`],
  a: [Open-ended stratified universe of large collections (objects at size `1`, with floating conglomerates `Class↑+1`, `Class↑+2`, ... at sizes `2+`). Stratified strictly: `Class↑k : Class↑(k+1)` — never `Class : Class`.],
  b: [Type-application semantics shared with `Type` (`C.prop` accesses a property; `C x` constrains `x : C`). Accepts explicit `mugen` displacement suffixes (`Class↑+1`, `Class^^+1`, `Class²`) for higher category theory (`Category`, `CAT`).],
  c: [`Type isa Class` (every small `Type` is a small `Class`); `Class↑k isa Class↑(k+1)` cumulatively across all finite shifts $k >= 0$. No `convertsTo` down to `Type` unless witnessed by a rigid `NewType` specification.],
  d: [Statically checked by the `mugen` Bellman–Ford difference-constraint solver (`u + k <= v`) in `compiler_w/typecheck.wh` (`checkUniverses`, `LARGE_CLASSIFIERS`). Erased at runtime except when passed as a reflective type token (`W_TYPE`, `w_type("Class")`).],
  e: [`Type`, `Any`, `StructureType`, `QuotientType`, `UnionType`, `IntersectionType`, `NewTypeData`, algebraic theories (`Magma`, `Monoid`, `Group`, `TotalOrder`, `Combinable`), `SmallCategory`, and (at `Class↑+1`) `Class` and locally small `Category`.],
  f: [Prevents Russell's paradox (`T :% T`, `Type : Type`, `Class : Class`) while avoiding the rigid 2-level NBG wall. Unannotated `Class` receives a fresh `mugen` metavariable that generalizes inside polymorphic definitions and defaults to size `1` at ground top level.],
)

#type_entry(
  [`Type`],
  tag: [`$builtin.Type : Class`],
  a: [The `Class` of small sets/objects of Wombat4's Elementary Topos $cal(E)$ (size `0`). Every `T : Type` carries reflexive/symmetric/transitive equality `Equality(T) : Equivalence(T)` (yielding `Eq%(T) : T * T =>> Prop`), and acts as a procedure: `T.prop` looks up property `.prop` on `T`, while `T(x)` constrains `x : T`.],
  b: [Standard type-level properties where defined: `.fromConstant` (for literal-supporting types), `.$spec` (for rigid `NewType`s), `.combinable : Combinable` (for `Combinable` types; `Type` itself combines by `Union`), `.ids` and `.$restriction` (for `StructureType`s). Global reflection `$TypeOf(x)` returns the minimal canonical `Type` of any value `x`.],
  c: [`Type : Class` and `Type isa Class`. Closed under finite limits (`Unit`, `Tuple`, small `Structure`s), finite colimits (`Empty`, `DisjointUnion`, `Union`), power objects (`Set`), exponentials (`=>>`), subobjects (`//`), and effective quotients (`QuotientType`).],
  d: [Represented statically across `compiler_w/typecheck.wh`, `proof_core.wh`, and `codegen_c.wh`; represented at runtime when reified (e.g. as an argument to `new`, `local`, `static`, `r.new`) by `WVal` with `tag = W_TYPE` and `as.type_name` (`const char *`).],
  e: [`Empty`, `Unit`, `Prop`, `Atom`, `Bool`, `String`, `Nat`, `Int`, `Rational`, `Real`, `FiniteFloat64`, `Float64`, `Interval`, `TimeOrder`, `Region`, all small `Structure`s, all rigid `NewType`s, and all instantiated type constructors (`List(T)`, `Map(K, V)`, `X =>> Y`, etc.).],
  f: [Reflective: every runtime value knows its canonical abstract `Type`, and type constructors (`List`, `Tuple`, `Set`, `Assignable`, `Pointer`, `Stream`, `DisjointUnion`) have arrow `<=>> Type` so indexed types know their indices. Pure code observing a rigid `NewType` via `$TypeOf` always sees the abstract `Type`, never a hidden concrete representation.],
)

#type_entry(
  [`Any`],
  tag: [`$builtin.Any : Class`],
  a: [Top of the adhesive type lattice: defined as the empty intersection `Intersection(∅)`. Contains every typed value from every `T : Type`.],
  b: [Exposes *no* domain properties other than attempted downcast (`x : T`) and universal value reflection (`$TypeOf(x)`).],
  c: [For every `T : Type`, `T isa Any` (and therefore `T convertsTo Any`). Downcasting `Any` to `T` is fallible (`=> T`).],
  d: [Lives in `CLASS_LEVEL_BUILTINS` (size `1`) in `compiler_w/typecheck.wh`. At runtime in C99, every `WVal` is already uniformly self-tagged (`WTag`), so `Any`-typed parameters and fields pass `WVal` directly with zero extra boxing.],
  e: [Every value of every small `Type` (e.g., `unit`, `Bool.true`, `0`, `"hi"`, `[1, 2]`, closures, structs, variants).],
  f: [Must live in `Class` (not `Type`) because an Elementary Topos has no small universal set. Heavily used inside the self-hosted compiler (`compiler_w/ast.wh`, `proof_core.wh`) for heterogeneous AST/proof fields before narrowing via pattern matching.],
)

#type_entry(
  [`Empty`],
  tag: [`$builtin.Empty : Type`],
  a: [Initial object `0` of the Elementary Topos and bottom of the type lattice: defined as the empty union `Union(∅)`. Has *zero* values and admits a unique total morphism `Empty =>> T` into every `T : Type`.],
  b: [Conceptually inherits *all* compatible properties across the lattice via `.combinable` (`Empty.<prop>` combines matching properties from every type exposing `.prop`). Provides the monoid identity `@(Empty =>> Empty)` for both `+` and `~`.],
  c: [For every `T : Type`, `Empty isa T` (via the unique empty embedding `Empty <=>> T`). Covariant constructors lift this automatically (e.g. `List(Empty) isa List(T)`, allowing `[] : List(Empty)` to upcast to any `List(T)`).],
  d: [At compile time and runtime, narrowing an expression's type to `Empty` represents deterministic *failure* ("look elsewhere"). In C99 (`runtime/wombat_rt.h`), failure is carried by `WRes { ok = false, err = "..." }` rather than instantiating a `WVal`.],
  e: [None (uninhabited). Closely associated sentinel values are `@(Empty =>> Empty)` (the always-failing procedure) and `[] : List(Empty)`.],
  f: [Crucial for both control flow (failure-driven branching with `+` and `~`) and proof theory (`contradict : (P * Not% P) =>> Empty` upcasts cleanly to prove any target proposition or satisfy any unreachable branch).],
)

#type_entry(
  [`Unit`],
  tag: [`Tuple[] : Type`],
  a: [Terminal object `1` of the Elementary Topos: the 0-ary tuple type `Tuple[]`. Has exactly one value, so every `T : Type` admits a unique total morphism `T =>> Unit`.],
  b: [`Distinguishable(Unit)` and `Combinable` (combining `unit` with `unit` yields `unit`). Used as the domain of thunks (`Unit => T`, `Unit ~>> T`) and lazy streams (`Unit => X * Stream(X)`), and as the failure payload of `Total(Y)`.],
  c: [`Unit isa Any`. Every singleton subset type `T // [v]` is canonically isomorphic to `Unit` (`<<=>> Unit`).],
  d: [Declared in `wlib/builtin.wh` as #raw("``{[\"(\"] [\")\"]} = $builtin.zeroTuple = `unit : (Tuple[] = `Unit)"). Represented in C99 by `WVal` with `tag = W_UNIT` (`w_unit()`, zero heap allocation).],
  e: [`unit` (equivalently `()`), the unique value of `Unit`.],
  f: [Calling `w_tuple_new(0, ...)` canonicalizes directly to `w_unit()`. Printed as `()` by `w_fprint_val`.],
)

#type_entry(
  [`Prop` ($Omega$)],
  tag: [`$builtin.Prop : Type`],
  a: [Subobject classifier $Omega$ of the small Elementary Topos $cal(E)$ (size `0`). Governs Mitchell–Bénabou internal logic with: (1) *proof irrelevance* (#raw("∀%{ P`p * P`q =>> Prop : p =% q }")), (2) *propositional extensionality* (`(P Iff% Q) Iff% (P =% Q)`), and (3) impredicative small quantification (`∀%`, `∃%`, `∃!%` over any small `X : Type` stay in `Prop`).],
  b: [Connectives (`=>> Prop`): `And%`, `Or%`, `Not%` (`P Implies% ⊥`), `Implies%`, `Iff%`, `∀%`, `∃%`, `∃!%`, `Unique%`, `Eq%`, `Neq%`, `Isa%`, `ConvertsTo%`, plus TLA+ temporal operators (`□%`, `◇%`, `◇□%`, `□◇%`, `↝%`, `Until%`, `WeakUntil%`, `[A]_v`, `⟨A⟩_v`, `Enabled%`, `WF%`, `SF%`). Proof combinators: `@P`, `and%`/`.left`/`.right`, `toOr`/`.elim`, `contradict`, `toImplies%`/`.given`, `toForAll%`/`.at`, `toExists%`/`.pickOne`, `.pickIt`. `Prop.combinable` combines by `And%`.],
  c: [`Bool isa Prop` (embedding `2 ↣ Ω` sending `Bool.true ↦ ⊤`, `Bool.false ↦ ⊥`). `Prop : Type` (size `0`, not `Class`), and every all-`Prop` `Structure` is a `Prop`.],
  d: [Verified statically by the Mitchell–Bénabou proof checker (`compiler_w/proof_core.wh`, `compiler_w/proof.wh`, using symbolic `PFormula` / `PTerm`) and `LAWS.wh` contract gate (`compiler_w/laws.wh`). Proof witnesses are erased to 0 bits at runtime (no runtime representation needed after verification).],
  e: [`⊤` (`$Top`, canonical true proposition; `@⊤` succeeds), `⊥` (`$Bottom`, canonical false proposition; `@⊥` fails), and `$TBS` (explicit unproved hole tracked by `--strict-proofs` and blocked by `verify-laws`).],
  f: [Because `Prop` is extensional (`=>> Prop`, not `<=>> Prop`), `Isa%`, `ConvertsTo%`, and `And%` do *not* claim injectivity into `Prop`, avoiding Cantor's paradox. `.pickOne` narrows to `X // P` without assuming Axiom of Choice, while `.pickIt` on `∃!%` is constructively valid in every Elementary Topos.],
)

#type_entry(
  [`StructureType`],
  tag: [`$builtin.StructureType : Class`],
  a: [Classifier of dependent record types written `< : body >` or `< Parent : body >` (colon `:` always mandatory; `Parent` must itself be a `StructureType`). Non-free identifiers introduced in `body` become externally accessible fields via dot notation (`s.field`).],
  b: [Every structure exposes `.ids` (its field name–type pairs) and `.$restriction` (additional equational/`Prop` constraints). Large structures (having at least one `Type`/`Class` field) automatically induce a category of models `Mod(S)` with morphisms `StructureHom(s1, s2)` and isomorphisms `StructureIso(s1, s2)`. Compound structures derive `.combinable` field-by-field.],
  c: [Size is computed automatically as $max_i "size"(F_i)$: a *small* structure (all fields in `Type`) lives in `Type` (and is automatically rigid as a finite limit in $cal(E)$); a *large* structure lives in `Class` (or `Class↑k`); an all-`Prop` structure lives in `Prop`. A child `< Parent : ... >` satisfies `Child isa Parent` iff it adds only `Prop` constraints or uniquely determined derived fields (adding unconstrained multi-valued data fields yields an incomparable type).],
  d: [Parsed as `AstNode.structType` (`AstStructData`), tracked by `StructSchema` in `compiler_w/proof_core.wh`. Instantiated at runtime via `@< S : f1 = v1; ... >` as `WVal` with `tag = W_STRUCT` (`WStruct { type_name, len, fields[], has_ref }`), allocated on the thread-local slab (`W_OBJ_STRUCT`). Field lookup (`w_field_get`) scans `fields[]` by name.],
  e: [Small records (`Complex`, `AstSpanData`, `CheckReport`), algebraic theories (`Magma`, `Semigroup`, `Monoid`, `MonoidWithInv`, `CommutativeMonoid`, `Group`, `AbelianGroup`, `TotalOrder`, `Combinable`), specifications (`NatSpec`, `ListSpec(X)`, `TlaSpec(S, V)`), and categorical structures (`SmallCategory`, `Category`, `NewTypeData`).],
  f: [Unifies records, dependent pairs, typeclasses/interfaces, algebraic theories, and categorical sketches in one construct. Constraining all fields of a structure still yields a singleton type; `@` extracts its unique instance.],
)

#type_entry(
  [`QuotientType`],
  tag: [#raw("$builtin.QuotientType : (Type`T * Equivalence(T)) <=>> Type")],
  a: [Constructs the effective quotient `QuotientType(T, E)` of a carrier `T : Type` by an `Equivalence(T)` relation `E` (`refl%`, `sym%`, `trans%`). In an Elementary Topos every equivalence relation is effective: `QuotientType(T, E)` is the coequalizer of `E ⇉ T`, whose values are equivalence classes in `Set(T)`.],
  b: [Canonical projection `T =>> QuotientType(T, E)` and universal elimination principle: any `f : T =>> Y` proved to respect `E` (`E.Rel%(x, y) Implies% (f x =% f y)`) descends uniquely to `QuotientType(T, E) =>> Y`.],
  c: [`QuotientType` itself lives in `Class` (`CLASS_LEVEL_BUILTINS`), while each applied `QuotientType(T, E)` lives in `Type` (size `0`). Does *not* automatically inherit arbitrary operations from `T` unless proven `E`-invariant.],
  d: [Declared in `wlib/builtin.wh`; used in `NewType` implementations of the form `T implementedBy (Rep, Equiv, proj)` (such as `Rational` from unnormalized integer pairs). Currently spec- and proof-level; runtime values are realized via the chosen concrete representative or normalized canonical form.],
  e: [Canonical mathematical examples: `Rational` as `(Int * PosNat) / crossEq`, modular arithmetic `Z / nZ`, and `Real` as Cauchy sequences modulo zero-limit equivalence.],
  f: [Because `QuotientType` has constructor arrow `<=>> Type`, a quotient type reflectively knows its underlying carrier `T` and equivalence relation `E`.],
)

#type_entry(
  [`UnionType` and `IntersectionType`],
  tag: [`$builtin.UnionType`, `$builtin.IntersectionType : Class`],
  a: [Adhesive lattice join (`Union : Set(Type) =>> Type`, infix `∪`, prefix `⋃`) and meet (`Intersection : Set(Type) =>> Type`, infix `∩`, prefix `⋂`). In an adhesive topos, `Y ∪ Z` is the *pushout* of `Y ← (Y ∩ Z) → Z` along `isa` monomorphisms, and `Y ∩ Z` is the *pullback* of `Y → (Y ∪ Z) ← Z`.],
  b: [Lattice reduction laws: `X isa Y` implies `X ∪ Y = Y` and `X ∩ Y = X`; nested unions/intersections flatten; `∩` distributes over `∪`. `Union(A, B).<prop>` combines matching properties from `A` and `B` via `.combinable`; `Intersection(A, B)` inherits all properties of both `A` and `B`.],
  c: [`A isa (A ∪ B)` and `B isa (A ∪ B)` (LUB); `(A ∩ B) isa A` and `(A ∩ B) isa B` (GLB). `Union(∅) = Empty : Type`; `Intersection(∅) = Any : Class`.],
  d: [Static lattice operations in the specification and type checker (`CLASS_LEVEL_BUILTINS`). Equality on `UnionType` lowers directly to `Intersection($TypeOf(x), $TypeOf(y))`. At runtime, polymorphic values carry their exact `WTag` and dispatch on value/type tag.],
  e: [`Empty = Union(∅)`, `Any = Intersection(∅)`, `FiniteFloat64 = Intersection(Float64, Real)`, and polymorphic operator dispatch domains such as `Union(Nat, Int) = Int`.],
  f: [Adhesive van Kampen semantics guarantee that two values in `Y ∪ Z` are equal iff they originate from the same element of `Y ∩ Z` — there is never accidental tagging collision or unglued duplication across shared subtypes.],
)

#type_entry(
  [`SubsetType` (`//`)],
  tag: [`$builtin.SubsetType`, operator `{(90)["//"](91)}`],
  a: [Refinement / subobject type `S = T // P`, where `P : T =>> Prop` is a characteristic map. In the topos, `S ↣ T` is the pullback of `⊤ : 1 -> Prop` along `P`. Also accepts a `Set(T)` or `List(T)` shorthand (e.g. `Nat//[42]`, `Nat//[0, 1]`).],
  b: [Exposes #raw("S.witness : S`x =>> P(x)") (extracts the predicate witness) and #raw("S.from : (T`x * P(x)) =>> S") (packs a value with its proof). Inherits all properties of `T`.],
  c: [`(T // P) isa T` via the canonical inclusion monomorphism. Pointwise implication `∀x. P(x) Implies% Q(x)` induces `(T // P) isa (T // Q)`.],
  d: [Represented symbolically by `PTerm.subsetType` (`PSubsetData { base, pred }`) in `compiler_w/proof_core.wh`. At runtime, `T // P` has the exact same representation as `T` (proof witnesses are erased); bounded numeric subsets like `Nat64` lower directly to unboxed 64-bit `W_INT` with boundary guards (`w_assert_nat`).],
  e: [Singletons `T // { : $ =% v }` (equivalently `T // [v]`, representing a fully evaluated value `v`), `PosNat = Nat // { : $ ≠% Nat.zero }`, `Nat64 = Nat // { : $ <% (2 ^ 64) }`, `Fin(n) = Nat // { : $ <% n }`, and `Empty = T // { : ⊥ }`.],
  f: [Execution in Wombat4 is *type narrowing*: evaluating an expression narrows its type downward in the lattice until it hits either a singleton `T // [v]` (success) or `Empty` (failure).],
)

#type_entry(
  [`DisjointUnion` (with `NamedValue` and `Total`)],
  tag: [`$builtin.DisjointUnion : List(NamedValue(Type)) <=>> Type`],
  a: [Tagged coproduct (sum type) indexed by distinct `Atom` tags paired with payload types via `->`: `DisjointUnion(.tag1 -> T1, .tag2 -> T2, ...)`, where `NamedValue(T) = < : name : Atom; value : T; >`.],
  b: [For each branch `.tag -> Ti`, `U.tag : Ti <=>> U` is an embedding constructor (so `U.tag` constructs values forward and destructures/pattern-matches them backward in #raw("{ : $ = U.tag `x; ... }")). `Total(Y) = DisjointUnion(.succeed -> Y, .fail -> Unit)` classifies decidable partiality via `Totalise : (X => Y) =>> (X =>> Total(Y))`.],
  c: [`DisjointUnion(...) : Type` (when all branch payloads live in `Type`). Variants with disjoint tags never alias even when payload types coincide (`U.a(1) ≠ U.b(1)`).],
  d: [Tags are registered and validated in `compiler_w/typecheck.wh` (`unionTags`). Lowered in `compiler_w/codegen_c.wh` to `WVal` with `tag = W_VARIANT` (`WVariant { union_name, tag, payload, has_ref }`, slab object `W_OBJ_VARIANT`). Supports Stage B4 Perceus in-place reuse via `w_variant_new_reuse` when a dead variant has `rc == 1`.],
  e: [`Total(Y).succeed(y)`, `Total(Y).fail(unit)`, and compiler AST/proof sums (`AstNode`, `PTerm`, `PFormula`).],
  f: [Pattern matching compiles to tag comparison (`strcmp(v.as.var->tag, ".foo") == 0`) followed by payload extraction. Printed by `w_fprint_val` as `UnionName.tag(payload)`.],
)

#type_entry(
  [`NewTypeData` (and `NewType`)],
  tag: [`$builtin.NewTypeData : Class`, operator `{["NewType"](95)}`],
  a: [Large structure #raw("< : Spec : StructureType; Unique : ∀%{ Spec`s1 * Spec`s2 =>> Prop : Unique%(StructureIso(s1, s2)) }; >") packaging a large specification structure (with carrier `$base : Type`) together with a proof that its category of models `Mod(Spec)` is *contractible* (unique isomorphism between any two models).],
  b: [`NewType` maps a singleton `@< NewTypeData : ... >` to a small rigid `T : Type` exposing `T.$spec = Spec` and all fields of `Spec`. Post-hoc extensions use `isEqual`; concrete models attach via `implementedBy`, `fastOverride ... by ...`, and `fastConvert ... by ...`.],
  c: [`NewTypeData : Class`; the resulting `NewType` lives in `Type` (size `0`). Distinct `NewType`s have no automatic `isa` edges unless explicitly declared via `isa ... by ...` or equated via `isEqual`.],
  d: [Declared in `wlib/builtin.wh`; demonstrated in `wlib/spec/nat.wh`, `wlib/spec/list.wh`, and `wlib/spec/rigidity.wh`. At runtime, values carry the abstract `NewType` identity (representation-independent) while executing concrete `implementedBy` / `fastOverride` C99 kernels.],
  e: [`Nat` (`NatSpec` + `natSpecUniqueIso`), `List(X)` (`ListSpec(X)` + `listSpecUniqueIso(X)`).],
  f: [Contractibility (`Unique%`, not mere existence of an isomorphism) guarantees zero $O(k^2)$ pairwise compatibility proofs and automatic diamond commutation across multiple implementations. Non-rigid specs (e.g. unbased `Vect(k, n)` with $G L_n(k)$ symmetry) intentionally fail `Unique` — see `docs/techSpec.typ` Appendix A.],
)

// =========================================================================
== Scalar, Logical, Symbolic, and Text Builtin Types
// =========================================================================

#type_entry(
  [`Atom`],
  tag: [`$builtin.Atom : Type`],
  a: [Nominal symbolic label type whose literals start with a dot followed by an identifier (optionally prefixed with `$`), e.g. `.addMonoid`, `.left`, `.$spec`. Exposes `Atom.fromConstant` to claim dot-prefixed constant literals.],
  b: [`Distinguishable(Atom)` (decidable equality `=?`/`==`, `≠?`) and `Combinable` (equality agreement). Used as the key type for property lookup on types (`T.prop`), structure fields (`s.field`), and `DisjointUnion` branch tags (`.tag -> T`).],
  c: [`Atom : Type`, `Atom isa Any`. No implicit `isa` or `convertsTo` to `String`.],
  d: [Lexed as `Literal` tokens matching `\.\$?[a-zA-Z...]*[%?]?'*`. Represented in C99 by `WVal` with `tag = W_ATOM` and `as.atom` (`const char *`, static string literal storage, zero heap allocation). Equality compares strings with `strcmp`.],
  e: [`.true`, `.false`, `.get`, `.set`, `.isAlive`, `.lifetime`, `.asPointer`, `.asAssignable`, `.succeed`, `.fail`, `.$base`, `.$spec`.],
  f: [Crucial distinction: `T.prop` passes `Atom` `.prop` to a *type* `T` (property access), whereas `f.prop` on a procedure `f` applies `f` to the `Atom` value `.prop`.],
)

#type_entry(
  [`Bool`],
  tag: [`$builtin.Bool : Type`],
  a: [Two-element decidable truth type (`2` in the topos) with distinguished constructors `Bool.true` and `Bool.false` (naming both breaks the $ZZ slash 2 ZZ$ swap symmetry, making `Bool` rigid).],
  b: [`Distinguishable(Bool)` and `Combinable` (equality agreement). Returned by all `?`-suffixed relational operators (`=?`/`==`, `≠?`, `<?`, `<=?`, `>?`, `>=?`, `:?`, `in?`), `Decidable.decideBool`, `isAlive`, `.isEmpty`, `.has`, `startsWith`, `endsWith`, `strContains`, `listContains`, `listAllTrue`, `fileExists`, `mathIsNan`, `mathIsInf`.],
  c: [`Bool isa Prop` (canonical monomorphism `2 ↣ Ω`: `Bool.true ↦ ⊤`, `Bool.false ↦ ⊥`). `Decidable(T, P)` precisely characterizes predicates `P : T =>> Prop` that factor through `Bool isa Prop`.],
  d: [Represented in C99 by `WVal` with `tag = W_BOOL` and `as.b` (`bool`, `w_bool(b)`, unboxed, zero allocation).],
  e: [`Bool.true`, `Bool.false`.],
  f: [Note that Wombat4 separates failing guards (`a = b`, `a < b`) from `Bool`-returning checks (`a == b`, `a <? b`) and `Prop`-valued statements (`a =% b`, `a <% b`). In C99 `w_fprint_val`, prints as `true` / `false`.],
)

#type_entry(
  [`String`],
  tag: [`$builtin.String : Type`],
  a: [Immutable finite sequence of characters/bytes; exposes `String.fromConstant` to claim double-quoted string literals (`"..."`) with escape unescaping (`\"`, `\\`, `\n`, `\t`, `\r`).],
  b: [`Distinguishable(String)`, `Combinable`, `Monoid` under concatenation `+` (identity `""`), lexicographic comparison (`<`, `<=`, `>`, `>=` and `?`/`%` variants). Value methods (`w_field_get`): `.length`, `.charAt(i)`, `.slice(a, b)`, `.startsWith(pre)`, `.endsWith(suf)`, `.contains(sub)`. Stdlib (`wlib/std/string.wh`): `strLen`, `charAt`, `strSlice`, `startsWith`, `endsWith`, `strContains`, `indexOf`, `strSplit`, `strJoin`, `strReplace`, `strTrim`, `charCode`, `fromCharCode`, `toString`, `parseNat`, `parseInt`, `parseRat`, `regexMatchAt`, `regexMatchFull`.],
  c: [`String : Type`, `String isa Any`. Converts from arbitrary values explicitly via `toString` (not implicit `isa`).],
  d: [Represented in C99 by `WVal` with `tag = W_STR` pointing to slab-allocated `WStr { size_t len; char *data; uint64_t hash; bool has_hash; }` (`W_OBJ_STR`). Uses pinned immortal static singletons (`g_empty_str` for `""` and `g_byte_strs[256]` for every 1-byte string, zero allocation!) and lazily caches 64-bit FNV-1a hashes (`w_str_hash`) for O(1) HAMT `Map`/`FinSet` key hashing.],
  e: [`""` (empty string, concatenation identity), single-byte strings `g_byte_strs[0..255]`.],
  f: [Immutable and null-terminated (`data[len] == '\0'`) while storing explicit `len`, making C99 interop (`regex.h`, `stdio.h`) zero-copy and O(1) for `.length`.],
)

// =========================================================================
== Exact Numeric Tower
// =========================================================================

#type_entry(
  [`Nat`],
  tag: [`$builtin.Nat : Type` (formal rigid spec in `wlib/spec/nat.wh`)],
  a: [Dedekind / Lawvere Natural Numbers Object (NNO) specified by 4 axioms in `NatSpec`: `$base = Nat : Type`, `zero : Nat`, injective `succ : Nat <=>> Nat`, `succNotZero : ∀n. succ n ≠% zero`, and second-order internal induction `induct` over `Nat =>> Prop`. Rigid via `natSpecUniqueIso` (`tests/big/natUniqueIso.w`). Claims non-negative integer constants via `Nat.fromConstant`.],
  b: [`CommutativeMonoid` `.addMonoid` (`addNat`, unit `0`), `CommutativeMonoid` `.mulMonoid` (`mulNat`, unit `1`), partial subtraction `subNat : Nat * Nat => Nat` (succeeds iff $a >= b$), partial additive inverse `negNat : Nat => Nat` (specializing `MonoidWithInv.inv`, succeeding only on `0`), `TotalOrder` `.order` (`leNat%`), `Distinguishable(Nat)`, `Combinable`, integer division `/`, modulo `intMod`, exponentiation `^`, bitwise ops (`bitAnd`, `bitOr`, `bitXor`, `bitShl`, `bitShr`, `bitPopcount`). Standard bounded subsets in `wlib/spec/nat.wh`: `PosNat`, `Nat64`, `Fin(n)`.],
  c: [`Nat isa Int isa Rational isa Real`. Because `Nat` has partial `subNat`/`negNat` and `Int` has total subtraction/negation, binary `-` yields `-2 : Int` for `3 - 5` and prefix `-` (`{["-"](82)}`) yields `0 : Nat` for `-0` and `-3 : Int` for `-3` (failing cleanly in any `Nat` context). `PosNat isa Nat`, `Nat64 isa Nat`, `Fin(n) isa Nat`.],
  d: [Mathematically arbitrary-precision (unbounded); currently lowered in `compiler_w/codegen_c.wh` + `runtime/wombat_rt.c` to `W_INT` (`int64_t`) with non-negativity boundary guards (`w_assert_nat` on `Nat`/`Nat64` annotations, closure parameters, and return values) and `w_sub_nat` for explicit partial `Nat` subtraction. Exact arbitrary-precision `BigNat` representation is a planned alternative rigid model.],
  e: [`Nat.zero` (`0`), `1 = Nat.succ(0)`, `Nat.succ` (embedding).],
  f: [Structural descent on `Nat` (e.g. `n - 1`, `bitShr(n, 1)`, `intMod`, Euclidean descent, and 2-arg lexicographic descent like Ackermann) is mechanically verified for `=>>` totality by `compiler_w/totality.wh` (Stage B2).],
)

#type_entry(
  [`Int`],
  tag: [`$builtin.Int : Type`],
  a: [Ring of integers (Grothendieck group completion of `Nat` under `+`, equivalently `QuotientType(Nat * Nat, (a, b) ~ (c, d) iff a + d =% c + b)`). Claims signed integer constants via `Int.fromConstant`.],
  b: [`AbelianGroup` under `+` (total subtraction `-` and total prefix negation `-x` refining `MonoidWithInv.inv` `{ T => T : op($, $out) = unit; op($out, $) = unit }`), `CommutativeMonoid` under `×`, `TotalOrder`, `Distinguishable(Int)`, `Combinable`, Euclidean modulo `intMod`, bitwise ops, explicit float conversion `intToFloat`.],
  c: [`Nat isa Int`; `Int isa Rational` (via #raw("{ Int`n <=>> Rational : n / 1 }")); `Int isa Real`. Converting `Int` down to `Nat` succeeds iff $n >= 0$ and fails otherwise.],
  d: [Represented in C99 by unboxed `WVal` with `tag = W_INT` and `as.i` (`int64_t`, `w_int(i)`). Arbitrary-precision `BigInt` is the planned exact fallback model when range narrowing cannot prove 64-bit bounds.],
  e: [`0`, `1`, `-1`.],
  f: [Prefix negation `{["-"](82)}` sits between `×`/`/` (`80`) and `^` (`85`), so `-2 ^ 2` parses as `-(2 ^ 2) = -4`; C99 `w_neg` guards `INT64_MIN` against signed-overflow UB. `w_pow` on `W_INT` computes integer exponentiation for non-negative exponents and promotes to `W_FLOAT` for negative exponents.],
)

#type_entry(
  [`Rational`],
  tag: [`$builtin.Rational : Type`],
  a: [Ordered field of exact rational numbers $QQ$, constructed as the effective quotient `QuotientType(Int * PosNat, crossEq)` (or equivalently reduced coprime pairs `(p, q)` with $q > 0$, $gcd(|p|, q) = 1$).],
  b: [Ordered field (`AbelianGroup` under `+`, `AbelianGroup` on non-zero elements under `×`, exact total division `/` on non-zero divisor), `TotalOrder`, `Distinguishable(Rational)`, `Combinable`.],
  c: [`Nat isa Int isa Rational isa Real`; `FiniteFloat64 isa Rational` (every finite IEEE-754 binary64 value $m dot 2^e$ is an exact dyadic rational).],
  d: [Declared in `wlib/builtin.wh` (`GROUND_UNIV_TYPES`); parsed via `parseRat` (`wlib/std/string.wh`) and used in specification/proof/approximate-cancellation semantics (`docs/techSpec.typ` §9). Full arbitrary-precision C99 `WRat` runtime kernel is planned alongside `BigInt`.],
  e: [`0`, `1`, `-1`, `1/2`.],
  f: [Serves as the exact mathematical bridge between integers, exact decimal/dyadic literals, `FiniteFloat64`, and `Interval` endpoints.],
)

#type_entry(
  [`Real`],
  tag: [`$builtin.Real : Type`],
  a: [Complete ordered archimedean field $RR$ (Dedekind cuts or Cauchy completions of `Rational` inside the topos). In Hyland's Effective Topos $bold("Eff")$, corresponds to computable reals; classical uncountable $RR$ is accessed by assuming classical axioms in `Prop`.],
  b: [Ordered field (`+`, `-`, `×`, `/`), `TotalOrder` (strict `<` is semidecidable constructively; `Eq%(Real)` is *not* `Distinguishable`), analytic functions (`mathSqrt`, `mathSin`, `mathCos`, `mathExp`, `mathLog`, etc.).],
  c: [`Nat isa Int isa Rational isa Real`. `Intersection(Float64, Real) = FiniteFloat64`. Converting `Real` to `Float64` is *never* an `isa` — it is always an explicit rounding operation (`Float64.fromReal` / `roundToFloat64`).],
  d: [Spec/type-level exact real type in `wlib/builtin.wh`. Computable streaming/ball-arithmetic runtime implementations are planned; in current native numeric code (`wlib/std/math.wh`, `wombat-sciw`), finite approximations execute via `Float64` / `W_FLOAT` or validated `Interval`.],
  e: [`0`, `1`, $pi$, $e$.],
  f: [Crucially, `Real` does *not* satisfy `Distinguishable(Real)` constructively — reflecting the undecidability of exact equality on computable reals and keeping Wombat4 honest about exact vs. approximate computation.],
)

// =========================================================================
== Approximate Numeric, Enclosure, and Probabilistic Types
// =========================================================================

#type_entry(
  [`FiniteFloat64`],
  tag: [`$builtin.FiniteFloat64 : Type` (`wlib/spec/approx.wh`)],
  a: [The finite subset of IEEE-754 binary64 numbers — exact dyadic rationals $m dot 2^e$ representable in 64-bit IEEE floating point (excluding `+Inf`, `-Inf`, and `NaN`).],
  b: [`Distinguishable(FiniteFloat64)` (since `NaN` is excluded, `=` is reflexive and decidable), `Combinable`, `FiniteFloat64.toRational` (`toExactRational`).],
  c: [`FiniteFloat64 isa Rational` (exact dyadic embedding) and `FiniteFloat64 isa Float64` — forming the exact pullback `Intersection(Float64, Real) = FiniteFloat64`.],
  d: [Declared in `wlib/builtin.wh` and `compiler_w/typecheck.wh` (`GROUND_UNIV_TYPES`, `BASE_TYPE_NAMES`); lowered to `W_FLOAT` (`double`) with finiteness invariant (`!isnan(x) && !isinf(x)`).],
  e: [`0.0`, `1.0`, $-1.0$, IEEE-754 `DBL_MAX`, `DBL_MIN`, machine epsilon $2^(-52)$.],
  f: [Separating `FiniteFloat64` from `Float64` preserves honest lattice algebra: finite floats embed cleanly into `Rational` and `Real`, whereas `NaN` and $plus.minus infinity$ stay strictly outside `Real`.],
)

#type_entry(
  [`Float64`],
  tag: [`$builtin.Float64 : Type` (`wlib/spec/approx.wh`)],
  a: [Full IEEE-754 binary64 approximate floating-point type, including finite dyadic numbers plus non-finite sentinels `Float64.posInf`, `Float64.negInf`, and `Float64.nan`.],
  b: [Exposes repeating non-associative choice chains `+'`/`-'` (`approxAddSub`, Shewchuk exact single-rounding accumulation) and `×'`/`/'` (`approxMulDiv`), explicit rounding `Float64.fromReal` (`roundToFloat64`), and C99 `<math.h>` primitives in `wlib/std/math.wh` (`mathSqrt`, trig/hyperbolic, `mathExp`, `mathLog`, `mathAbs`, `mathAtan2`, `mathPow`, `mathFloor`, `mathRound`, `mathNextDown`, `mathNextUp`, `mathIsNan`, `mathIsInf`, `floatToInt`, `floatDiv`, `floatFormat`).],
  c: [`FiniteFloat64 isa Float64`. Does *not* satisfy `Float64 isa Real` (because of `Inf`/`NaN`), and does *not* expose `.addMonoid`, `.mulMonoid`, or `.combinable` (because floating-point addition/multiplication violate associativity and `NaN` violates reflexivity).],
  d: [Represented in C99 by unboxed `WVal` with `tag = W_FLOAT` and `as.f` (`double`, `w_float(f)`). In `wlib/std/math.wh`, dense buffers of unboxed `double`s are held in `Float64Array` (`W_F64ARR`).],
  e: [`0.0`, `1.0`, `Float64.posInf`, `Float64.negInf`, `Float64.nan`.],
  f: [In core `wombat.wh`, `Float64` deliberately forbids exact `+`/`×` so non-associativity cannot silently break algebraic laws; scientific environments (`wombat-sciw`) may rebind operators via `%^overrideOperator` to Shewchuk-backed chains.],
)

#type_entry(
  [`Interval`],
  tag: [`$builtin.Interval : Type` (`wlib/spec/approx.wh`)],
  a: [Validated closed real enclosure `[lo, hi]` with invariant `lo <=% hi`, carrying a soundness witness in `Prop` that exact mathematical results of operations on enclosed values remain inside the resulting interval.],
  b: [Constructor `Interval.of` (`interval`), endpoints `.lo` and `.hi`, outward-rounded repeating choice chains `+'`/`-'` and `×'`/`/'` (rounding lower bounds toward $-infinity$ and upper bounds toward $+infinity$ once per chain via `mathNextDown` / `mathNextUp`).],
  c: [`Interval : Type`, `Interval isa Any`. Exact-rational intervals form a `CommutativeMonoid` (Minkowski sum); float-backed intervals use approximate `ApproxArith` chains.],
  d: [Declared in `wlib/builtin.wh` and `wlib/spec/approx.wh` (`GROUND_UNIV_TYPES`); realized using directed rounding primitives (`w_math_next_down`, `w_math_next_up`) over `Float64` endpoints (or exact `Rational` endpoints).],
  e: [Point intervals `[x, x]`, unit interval `[0, 1]`, symmetric error enclosure `[x - eps, x + eps]`.],
  f: [Independent intervals exhibit the classical *dependency problem* (`I -' I` widens rather than cancelling to `0`); correlated uncertainty is handled by `RV(Omega, T)` over `Dist(Omega)`.],
)

#type_entry(
  [`Dist(T)` (and `RV(Omega, T)`)],
  tag: [`$builtin.Dist : Type <=>> Type`, `RV(Omega, T) = Omega =>> T`],
  a: [Marginal probability distribution over `T : Type`, structured as a *Markov Category* (Fritz, Perrone, Patterson). Companion `ProbSpace = < : $base = Omega : Type; measure : Dist(Omega); >` pairs a sample space with a base measure.],
  b: [Operations well-defined on marginals: `Dist.dirac`, `Dist.uniform`, `Dist.categorical`, `Dist.expectation`, `Dist.variance`, explicit independent convolution `Dist.convolveAdd`, and `Dist.pushforward(mu, rv)`. Deliberately omits naive `+` / `+'` on bare `Dist(T)` because marginals discard joint correlation!],
  c: [`Dist : Type <=>> Type` (preserves size in `LEVEL_PRESERVING_CONTAINERS`). Correlated uncertain quantities live as random variables `RV(Omega, T) = (Omega =>> T)`, which *do* inherit exact pointwise `Ring`/`CommutativeMonoid` algebra (`x - x = 0`).],
  d: [Declared in `wlib/builtin.wh` and `wlib/spec/approx.wh`; currently spec- and library-level (discrete categorical / Monte Carlo / symbolic Markov-kernel backends fit cleanly behind the `Dist` interface).],
  e: [`Dist.dirac(0)` (point mass $delta_0$, variance 0), `Dist.uniform([0, 1])` (fair coin).],
  f: [Separating marginal `Dist(T)` from correlated `RV(Omega, T)` solves the interval dependency problem cleanly without hidden global correlation state.],
)

// =========================================================================
== Procedure and Action Types (Arrows)
// =========================================================================

#type_entry(
  [Pure Procedure Arrows (`=>`, `=>>`, `<=>>`, `<<=>>`)],
  tag: [`$builtin.PartialProcedure`, `TotalProcedure`, `EmbedProcedure`, `IsoProcedure`],
  a: [Exponential / morphism types in the timeless Elementary Topos:
    - `X => Y`: partial pure procedure (may fail by narrowing to `Empty`);
    - `X =>> Y`: total pure procedure (always terminates and succeeds on `X`);
    - `X <=>> Y`: embedding / monomorphism (total forward, partial inverse where defined, injective);
    - `X <<=>> Y`: isomorphism (total forward and total inverse).],
  b: [On embedding types `(X <=>> Y)`: type-level properties `(X <=>> Y).to(f) : X =>> Y`, `(X <=>> Y).rev(f)` (also postfix `f⁻¹`) `: Y => X`, and `(X <=>> Y).injective(f)` (injectivity `Prop` witness) — always properties of the *type*, never of the value `f`. All pure procedures have `.combinable` given by commutative combine `+`, and also support ordered fallback `~` and piping `x | f`.],
  c: [Strict arrow hierarchy (with contravariant domain and covariant codomain):
    `(X <<=>> Y) isa (X <=>> Y) isa (X =>> Y) isa (X => Y)`, and pure arrows embed into action arrows: `(X =>> Y) isa (X ~>> Y)` and `(X => Y) isa (X ~> Y)`.],
  d: [Totality of `=>>` is mechanically checked by `compiler_w/totality.wh` (Stage B2: structural/lexicographic/Euclidean/constructor descent and mutual recursion). Lowered by `compiler_w/codegen_c.wh` to C99 functions + `WVal` with `tag = W_CLOSURE` (`WClosure { WFnPtr fn; size_t env_len; WVal *env; const char *name; }`, slab object `W_OBJ_CLOSURE`). Supports top-level and codomain self-TCO (`goto _w_tco;`), `w_combine_plus` (`+`), and `w_fallback` (`~`).],
  e: [`@(Empty =>> Empty)` (monoid unit for `+` and `~`), identity #raw("{ X`x <<=>> X : x }"), constructor embeddings (`Nat.succ`, `List(X).cons`, `U.tag`).],
  f: [Function equality `Eq%(X =>> Y)` is extensional; partial procedures compare via `Totalise` into `Total(Y)`. Every procedure takes exactly one argument (multi-argument procedures take a `Tuple` `A * B`). Closures use `$` or `$in` for input and `$out` for output constraints (enabling bidirectional execution).],
)

#type_entry(
  [Action Arrows (`~>`, `~>>`) and Evil Arrows (`🕱=>`, `🕱=>>`, `🕱~>`, `🕱~>>`)],
  tag: [`$builtin.PartialAction`, `TotalAction`, `Evil*Procedure`, `Evil*Action`],
  a: [`X ~> Y` (partial action) and `X ~>> Y` (total action) classify time-dependent procedures that read/write `Assignable`/`Pointer` state, consume `ActionStream`s, or perform OS I/O, carrying start/end stamps in `TimeOrder`. The four `🕱`-prefixed *evil* arrows classify procedures permitted to peek inside a rigid `NewType`'s concrete representation.],
  b: [Actions sequence strictly left-to-right across `;` (`end(a) < start(b)` in `TimeOrder`). Partial actions (`~>`) execute *transactionally*: if a branch fails under `~` or `+`, tentative state writes and `delete` generation bumps are rolled back (`w_tx_begin` / `w_tx_commit` / `w_tx_rollback`). Evilness is discharged via `fastOverride` / `implementedBy` once extensional compliance with `T.$spec` is proved.],
  c: [`(X ~>> Y) isa (X ~> Y)`, `(X =>> Y) isa (X ~>> Y)`, `(X => Y) isa (X ~> Y)`. Under *Local Effect Encapsulation* (`compiler_w/typecheck.wh`), any `~>>` (resp. `~>`) closure whose mutation stays strictly inside fresh `local`/`withRegion` slots with no external mutable capabilities or I/O promotes automatically to pure `=>>` (resp. `=>`).],
  d: [Represented identically at runtime as `W_CLOSURE` (`WFnPtr` taking `(WVal *env, WVal arg)` and returning `WRes`). Thread-local transactional undo log (`g_undo`, `g_tx_depth`, `g_tx_owner_marks`) in `runtime/wombat_rt.c` implements speculative rollback in $O("mutations")$.],
  e: [OS/IO actions in `wlib/std/io.wh` (`readFile`, `writeFile`, `print`, `runCmd`, `cliArgs`, etc.), `new`, `local`, `static`, `delete`, `withRegion`, `:=`, `+:=`, `-:=`, `×:=`.],
  f: [Side-effecting actions (`~>`, `~>>`) are statically forbidden inside pure `{' ... }` streams and inside Stage B5 parallel fork-join combinators (`parMap`, `parFold`, `parBoth`, `parRangeMap`), whereas locally encapsulated actions promoted to `=>>` are permitted in both.],
)

// =========================================================================
== Pure Collection and Composite Value Types
// =========================================================================

#type_entry(
  [`Tuple` (`Tuple[T1, ..., Tn]`, `T1 * ... * Tn`)],
  tag: [`$builtin.Tuple : List Type <=>> Type`, `product` `*`],
  a: [Finite Cartesian product of types (`Tuple[] = Unit`, 1-tuple `,x : Tuple[T]`, $n$-tuple `(a, b, c) : Tuple[A, B, C]`). Both `*` and `,` are repeating non-associative flat operators.],
  b: [Positional projection `w_tuple_get(tup, idx)`, destructuring in patterns #raw("(`a, `b) = p"), introspection `tupleToList`, element-wise `.combinable`, and `Distinguishable` when all component types are `Distinguishable`.],
  c: [Covariant in every component along `isa`. `Tuple[T, ..., T]` (homogeneous) `convertsTo List(T)` (part of the collection conversion chain `Tuple -> List -> MultiSet -> Set -> subset Type`). `oneTuple : T <<=>> Tuple[T]`.],
  d: [0-tuple canonicalizes to `W_UNIT`. Non-empty tuples are represented in C99 by `WVal` with `tag = W_TUPLE` pointing to slab-allocated `WTuple { size_t len; WVal *items; bool has_ref; }` (`W_OBJ_TUPLE`). Tracks `has_ref` for O(1) fast-path escape checking.],
  e: [`()` (`unit : Tuple[]`), `,x` (1-tuple), `(a, b)` (pair via `w_pair`).],
  f: [Because `*` is flat and non-associative, `A * B * C` is a 3-tuple `Tuple[A, B, C]`, *not* nested pairs `(A * B) * C` — matching mathematical product notation directly.],
)

#type_entry(
  [`List(X)`],
  tag: [`$builtin.List : Type <=>> Type` (formal rigid spec in `wlib/spec/list.wh`)],
  a: [Rigid initial algebra / free monoid on `X` (`ListSpec(X)`): `$base = List : Type`, `nil : List` (`[]`), injective `cons : X * List <=>> List` (`[h | t]`), `consNotNil`, and structural induction `induct`. Rigid via `listSpecUniqueIso(X)`.],
  b: [Spec derived ops (`wlib/spec/list.wh`): `fold`, `len`, `append`, `head`, `tail`, `index`, `reverse`, `splitAt`, `addMonoid : Monoid` (`append`, identity `[]`), `map`. Runtime fields (`w_field_get`): `.length`, `.at(i)`. Stdlib (`wlib/std/list.wh`): `listMap`, `listFilter`, `listSum`, `listAllTrue`, `listRange`, `listConcat`, `listAppend`, `listReverse`, `listSlice`, `listZip`, `listContains`, `listSetAt`, `sortIntPairs`, plus Stage B5 parallel fork-join `parMap`, `parFold`, `parBoth`, `parRangeMap`.],
  c: [Covariant along `isa`: `Isa%(X, Y)` induces `List(X) isa List(Y)` (so `[] : List(Empty)` upcasts to any `List(T)`). `List(X) convertsTo MultiSet(X)` (and transitively `Set(X)` and `Stream(X)` for `for` loops). Preserves `mugen` size (`List(X) : Type` for `X : Type`).],
  d: [Represented in C99 by `WVal` with `tag = W_LIST` pointing to a lightweight slice view `WList { size_t offset; size_t len; WListBuf *buf; bool has_ref; }` (`W_OBJ_LIST`) sharing a reference-counted backing buffer `WListBuf { size_t used; size_t cap; WVal *items; }` (`W_OBJ_LISTBUF`). Empty list is a pinned static singleton (`g_empty_list_obj`). Supports O(1) tail slicing (`w_list_uncons`), amortized O(1) persistent append, and Stage B4 Perceus in-place reuse (`w_list_append_uniq`, `w_list_set_at_uniq`) when `g_tx_depth == 0` and both `WList` and `WListBuf` have `rc == 1`. Rigidly swappable with `ConsList`, `ArrayList`, `RopeList`, or `FingerTree` models.],
  e: [`[]` (`List(X).nil`, `w_list_empty()`), `[a, b, c]`, `[head | tail]`.],
  f: [Supports #raw("for `x in xs do ... od") iteration and structural tail descent in `compiler_w/totality.wh`. `w_par_map` / `w_par_fold` split `WList` slices across worker pthreads (8 MB stacks, `WOMBAT_THREADS` override) with zero lock contention on thread-local slabs.],
)

#type_entry(
  [`Vector(n, X)`],
  tag: [`$builtin.Vector`],
  a: [Length-indexed fixed-size sequence of $n : "Nat"$ elements of type `X : Type` (equivalently the dependent refinement `List(X) // { : $.length =% n }` or `Fin(n) =>> X`).],
  b: [Total O(1) indexing by `Fin(n)` (bounds-guaranteed without runtime failure), length `.len = n`, element-wise map/zip with matching length `n`.],
  c: [`Vector(n, X) isa List(X)` (forgetting the static length index); covariant in `X` along `isa`. Preserves `mugen` size (`LEVEL_PRESERVING_CONTAINERS`).],
  d: [Declared in `wlib/builtin.wh`; used in dependent-type signatures (e.g. #raw("{ List(X)`lx =>> Vector(lx.len, X) : ... }")). At runtime lowers to `W_LIST` (or contiguous `W_F64ARR` for dense numeric `Vector(n, Float64)` in `wombat-sciw`).],
  e: [Empty vector `Vector(0, X)` (`[]`), coordinate basis vectors `CoordVect(k, n)` (rigid once basis is fixed).],
  f: [Contrast with unbased abstract vector spaces `Vect(k, n)`, which are *not* rigid (`G L_n(k)` automorphism group) and remain large `Structure`s.],
)

#type_entry(
  [`MultiSet(X)`],
  tag: [`$builtin.MultiSet : Type <=>> Type`],
  a: [Free commutative monoid on `X` (unordered bags tracking element multiplicity), specified with `empty`, `insert`, commutativity of insertion, and bag union.],
  b: [Multiplicity queries, `CommutativeMonoid` under bag union, membership (`in`, `in?`, `in%`, `@in%`).],
  c: [`List(X) convertsTo MultiSet(X)` (forgetting order) and `MultiSet(X) convertsTo Set(X)` (forgetting multiplicity). Covariant in `X` along `isa`; preserves size in `Type`.],
  d: [Declared in `wlib/builtin.wh` (`LEVEL_PRESERVING_CONTAINERS`); currently spec/library-level (concrete finite bags can be backed by persistent `Map(X, Nat)` over the C99 HAMT).],
  e: [`MultiSet(X).empty`.],
  f: [Sits in the canonical conversion chain `Tuple -> List -> MultiSet -> Set -> subset Type`, used for order-independent specifications such as `sameMultiSet(xs, sort(xs))`.],
)

#type_entry(
  [`Set(X)`],
  tag: [`$builtin.Set : Type <=>> Type`],
  a: [Power object $cal(P)(X) = (X " =>> " "Prop")$ of the Elementary Topos — extensional collections of elements of `X` (potentially infinite!).],
  b: [Membership 4-way family (`in`, `in?`, `in%`, `@in%`), lattice operations (`∪`, `∩`, `⋃`, `⋂`), free join-semilattice laws on finite subsets.],
  c: [`MultiSet(X) convertsTo Set(X)` (and transitively `List(X) convertsTo Set(X)`). `Set(X)` converts to subset type `X // { : $ in% S }` (enabling shorthand `Nat//[0, 1]`). Note: `Set(X)` as power object is *not* unconditionally computable for arbitrary infinite predicates; computable finite sets live in `FinSet(X)`.],
  d: [Spec/topos type in `wlib/builtin.wh` (`LEVEL_PRESERVING_CONTAINERS`). Finite computable sets execute via `FinSet(K)` (`W_FINSET`).],
  e: [`∅` (`$builtin.emptySet`), singleton sets, and finite literal sets converted from lists (`[0, 1]`).],
  f: [Any concrete implementation of finite `Set(X)` (hash set, balanced tree, bitset) is rigid only if it does not leak arbitrary iteration order without a `TotalOrder(X)`.],
)

#type_entry(
  [`Map(K, V)` and `FinSet(K)`],
  tag: [`$builtin.Map`, `$builtin.FinSet` (`wlib/std/map.wh`)],
  a: [Computable persistent finite key-value maps (`Map(K, V)`) and persistent finite sets (`FinSet(K)`) over `Distinguishable` hashable keys `K`.],
  b: [
    - `Map` constructors & methods (`w_field_get`): `emptyMap`, `mapFromList`, `.size` / `.length`, `.keys`, `.values`, `.entries`, `.has(k)`, `.get(k)` (partial: fails if absent), `.getOr(k, def)`, `.put(k, v)`, `.remove(k)`.
    - `FinSet` constructors & methods (`w_field_get`): `emptyFinSet`, `finSetFromList`, `.size` / `.length`, `.toList`, `.has(x)`, `.add(x)`, `.remove(x)`, `.union(b)`, `.inter(b)`, `.diff(b)`.],
  c: [`Map(K, V) : Type` and `FinSet(K) : Type` (`LEVEL_PRESERVING_CONTAINERS`). `FinSet(K)` is directly iterable in #raw("for `x in s do ... od") and `take(n, s)` via `w_finset_to_list`.],
  d: [Implemented in `runtime/wombat_rt.c` as persistent 32-way Hash Array Mapped Tries (`WHamtNode`, 5 bits per level, popcount-compressed `bitmap`, `W_OBJ_HAMT`) wrapped in `WMap { size_t len; WHamtNode *root; }` (`W_MAP`, `W_OBJ_MAP`) and `WFinSet { size_t len; WHamtNode *root; }` (`W_FINSET`, `W_OBJ_FINSET`). Supports exact node RC sharing and Stage B4 Perceus in-place reuse (`w_map_put_uniq`, `w_map_remove_uniq`, `w_finset_add_uniq`, `w_finset_remove_uniq`) on confined unique locals.],
  e: [`emptyMap` (`w_map_empty()`), `emptyFinSet` (`w_finset_empty()`).],
  f: [Workhorse data structures of the self-hosted compiler (`compiler_w/`): persistent scopes, `ProofCtx`, `mugen` graph maps, and visited sets in Mini-TLC (`tla.wh`) all rely on `Map` and `FinSet` with structural equality (`w_hamt_eq_map`, `w_hamt_eq_set`).],
)

#type_entry(
  [`Float64Array` (internal dense numeric buffer)],
  tag: [`W_F64ARR` (`wlib/std/math.wh`, `runtime/wombat_rt.{h,c}`)],
  a: [Unboxed, contiguous, immutable 1D array of IEEE-754 `double` values designed as the zero-overhead storage kernel for high-performance numeric arrays, matrices, tensors, and Geometric Algebra multivectors (`wombat-sciw`).],
  b: [Runtime fields (`w_field_get`): `.length`, `.at(i)`. Primitives in `wlib/std/math.wh`: `f64New`, `f64FromList`, `f64ToList`, `f64Len`, `f64Get`, `f64Set` (plus Perceus `w_f64_set_uniq`), `f64Slice`, `f64Concat`, `f64Sum` (Shewchuk exact sum), `f64Add`, `f64Sub`, `f64Scale`, `f64Dot`, `f64Norm`, `f64Axpy`, `f64Transpose`, `f64Gemm`, `f64Gemv`, `f64LuSolve`, `f64Det`, `f64Inv`, `f64Cholesky`, `f64Qr`, `f64SymEig`, `f64Svd`.],
  c: [Directly iterable in `for` loops (`w_for_each`) and accepted by `listAt`/`listLength` fast paths. Converts explicitly to/from `List(Float64)` via `f64FromList` / `f64ToList`.],
  d: [Represented in C99 by `WVal` with `tag = W_F64ARR` pointing to slab-allocated `WF64Arr { size_t len; double *data; }` (`W_OBJ_F64ARR`) with a raw contiguous `double[len]` buffer (no per-element `WVal` tag overhead).],
  e: [Zero-filled `f64New(n, 0.0)`, empty array `f64New(0, 0.0)`.],
  f: [Provides cache-friendly dense C99 linear algebra (LU, Cholesky, Householder QR, Jacobi symmetric eigensolver, Golub–Kahan SVD) without leaving Wombat4's immutable value semantics.],
)

// =========================================================================
== Time, Mutable State, Lifetimes, and Lazy Streams
// =========================================================================

#type_entry(
  [`TimeOrder` (and TLA+ type aliases)],
  tag: [`$builtin.TimeOrder : Type` (`wlib/spec/temporal.wh`)],
  a: [Primitive linear order in `Type` stamping the start and end of every executed `Action` (`~>`, `~>>`). Sequencing `a ; b` between actions imposes `end(a) < start(b)` in `TimeOrder`, while pure expressions live outside time.],
  b: [Grounds Wombat4's embedded TLA+ vocabulary in `wlib/builtin.wh` and `wlib/spec/temporal.wh`: `Behavior(S) = TimeOrder =>> S`, `StateProp(S) = S =>> Prop`, `StepProp(S) = (S * S) =>> Prop`, `TempProp(S) = Behavior(S) =>> Prop`, and `TlaSpec(S, V)`, together with temporal proof combinators (`tlaInv1`, `tlaStutterRefine`, modal S4 & `↝%` rules).],
  c: [`TimeOrder : Type` (size `0`, `GROUND_UNIV_TYPES`). Because `TimeOrder`, `S`, and `Prop` all have size `0`, quantifying over `TimeOrder` keeps every TLA+ temporal proposition strictly inside small `Prop`.],
  d: [Checked symbolically by `compiler_w/proof.wh` (TLA+ proof rules) and exhaustively on finite state spaces by Mini-TLC in `compiler_w/tla.wh` (BFS reachability, Tarjan SCCs, `WF%`/`SF%` fairness, minimal stem+lasso counterexamples). No runtime `WTag` is needed for `TimeOrder` itself; action ordering is enforced by C99 sequential evaluation of `;`.],
  e: [Abstract discrete time indices $0, 1, 2, ...$ indexing `Behavior(S)` traces (compilation occurs before time `0`).],
  f: [Stuttering invariance `[Next]_v` over `TimeOrder` is the stateful counterpart of `NewType` rigidity, allowing internal micro-steps to refine an abstract specification cleanly.],
)

#type_entry(
  [`Assignable(X)`],
  tag: [`$builtin.Assignable : Type <=>> Type`],
  a: [Immutable reference handle to a mutable cell storing a value of type `X : Type`, with *implicit dereferencing* in homage to Algol 68 (`Assignable(X) convertsTo X` by reading the cell at the current `TimeOrder`).],
  b: [Allocation across 4 lifetimes: `static T init`, `local T init`, `new T init`, `r.new(T, init)` / `regionNew(r, T, init)`. Mutation actions: `:=`, `+:=`, `-:=`, `×:=`, `delete(r)` (heap only). Handle methods (`w_field_get`): `.get` (explicit read), `.set` (returns write closure), `.isAlive` (`Bool`), `.lifetime` (`"heap"` | `"local"` | `"static"` | `"region"`), `.asPointer` (switches view to `Pointer(X)` over the same slot). Unknown `.field` accesses auto-dereference to the stored value `X`!],
  c: [`Assignable(X) convertsTo X` (one-way, via `Assignable(X).get` action; *not* `isa` because reading is time-dependent). Statically forbidden to nest directly: `Assignable(Assignable(X))` is rejected by Pass 1 of `compiler_w/typecheck.wh` (`checkNoNestedAssignable`) to prevent ambiguous double-dereferencing. `Assignable(Pointer(X))` is permitted (auto-derefs at most once to `Pointer(X)`).],
  d: [Represented in C99 by `WVal` with `tag = W_REF` carrying `WRef { uint32_t slot_id; uint32_t gen; uint32_t owner_id; uint8_t lifetime; uint8_t is_ptr = 0; }` referencing thread-local `WSlot` tables (`runtime/wombat_rt.c`). Enforces generational use-after-free detection, `double-delete` errors, lexical non-escape checks (`w_check_no_escape_from_owner`, `w_owner_outlives`), and transactional rollback on `~>` failure.],
  e: [Fresh handles produced by `local(Nat, 0)`, `new Nat 0`, `static(Any, unit)`, `r.new(Nat, 0)`.],
  f: [Assigning `a1 := a2` between two `Assignable`s auto-derefs `a2` and copies the value. Confined `local` `Assignable`s enable both Local Effect Encapsulation (`~>>` → `=>>`) and Stage B4 Perceus `*_uniq` in-place mutation (`acc := listAppend(acc.get, x)` → `w_list_append_uniq`).],
)

#type_entry(
  [`Pointer(X)`],
  tag: [`$builtin.Pointer : Type <=>> Type`],
  a: [Twin mutable reference handle structurally identical to `Assignable(X)` across all 4 lifetimes and transactional semantics, *except* that it performs *no* implicit dereferencing.],
  b: [Same allocation (`static`/`local`/`new`/`r.new` with `Pointer(T)`), mutation (`:=`, `+:=`, `-:=`, `×:=`, `delete`), and handle methods (`.get`, `.set`, `.isAlive`, `.lifetime`, `.asPointer`, `.asAssignable`) as `Assignable(X)`. Calling `.asAssignable` on `Pointer(Assignable(X))` is rejected (matching the nested-`Assignable` ban).],
  c: [`Pointer(X)` has *no* `convertsTo X` edge: writing `p + 1` or `n : Nat = p` is a type error (must write `p.get + 1`). Arbitrary nesting `Pointer(Pointer(X))` and cyclic pointer graphs inside `withRegion` are fully permitted.],
  d: [Shares the exact same C99 `WVal` representation `W_REF` as `Assignable(X)`, distinguished by `is_ptr = 1`. `w_deref` is a no-op when `is_ptr == 1`, and `w_field_get` never forwards unknown field lookups through a `Pointer`.],
  e: [Explicit handles from `new Pointer(Nat) 0`, `local(Pointer(Nat), 0)`, `r.new(Pointer(Node), n)`, or `a.asPointer`.],
  f: [Solves Algol 68's classic pointer-movement friction: `pp := p` moves the pointer handle itself into `Assignable(Pointer(X))` or `Pointer(Pointer(X))`, whereas `p1 := p2.get` copies the pointee value explicitly.],
)

#type_entry(
  [`Region`],
  tag: [`$builtin.Region : Type`],
  a: [First-class scoped arena lifetime handle introduced by #raw("withRegion { `r : ... }") (`w_with_region`), owning all `Assignable`/`Pointer` slots allocated inside that arena.],
  b: [Method `.new` (`r.new(T, init)` / `r.new(Pointer(T), init)`, thunk `w_thunk_reg_new`) and equivalent function `regionNew(r, T, init)`.],
  c: [`Region : Type` (`GROUND_UNIV_TYPES`, `BASE_TYPE_NAMES`). Cannot escape its defining `withRegion` block (`w_val_has_ref` returns `true` for `W_REGION`).],
  d: [Represented in C99 by `WVal` with `tag = W_REGION` and `as.region_id` (`uint32_t` index into the thread-local `WOwner` parent-child tree). When `withRegion` exits, `w_check_no_escape_from_owner` verifies no handle owned by `r` escapes in the return value, and `w_close_owner` bulk-invalidates every slot in `r` via generation increment.],
  e: [The scoped arena handle `r` bound inside #raw("withRegion { `r : ... }").],
  f: [Permits arbitrary aliasing and cyclic `Pointer` graphs (e.g. doubly linked lists, AST parent pointers, graphs) inside the arena with zero borrow-checker annotations and zero dangling pointers, while still qualifying for Local Effect Encapsulation (`~>>` → `=>>`).],
)

#type_entry(
  [`Stream(X)` and `ActionStream(X)`],
  tag: [`$builtin.Stream`, `$builtin.ActionStream : Type <=>> Type`],
  a: [Coinductive lazy pull streams: `Stream(X) = Unit => X * Stream(X)` (pure, referentially transparent, created by primed generator `{' X : ... yield(x) ... }`) and `ActionStream(X) = Unit ~> X * ActionStream(X)` (side-effectful, time-ordered, transactional under `~`, created by `{~' X : ... yield(x) ... }`).],
  b: [Generator primitives `yield(x)` and `yieldFrom(s)` (O(1) lazy delegation); consumers #raw("for `x in s do body od"), `take(n, s)`, lazy `takeStream(n, s)`. Runtime methods (`w_field_get`) and callable protocol: `.next` (or `s()`, yielding `(head, tail)` or failing on exhaustion), `.isEmpty` (`Bool`), `.toList` (for finite streams).],
  c: [`Stream(X) isa ActionStream(X)` (mirroring `=>> isa ~>>`). `List(X)` and `FinSet(X)` lift lazily to `Stream(X)` (`w_stream_from_list`) for `for`/`take`/`takeStream`. Both preserve `mugen` size (`LEVEL_PRESERVING_CONTAINERS`).],
  d: [Represented in C99 by `WVal` with `tag = W_STREAM` pointing to slab-allocated `WStream { bool is_action; WStreamStepFn step_fn; void *state; }` (`W_OBJ_STREAM`), where `step_fn` returns `1` (yield item + continuation), `0` (clean exhaustion), or `-1` (hard error). Pure streams `{'` are statically checked by `compiler_w/typecheck.wh` (`checkStreamPurity`, `checkStreamTotality`) to forbid external mutation/I/O/ActionStreams and to forbid failing expressions around `yield`.],
  e: [Exhausted stream `{' : unit }`, infinite generators such as `natsFrom(0)`, lazy slices `takeStream(n, s)`.],
  f: [*Clean exit $eq.not$ error:* because end-of-stream is signaled by normal generator return, the body of every generator must be non-failing; any unexpected runtime failure (e.g. use-after-free in `{~'`) propagates as a hard error (`-1`) rather than being silently swallowed as end-of-stream.],
)

// =========================================================================
== Internal Runtime and Self-Hosted Compiler Types
// =========================================================================

Beyond the user-facing language types above, the C99 runtime (`runtime/wombat_rt.{h,c}`) and self-hosted compiler (`compiler_w/*.wh`) define a small set of internal carrier types that realize Wombat4's semantics on real hardware.

#type_entry(
  [`WVal` / `WTag`, `WRes`, and `WObjHdr` / `WObjKind` (C99 Runtime Core)],
  tag: [Internal C99 types in `runtime/wombat_rt.h`],
  a: [
    - `WVal`: uniform 16-byte tagged runtime value pairing `WTag tag` (18 tags: `W_UNIT`, `W_BOOL`, `W_INT`, `W_FLOAT`, `W_ATOM`, `W_STR`, `W_TUPLE`, `W_LIST`, `W_MAP`, `W_FINSET`, `W_STRUCT`, `W_VARIANT`, `W_CLOSURE`, `W_REF`, `W_REGION`, `W_STREAM`, `W_TYPE`, `W_F64ARR`) with an unboxed scalar or heap-object pointer union.
    - `WRes`: `semidet` execution outcome `{ bool ok; WVal val; const char *err; }` encoding success (singleton narrowing) vs. deterministic failure (`Empty` narrowing).
    - `WObjHdr`: 64-bit packed prefix header immediately preceding every heap-allocated runtime object (`13` `WObjKind` kinds: `W_OBJ_RAW` through `W_OBJ_F64ARR`).],
  b: [`WObjHdr` packs: 24-bit reference count (`W_RC_MASK`, saturating at `W_RC_IMMORTAL = 0xFFFFFF`), 8-bit flags (`W_HDR_HOT`, `W_HDR_SLAB`, `W_HDR_FREED`, `W_HDR_PINNED`, `W_HDR_BORROWED_DATA`), 8-bit size class (`0..8` for 24..512 B slabs or `0xFF` for `LARGE`), 8-bit `WObjKind`, and 16-bit `owner_tid`. Helpers: `w_rc_inc`, `w_rc_dec`, `w_val_is_unique`, `w_slab_try_reuse`, `w_heap_get_stats`, `w_val_tag`.],
  c: [Internal C99 implementation layer beneath all Wombat `Type`s; not exposed as Wombat surface types (except diagnostic `valTag` and `heapInplaceReuses`).],
  d: [Thread-local 9-class 64 KB slab + O(1) freelist arena (`WThreadHeap` in `W_TLS`), with lock-free owner-thread fast-path RC and atomic CAS cross-thread RC for Stage B5 fork-join parallelism. Companion internal state structs (`WSlot`, `WOwner`, `WUndoEntry`, `WLifetime`) in `runtime/wombat_rt.c` back generational memory safety and transactional rollback.],
  e: [Pinned immortal singletons (`W_HDR_PINNED`): `g_empty_str`, `g_byte_strs[0..255]`, `g_empty_list_obj`; success/failure constructors `w_ok(v)` and `w_fail(msg)`.],
  f: [Zero-UB invariant: every runtime primitive validates `WTag`s and bounds, returning `w_fail(...)` on any violation rather than triggering undefined behavior. `w_obj_is_unique(p)` (`rc == 1 && !(flags & (PINNED | FREED))`) is the exact guard for Stage B4 Perceus in-place reuse.],
)

#type_entry(
  [Compiler Internal Types (`AstNode`, `PTerm`, `PFormula`, `TypeSig`, `mugen` Constraints)],
  tag: [Internal Wombat4 structures/sums in `compiler_w/*.wh`],
  a: [
    - `AstNode` (`compiler_w/ast.wh`): 20-variant `DisjointUnion` (`.ident`, `.newIdent`, `.freeIdent`, `.literal`, `.clParam`, `.clRslt`, `.underscore`, `.tuple`, `.semi`, `.equal`, `.call`, `.closure`, `.structType`, `.streamGen`, `.forLoop`, `.foreach`, `.idListType`, `.successTarget`, `.withLevel`, `.withSpan`) representing parsed Wombat4 programs with source spans and optional `mugen` level suffixes.
    - `PTerm` (10-variant `DisjointUnion`) and `PFormula` (22-variant `DisjointUnion`) (`compiler_w/proof_core.wh`): symbolic term and proposition kernel (including TLA+ temporal formulas) used by the proof checker, `LAWS.wh` verifier, and Mini-TLC model checker.
    - `TypeSig`, `CheckReport`, `ProofCtx`, `StructSchema`, `BuiltinInfo`: internal compiler analysis records in `typecheck.wh`, `proof_core.wh`, and `codegen_c.wh`.],
  b: [AST span/level unwrap helpers (`unwrapSpan`, `unwrapLevel`, `getSpan`), capture-avoiding substitution, alpha-equivalence, and normalization over `PTerm`/`PFormula`, plus Bellman–Ford difference constraints (`u + k <= v`) for `mugen` universe checking (`checkUniverses`).],
  c: [Ordinary Wombat4 `Structure`s and `DisjointUnion`s living in `Type` (using `Any` for mutually recursive fields so the self-hosted compiler compiles itself cleanly in 3-stage bootstrap fixed point).],
  d: [Compiled by `wombat_c` itself into `bootstrap/wombat_c.c` (using `W_STRUCT`, `W_VARIANT`, `W_MAP`, `W_FINSET`, `W_LIST`, `W_STR`, including 99 Perceus `*_uniq` in-place reuse sites inside the compiler's own generated C99).],
  e: [`EMPTY_SPAN`, `SIG_UNKNOWN`, `emptyProofCtx`, `PFormula.top(unit)`, `PFormula.bottom(unit)`.],
  f: [Because the compiler is 100% self-hosted in Wombat4, these internal compiler types serve as both the specification of the compiler's IRs and a live stress test of Wombat4's own `Structure`, `DisjointUnion`, HAMT `Map`/`FinSet`, and `local`-encapsulated pure functions.],
)
