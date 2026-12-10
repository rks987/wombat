%/include ../wlib/wombat.wh
# examples/universes.w -- Showcase of Wombat4's mugen universe system (Appendix B):
#   1. Defaulting (typical ambiguity): zero universe annotations in ordinary code.
#   2. Cumulativity via `isa`: Type↑0 isa Type↑1, lifting small types automatically.
#   3. Explicit annotations on ANY identifier or operator:
#        ↑<spec>   (primary Unicode)
#        ^^<spec>  (ASCII fallback)
#        ⁰¹²       (superscript digit shorthand)
#   4. Displacement arity: single-shift default (Category↑+1) + multi-level (Category↑(1, 0)).
#   5. Paradox rejection: Russell's paradox fails universe cycle check.

%^package wombat.examples.universes
%^import wombat.spec.rigidity

# ============================================================================
# 1. Sensible Defaulting: Zero Annotations Needed!
# ============================================================================
# `id` is automatically mugen shift-polymorphic over any universe level:
`id = { Type``T * T`x =>> T : x };

# Concrete ground uses default to minimal level 0:
`n0 : Nat = id(Nat, 42);

# Higher-level uses automatically shift `id` up by +1 (no annotation needed!):
`t0 : Type = id(Type, Nat);

# `TypeCat` is the category of small types and total functions.
# Under mugen + cumulativity, `Ob = Type` (in Type↑1) and `Hom = (X =>> Y)`
# (in Type↑0, lifted via `Type↑0 isa Type↑1`), so `TypeCat` automatically
# receives `Category↑+1` without a single universe annotation!
`TypeCat : Category = @< Category :
  Ob = Type;
  Hom = { Ob`X * Ob`Y <=>> Type : X =>> Y };
  id = { Ob`T <=>> (T =>> T) : { T`x =>> T : x } };
  comp = { (``Y =>> ``Z)`g * (``X =>> Y)`f =>> (X =>> Z) : { X`x =>> Z : g(f x) } };
  assoc = $TBS;
  idLaw = $TBS;
>;

# ============================================================================
# 2. Cumulativity via `isa`
# ============================================================================
# Because `Type↑0 isa Type↑1`, a list mixing `Nat : Type↑0` and `Type↑0 : Type↑1`
# automatically widens to `List(Type↑1)`!
`mixedTypes : List(Type↑1) = [Nat, Type↑0];

# ============================================================================
# 3. Explicit Annotations on Identifiers AND Operators
# ============================================================================
# Primary Unicode `↑`, ASCII fallback `^^`, and superscript digits `⁰¹` are equivalent:
`u0_unicode : Type↑1 = Type↑0;
`u0_ascii   : Type^^1 = Type^^0;
`u0_super   : Type¹ = Type⁰;

# Explicit relative mugen displacement (`↑+1`) on identifiers and operators:
`LargeCategory = Category↑+1;
`BigProp : Type↑2 = Prop↑1;

# Explicit annotations attached directly to operators (`=>>`, `∀%`, `∪`, `< : >`):
`higherFn : (Type↑0 =>>↑1 Type↑0) = { Type↑0`T =>>↑1 Type↑0 : List(T) };

`smallForall : Prop↑1 = ∀%↑1 { Type↑0`T =>>↑1 Prop↑0 : T =% T };

`liftedUnion : Type↑1 = Nat ∪↑1 Type↑0;

`ExplicitLevelStruct = <↑1 :
  `carrier : Type↑0;
  `default : carrier;
>;

# Binding & referencing explicit universe level variables (using Wombat's ` and ``):
# Note: `Type↑u` lives in `Type↑(u+1)`, so a function quantifying over `Type↑u`
# lives at arrow level `=>>↑(u+1)`!
`explicitId = { Type↑``u`T * T`x =>>↑(u+1) T : x };
`explicitId0 : Nat = explicitId↑0(Nat, 7);
`explicitId1 : Type↑0 = explicitId↑1(Type↑0, Nat);

# Compound level expressions (`u+1`, `u ⊔ v`) and multi-level tuple `Category↑(1, 0)`:
# `Category↑(1, 0)` explicitly marks a locally small category (Ob : Type↑1, Hom : Type↑0)!
`LocallySmallTypeCat : Category↑(1, 0) = @< Category↑(1, 0) :
  Ob = Type↑0;
  Hom = { Type↑0`X * Type↑0`Y <=>>↑1 Type↑0 : X =>>↑0 Y };
  id = { Type↑0`T <=>>↑1 (T =>>↑0 T) : { T`x =>>↑0 T : x } };
  comp = { (``Y =>>↑0 ``Z)`g * (``X =>>↑0 Y)`f =>>↑0 (X =>>↑0 Z) :
    { X`x =>>↑0 Z : g(f x) }
  };
  assoc = $TBS;
  idLaw = $TBS;
>;

# ============================================================================
# 4. Paradox Rejection (Negative Test — Expected Universe Cycle Error)
# ============================================================================
# Under the old `Type : Type` bootstrap, Russell's paradox could be stated:
#
#   `Russell = Type // { Type`T =>> Prop : Not%(T :% T) };
#
# With mugen universes:
#   - `T :% T` forces `T : Type↑u` AND `T : Type↑(u+1)` with `u + 1 ≤ u`
#   - The constraint solver detects the strictly positive cycle `u < u`
#     and rejects the definition immediately at compile time!

%^export id, TypeCat, mixedTypes, LargeCategory, higherFn,
         smallForall, liftedUnion, ExplicitLevelStruct,
         explicitId, LocallySmallTypeCat
