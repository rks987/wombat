%/include ../wlib/wombat.wh
# examples/topos_and_classes.w -- Showcase of Wombat4's Topos + Type/Class/Structure design:
#   1. Small Topos E (`Type` and `Prop` = Ω with `⊤`, `⊥`, `Nat//[42]`, small rigid Structures).
#   2. Large Structures in `Class` (`SmallCategory`, `Monoid`) and locally small `Category` (`TypeCat`).
#   3. Floating conglomerates (`CAT`) handled silently by mugen under the hood.
#   4. Rare explicit size suffixes (`↑`, `^^`, `⁰¹`) on identifiers & operators when needed.
#   5. Paradox rejection (`Type : Type`, `Class : Class`, Russell's `T :% T`).

%^package wombat.examples.topos_and_classes
%^import wombat.spec.rigidity

# ============================================================================
# 1. Small Topos E -- What Ordinary Programmers Use (Zero Classes/Universes!)
# ============================================================================
# Small Structure (all fields in Type) -> lives directly in Type, automatically rigid!
`Complex = < :
  `re : Real;
  `im : Real;
>;
`i : Complex = @< Complex : re = 0; im = 1; >;

# Truth values live in Prop (subobject classifier Ω : Type):
`alwaysTrue : Prop = ⊤;
`alwaysFalse : Prop = ⊥;
`truthWitness : ⊤ = @⊤;

# Subobject / subset abbreviations (pullbacks of ⊤ : 1 -> Ω):
`Just42 = Nat // [42];
`Bit = Nat // [0, 1];
`answer : Just42 = 42;

# ============================================================================
# 2. Large World (`Class`) -- Kelly / Lawvere / Mac Lane Category Theory
# ============================================================================
# `Type` is a `Class` (the class of small types), NOT a `Type`!
`smallTypes : Class = Type;

# Polymorphic identity over small types (zero annotations needed):
`id = { Type``T * T`x =>> T : x };
`n0 : Nat = id(Nat, 42);

# `TypeCat` is the locally small category of small types and total functions:
#   Ob = Type : Class,  Hom(X, Y) = (X =>> Y) : Type!
`TypeCat : Category = @< Category :
  Ob = Type;
  Hom = { Ob`X * Ob`Y =>> Type : X =>> Y };
  id = { Ob`T =>> (T =>> T) : { T`x =>> T : x } };
  comp = { (``Y =>> ``Z)`g * (``X =>> Y)`f =>> (X =>> Z) : { X`x =>> Z : g(f x) } };
  assoc = $TBS;
  idLaw = $TBS;
>;

# ============================================================================
# 3. Floating Conglomerates Under the Hood (No NBG 2-Level Brick Wall!)
# ============================================================================
# Even a category whose objects are locally small Categories (`CAT`) floats
# automatically to the next size level (`Class↑+1`) with ZERO universe numbers!
`Functor (``C:Category, ``D:Category) = < :
  `mapOb : C.Ob =>> D.Ob;
  `mapHom : C.Hom(``A, ``B) =>> D.Hom(mapOb A, mapOb B);
  `presId : Prop;
  `presComp : Prop;
>;

`CAT_Ob : Class↑+1 = Category;

# ============================================================================
# 4. Rare Explicit Size Suffixes (For Higher Category Theory Only)
# ============================================================================
# Unicode `↑`, ASCII `^^`, and superscripts `⁰¹` all attach uniformly to
# ANY identifier or operator:
`c1_unicode : Class↑+1 = Class;
`c1_ascii   : Class^^+1 = Class;
`c1_super   : Class² = Class¹;

`ExplicitLargeStruct = <↑1 :
  `carrier : Type;
  `default : carrier;
>;

`explicitTypeEndo : (Type =>>↑1 Type) = { Type`T =>>↑1 Type : List(T) };

# Explicit multi-level tuple on locally small Category↑(1, 0) (Ob : Class=1, Hom : Type=0):
`ExplicitTypeCat : Category↑(1, 0) = TypeCat;

# ============================================================================
# 5. Paradox Rejection (Caught Automatically by src/wuniverse.py!)
# ============================================================================
# All three of the following are rejected with a UniverseCycleError trace:
#   `bad1 : Type = Type;                                           # Type : Type
#   `bad2 : Class = Class;                                         # Class : Class
#   `Russell = Type // { Type`T =>> Prop : Not%(T :% T) };         # Russell's paradox

%^export Complex, i, alwaysTrue, alwaysFalse, Just42, Bit, answer,
         smallTypes, id, n0, TypeCat, Functor, CAT_Ob,
         ExplicitLargeStruct, explicitTypeEndo, ExplicitTypeCat
