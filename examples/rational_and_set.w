%/include ../wlib/wombat.wh
# examples/rational_and_set.w -- Quotient implementations (Rational) and
# unordered containers (Set(X)), showing:
#   1. Rational implemented both as canonical reduced pairs (gcd = 1) and as a
#      QuotientType of unnormalized pairs (Int * PosNat) modulo cross-multiplication.
#   2. Set(X) (free join-semilattice) implemented as SortedListSet vs HashSet, and
#      why order-leaking operations (toList) must require a TotalOrder(X) or 🕱.

%^package wombat.examples.rational_and_set
%^import wombat.spec.nat
%^import wombat.spec.list

# ============================================================================
# Part 1: Rational -- Reduced Pair vs Quotient Model
# ============================================================================
# Assume Int is available as the rigid NewType for integers (initial ring)
`Int = $builtin.Int : Type;
`NonZeroInt = Int // { : $ ≠% 0 };

# Rigid specification: field of fractions of Int (universal property:
# any ring homomorphism Int -> F sending NonZeroInt into units of F
# factors uniquely through Rational).
`RationalSpec = { Type`Impl =>> StructureType : < :
  `Rat = Impl;
  `embedInt : Int <=>> Rat;
  `divInt : Int * NonZeroInt =>> Rat;
  `add : Rat * Rat =>> Rat;
  `mul : Rat * Rat =>> Rat;
  `crossEq : ∀%{ Int`a * NonZeroInt`b * Int`c * NonZeroInt`d =>> Prop :
    (divInt(a, b) =% divInt(c, d)) Iff% ((a × d) =% (c × b))
  };
  `universalFrac : Prop; # universal property of localization of Int at NonZeroInt
> };

`Rational = NewType @< NewTypeData :
  Spec = RationalSpec;
  Unique = $TBS; # direct corollary of universal property of localization
>;

# Implementation 1: Unnormalized quotient model (lazy reduction -- O(1) mul/div!)
`UnNormRat = < :
  `num : Int;
  `den : NonZeroInt;
>;

`UnNormEquiv : Equivalence(UnNormRat) = @< Equivalence(UnNormRat) :
  Rel% = { UnNormRat`x * UnNormRat`y <=>> Prop : (x.num × y.den) =% (y.num × x.den) };
  refl% = $TBS;
  sym% = $TBS;
  trans% = $TBS;
>;

# Quotient model: any operation on UnNormRat MUST respect UnNormEquiv!
# (e.g., exposing raw `x.num` without dividing by gcd is rejected as evil 🕱,
# because (1, 2) and (2, 4) are equivalent in UnNormEquiv!)
Rational implementedBy (
  UnNormRat,
  UnNormEquiv,
  { UnNormRat`u =>> Rational : Rational.divInt(u.num, u.den) }
);

# Implementation 2: Canonical reduced pair (den > 0 and gcd(|num|, den) = 1)
# Optimal for O(1) structural equality and bounded numerator/denominator growth!
`gcd : Int * PosNat =>> PosNat = $TBS;
`ReducedRat = < :
  `num : Int;
  `den : PosNat;
  `coprime : gcd(num, den) =% Nat.succ(Nat.zero);
>;

`ReducedRatModel : RationalSpec(ReducedRat) = @< RationalSpec(ReducedRat) :
  Rat = ReducedRat;
  embedInt = $TBS;
  divInt = $TBS;
  add = $TBS;
  mul = $TBS;
  crossEq = $TBS;
  universalFrac = $TBS;
>;

Rational implementedBy ReducedRatModel;

# ============================================================================
# Part 2: Finite Set(X) -- Free Join-Semilattice & Order-Independence
# ============================================================================
`FinSetSpec (``X:Type) = { Type`Impl =>> StructureType : < :
  `FSet = Impl;
  `empty : FSet;
  `singleton : X <=>> FSet;
  `union : FSet * FSet =>> FSet;
  `unionAssoc : ∀%{ FSet`a * FSet`b * FSet`c =>> Prop :
    union(a, union(b, c)) =% union(union(a, b), c)
  };
  `unionComm : ∀%{ FSet`a * FSet`b =>> Prop : union(a, b) =% union(b, a) };
  `unionIdem : ∀%{ FSet`a =>> Prop : union(a, a) =% a };
  `unionUnit : ∀%{ FSet`a =>> Prop : union(a, empty) =% a };

  # Universal property: free join-semilattice on X -> rigid (unique iso)!
  `foldSemilatticeUnique : Prop;
> };

`FinSet : Type <=>> Type = { Type`X <=>> Type :
  NewType @< NewTypeData :
    Spec = FinSetSpec(X);
    Unique = $TBS;
  >
};

# --- Why arbitrary `toList : FinSet(X) =>> List(X)` CANNOT be pure! ---
# Suppose FinSet(X) is implemented by both:
#   - HashSet(X)       (iteration order depends on hash seed / bucket count)
#   - BalancedTree(X)  (iteration order depends on element order)
# A pure function `toList : FinSet(X) =>> List(X)` without a TotalOrder(X) would
# violate representation independence (HashSet and BalancedTree would return
# different lists for the same FinSet!).
#
# Wombat offers two clean, sound ways to serialize a FinSet(X):
#   (1) Pure & deterministic: require a TotalOrder(X) parameter (always sorted!).
`toSortedList = { TotalOrder`ord * FinSet(ord.T)`s =>> List(ord.T) :
  # Defined purely via foldSemilatticeUnique into sorted duplicate-free lists
  $TBS
};

#   (2) Impure Action or evil 🕱: explicitly acknowledge representation/order choice
#       (or use `.pickOne` in proofs, which stays abstract without leaking order!).
`toArbitraryListAction : FinSet(``X) ~>> List(X) = $TBS;

%^export RationalSpec, Rational, UnNormRat, ReducedRat,
         FinSetSpec, FinSet, toSortedList, toArbitraryListAction
