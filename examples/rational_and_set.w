%/include ../wlib/wombat.wh
# examples/rational_and_set.w -- Quotient models (effective equivalence relations
# in a topos) for Rational, and order-independence for FinSet(X).

%^package wombat.examples.rational_and_set
%^import wombat.spec.nat
%^import wombat.spec.list

`NonZeroInt = Int // { : $ ≠% 0 };

`RationalSpec = < :
  $base = `Rat : Type;
  `embedInt : Int <=>> Rat;
  `divInt : Int * NonZeroInt =>> Rat;
  `add : Rat * Rat =>> Rat;
  `mul : Rat * Rat =>> Rat;
  `crossEq : ∀%{ Int`a * NonZeroInt`b * Int`c * NonZeroInt`d =>> Prop :
    (divInt(a, b) =% divInt(c, d)) Iff% ((a × d) =% (c × b))
  };
  `universalFrac : Prop;
>;

`Rational = NewType @< NewTypeData :
  Spec = RationalSpec;
  Unique = $TBS;
>;

# Implementation 1: Unnormalized quotient model (effective equivalence relation!)
`UnNormRat = < :
  `num : Int;
  `den : NonZeroInt;
>;

`UnNormEquiv : Equivalence(UnNormRat) = @< Equivalence(UnNormRat) :
  Rel% = { UnNormRat`x * UnNormRat`y =>> Prop : (x.num × y.den) =% (y.num × x.den) };
  refl% = $TBS;
  sym% = $TBS;
  trans% = $TBS;
>;

Rational implementedBy (
  UnNormRat,
  UnNormEquiv,
  { UnNormRat`u =>> Rational : Rational.divInt(u.num, u.den) }
);

# Implementation 2: Canonical reduced pair (small Structure in Type!)
`gcd : Int * PosNat =>> PosNat = $TBS;
`ReducedRat = < :
  `num : Int;
  `den : PosNat;
  `coprime : gcd(num, den) =% Nat.succ(Nat.zero);
>;

`ReducedRatModel : RationalSpec = @< RationalSpec :
  Rat = ReducedRat;
  embedInt = $TBS;
  divInt = $TBS;
  add = $TBS;
  mul = $TBS;
  crossEq = $TBS;
  universalFrac = $TBS;
>;

Rational implementedBy ReducedRatModel;

# Finite Set(X) -- free join-semilattice & order-independence
`FinSetSpec (``X:Type) = < :
  $base = `FSet : Type;
  `empty : FSet;
  `singleton : X <=>> FSet;
  `union : FSet * FSet =>> FSet;
  `unionAssoc : ∀%{ FSet`a * FSet`b * FSet`c =>> Prop :
    union(a, union(b, c)) =% union(union(a, b), c)
  };
  `unionComm : ∀%{ FSet`a * FSet`b =>> Prop : union(a, b) =% union(b, a) };
  `unionIdem : ∀%{ FSet`a =>> Prop : union(a, a) =% a };
  `unionUnit : ∀%{ FSet`a =>> Prop : union(a, empty) =% a };
  `foldSemilatticeUnique : Prop;
>;

`FinSet : Type <=>> Type = { Type`X <=>> Type :
  NewType @< NewTypeData :
    Spec = FinSetSpec(X);
    Unique = $TBS;
  >
};

# Pure serialization requires TotalOrder(X); arbitrary order must be an Action (or 🕱)
`toSortedList = { TotalOrder`ord * FinSet(ord.T)`s =>> List(ord.T) : $TBS };
`toArbitraryListAction : FinSet(``X) ~>> List(X) = $TBS;

%^export RationalSpec, Rational, UnNormRat, ReducedRat,
         FinSetSpec, FinSet, toSortedList, toArbitraryListAction
