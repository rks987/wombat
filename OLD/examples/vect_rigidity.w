%/include ../wlib/wombat.wh
# examples/vect_rigidity.w -- The Vector Space / Stuff-Structure-Property showcase.
#
# Demonstrates the exact mathematical boundary from Appendix A of docs/techSpec.typ:
#   1. Abstract coordinate-free Vect(K) is a StructureType (interface).
#      Algorithms written against it are guaranteed basis-independent!
#   2. Unbased n-dimensional vector space Vect(K, 2) is CATEGORICAL (all models
#      are isomorphic) but NOT RIGID: it has non-trivial automorphisms in GL_2(K),
#      so it FAILS NewTypeData.Unique and CANNOT freely switch implementations.
#   3. Adding a distinguished basis (extra STRUCTURE in Baez's trichotomy) produces
#      CoordVect(K, n), which satisfies a universal property (free K-vector space
#      on Fin(n)), IS rigid, and cleanly supports Dense vs Sparse implementations!

%^package wombat.examples.vect_rigidity
%^import wombat.spec.nat

# --- Minimal Field interface (StructureType, non-categorical) ---
`Field = < :
  $base = `K : Type;
  `zero : K;
  `one : K;
  `add : K * K =>> K;
  `neg : K =>> K;
  `mul : K * K =>> K;
  `inv : (K // { : $ ≠% zero }) =>> K;
  `zeroNeqOne : Neq%(K)(zero, one);
  `fieldLaws : Prop; # ring + commutativity + inverse axioms (elided for brevity)
>;

# ============================================================================
# Part 1: Coordinate-free Vector Space (StructureType -- NO basis!)
# ============================================================================
`Vect (``F:Field) = < :
  $base = `V : Type;
  `vZero : V;
  `vAdd : V * V =>> V;
  `vNeg : V =>> V;
  `scale : F.K * V =>> V;
  `addAbelian : AbelianGroup; # carrier V, op vAdd, unit vZero, inv vNeg
  `scaleDistV : ∀%{ F.K`a * V`u * V`v =>> Prop :
    scale(a, vAdd(u, v)) =% vAdd(scale(a, u), scale(a, v))
  };
  `scaleDistK : ∀%{ F.K`a * F.K`b * V`v =>> Prop :
    scale(F.add(a, b), v) =% vAdd(scale(a, v), scale(b, v))
  };
  `scaleAssoc : ∀%{ F.K`a * F.K`b * V`v =>> Prop :
    scale(F.mul(a, b), v) =% scale(a, scale(b, v))
  };
  `scaleUnit : ∀%{ V`v =>> Prop : scale(F.one, v) =% v };
>;

`LinearMap (``F:Field, ``V1:Vect(F), ``V2:Vect(F)) = < :
  `fn : V1.V =>> V2.V;
  `presAdd : ∀%{ V1.V`u * V1.V`v =>> Prop : fn(V1.vAdd(u, v)) =% V2.vAdd(fn u, fn v) };
  `presScale : ∀%{ F.K`a * V1.V`u =>> Prop : fn(V1.scale(a, u)) =% V2.scale(a, fn u) };
>;

# Any pure function parameterized over `Vect(F)` is AUTOMATICALLY basis-independent!
# The compiler forbids writing `v[0]` because no basis exists in `Vect(F)`.
`linearComb2 = { Field`F * Vect(F)`W * F.K`a * W.V`u * F.K`b * W.V`v =>> W.V :
  W.vAdd(W.scale(a, u), W.scale(b, v))
};

# ============================================================================
# Part 2: Why unbased 2D vector space FAILS rigidity (non-trivial GL_2(K)!)
# ============================================================================
# Even if we restrict `Vect(F)` by the PROPERTY "has dimension 2" (a Prop:
# ∃%{ V * V : linearly independent and spanning }), there is NO unique iso
# between two models — indeed a single model (K * K) has a non-identity
# automorphism `swap2 : (x, y) -> (y, x)`!
`PairVect (``F:Field) : Vect(F) = @< Vect(F) :
  V = F.K * F.K;
  vZero = (F.zero, F.zero);
  vAdd = { (F.K`x1 * F.K`y1) * (F.K`x2 * F.K`y2) =>> (F.K * F.K) :
    (F.add(x1, x2), F.add(y1, y2))
  };
  vNeg = { (F.K`x * F.K`y) =>> (F.K * F.K) : (F.neg x, F.neg y) };
  scale = { F.K`a * (F.K`x * F.K`y) =>> (F.K * F.K) : (F.mul(a, x), F.mul(a, y)) };
  addAbelian = $TBS;
  scaleDistV = $TBS;
  scaleDistK = $TBS;
  scaleAssoc = $TBS;
  scaleUnit = $TBS;
>;

`idAuto2 (``F:Field) : LinearMap(F, PairVect F, PairVect F) = @< LinearMap(F, PairVect F, PairVect F) :
  fn = { (F.K`x * F.K`y) =>> (F.K * F.K) : (x, y) };
  presAdd = $TBS;
  presScale = $TBS;
>;

`swapAuto2 (``F:Field) : LinearMap(F, PairVect F, PairVect F) = @< LinearMap(F, PairVect F, PairVect F) :
  fn = { (F.K`x * F.K`y) =>> (F.K * F.K) : (y, x) };
  presAdd = $TBS;
  presScale = $TBS;
>;

# Theorem: swapAuto2 is a linear isomorphism DISTINCT from idAuto2
# (witnessed on (1, 0), since 1 ≠ 0 in any Field).
# Therefore unbased 2D Vect CANNOT satisfy NewTypeData.Unique!
`unbasedVectNotRigid = { Field`F =>> Neq%(LinearMap(F, PairVect F, PairVect F))(swapAuto2 F, idAuto2 F) :
  # Evaluating both on (F.one, F.zero) gives (F.zero, F.one) vs (F.one, F.zero),
  # contradicting F.zeroNeqOne.
  $TBS
};

# ============================================================================
# Part 3: Rigidifying by adding a BASIS (extra STRUCTURE -> universal property!)
# ============================================================================
# CoordVectSpec(F, n) adds a distinguished basis `basis : Fin(n) =>> V` plus
# the universal property of the free F-vector space on Fin(n):
#   every function `Fin(n) =>> W.V` extends UNIQUELY to a LinearMap `V -> W`.
# By initialUniqueIso, ANY two models of CoordVectSpec(F, n) are UNIQUELY isomorphic!
`CoordVectSpec (``F:Field, ``n:Nat) = { Type`Impl =>> StructureType : < Vect(F) :
  V = Impl;
  `basis : Fin(n) =>> V;

  # Universal property of the free vector space on Fin(n):
  `extendUnique : ∀%{ Vect(F)`W * (Fin(n) =>> W.V)`onBasis =>> Prop :
    ∃!%{ LinearMap(F, $self, W)`lm =>> Prop :
      ∀%{ Fin(n)`i =>> Prop : lm.fn(basis i) =% onBasis(i) }
    }
  };
> };

`coordVectUniqueIso (``F:Field, ``n:Nat) : ∀%{
    CoordVectSpec(F, n)(``V1)`c1 * CoordVectSpec(F, n)(``V2)`c2 =>> Prop :
  ∃!%{ StructureIsomorphism(c1, c2)`i =>> Prop : i =% i }
} = $TBS; # immediate from extendUnique (exact same proof pattern as initialUniqueIso!)

# Now CoordVect(F, n) IS a valid rigid NewType with freely swappable implementations!
`CoordVect (``F:Field, ``n:Nat) = NewType @< NewTypeData :
  Spec = CoordVectSpec(F, n);
  Unique = coordVectUniqueIso(F, n);
>;

# --- Implementation A: Dense array (Fin(n) =>> F.K) ---
foreach F:Field, n:Nat do
  `DenseRep = Fin(n) =>> F.K;
  `DenseCoordVect : CoordVectSpec(F, n)(DenseRep) = @< CoordVectSpec(F, n)(DenseRep) :
    V = DenseRep;
    vZero = { Fin(n) _ =>> F.K : F.zero };
    vAdd = { DenseRep`u * DenseRep`v =>> DenseRep :
      { Fin(n)`i =>> F.K : F.add(u i, v i) }
    };
    vNeg = { DenseRep`u =>> DenseRep : { Fin(n)`i =>> F.K : F.neg(u i) } };
    scale = { F.K`a * DenseRep`u =>> DenseRep : { Fin(n)`i =>> F.K : F.mul(a, u i) } };
    basis = { Fin(n)`i =>> DenseRep :
      { Fin(n)`j =>> F.K : (i, j) | ({ : i = j ; F.one } ~ { : F.zero }) }
    };
    addAbelian = $TBS;
    scaleDistV = $TBS;
    scaleDistK = $TBS;
    scaleAssoc = $TBS;
    scaleUnit = $TBS;
    extendUnique = $TBS;
  >;

  CoordVect(F, n) implementedBy DenseCoordVect;

  # --- Implementation B: Sparse representation (finite map of non-zero entries) ---
  # Represented as a quotient of lists of (Fin(n), F.K) pairs modulo sum-of-entries,
  # or a sorted association list of non-zero coordinates.
  `SparseEntry = Fin(n) * (F.K // { : $ ≠% F.zero });
  `SparseRep = Set(SparseEntry); # quotient/functional invariant elided for brevity
  `SparseCoordVect : CoordVectSpec(F, n)(SparseRep) = $TBS;

  # Because CoordVect(F, n) IS rigid (basis is fixed!), Dense and Sparse can be
  # swapped freely by pragmas, compiler specialization, or runtime sparsity heuristics!
  CoordVect(F, n) implementedBy SparseCoordVect;
od;

%^export Field, Vect, LinearMap, linearComb2, PairVect, swapAuto2,
         unbasedVectNotRigid, CoordVectSpec, CoordVect
