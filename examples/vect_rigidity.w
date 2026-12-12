%/include ../wlib/wombat.wh
# examples/vect_rigidity.w -- The Vector Space / Stuff-Structure-Property showcase.
#   1. Coordinate-free `Vect(F)` is a large Structure (basis-free by parametricity!).
#   2. Unbased 2D vector space has non-trivial automorphism `swapAuto2 ≠ idAuto2`
#      in GL_2(F) -> Mod is NOT contractible -> CANNOT freely switch implementations.
#   3. Adding a distinguished basis (`CoordVectSpec(F, n)`) makes Mod contractible
#      (`Unique%(StructureIso(c1, c2))`) -> valid rigid NewType with Dense vs Sparse!

%^package wombat.examples.vect_rigidity
%^import wombat.spec.nat

`Field = < :
  $base = `K : Type;
  `zero : K;
  `one : K;
  `add : K * K =>> K;
  `neg : K =>> K;
  `mul : K * K =>> K;
  `inv : (K // { : $ ≠% zero }) =>> K;
  `zeroNeqOne : Neq%(K)(zero, one);
  `fieldLaws : Prop;
>;

# Coordinate-free Vector Space (large Structure in Class -- NO basis!)
`Vect (``F:Field) = < :
  $base = `V : Type;
  `vZero : V;
  `vAdd : V * V =>> V;
  `vNeg : V =>> V;
  `scale : F.K * V =>> V;
  `addAbelian : AbelianGroup;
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

# Basis-independent by construction (no coordinate access exists on `Vect(F)`!)
`linearComb2 = { Field`F * Vect(F)`W * F.K`a * W.V`u * F.K`b * W.V`v =>> W.V :
  W.vAdd(W.scale(a, u), W.scale(b, v))
};

# Why unbased 2D vector space FAILS contractibility (swapAuto2 ≠ idAuto2 in GL_2)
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

`unbasedVectNotRigid = { Field`F =>> Neq%(LinearMap(F, PairVect F, PairVect F))(swapAuto2 F, idAuto2 F) :
  $TBS
};

# Rigidifying by adding a BASIS (extra STRUCTURE -> free F-vector space on Fin(n))
`CoordVectSpec (``F:Field, ``n:Nat) = < Vect(F) :
  `basis : Fin(n) =>> V;
  `extendUnique : ∀%{ Vect(F)`W * (Fin(n) =>> W.V)`onBasis =>> Prop :
    ∃!%{ LinearMap(F, $self, W)`lm =>> Prop :
      ∀%{ Fin(n)`i =>> Prop : lm.fn(basis i) =% onBasis(i) }
    }
  };
>;

`coordVectUniqueIso (``F:Field, ``n:Nat) : ∀%{
    CoordVectSpec(F, n)`c1 * CoordVectSpec(F, n)`c2 =>> Prop :
  Unique%(StructureIso(c1, c2))
} = $TBS;

`CoordVect (``F:Field, ``n:Nat) = NewType @< NewTypeData :
  Spec = CoordVectSpec(F, n);
  Unique = coordVectUniqueIso(F, n);
>;

foreach F:Field, n:Nat do
  `DenseRep = Fin(n) =>> F.K;
  `DenseCoordVect : CoordVectSpec(F, n) = @< CoordVectSpec(F, n) :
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

  `SparseEntry = Fin(n) * (F.K // { : $ ≠% F.zero });
  `SparseRep = Set(SparseEntry);
  `SparseCoordVect : CoordVectSpec(F, n) = $TBS;

  CoordVect(F, n) implementedBy SparseCoordVect;
od;

%^export Field, Vect, LinearMap, linearComb2, PairVect, swapAuto2,
         unbasedVectNotRigid, CoordVectSpec, CoordVect
