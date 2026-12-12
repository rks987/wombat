%/include ../wlib/wombat.wh
# examples/complex_impls.w -- Complex numbers in TWO ways:
#   Part 1: Directly as a small Structure `< : `re : Real; `im : Real; >`
#           (a finite limit in the topos -> automatically a rigid Type, zero ceremony!).
#   Part 2: As an abstract rigid NewType `ComplexNum` with TWO swappable
#           implementations (Cartesian vs Polar quotient), showing why naming `i`
#           breaks the complex-conjugation automorphism (`i ↦ -i`).

%^package wombat.examples.complex_impls

# ============================================================================
# Part 1: Direct Small Structure (Finite Limit -> Automatically Rigid!)
# ============================================================================
`Complex = < :
  `re : Real;
  `im : Real;
>;

`i : Complex = @< Complex : re = 0; im = 1; >;
`zeroC : Complex = @< Complex : re = 0; im = 0; >;
`oneC  : Complex = @< Complex : re = 1; im = 0; >;

`addC : Complex * Complex =>> Complex = { Complex`z * Complex`w =>> Complex :
  @< Complex : re = z.re + w.re; im = z.im + w.im; >
};

`mulC : Complex * Complex =>> Complex = { Complex`z * Complex`w =>> Complex :
  @< Complex :
    re = (z.re × w.re) - (z.im × w.im);
    im = (z.re × w.im) + (z.im × w.re);
  >
};

# ============================================================================
# Part 2: Abstract Multi-Implementation NewType (Cartesian vs Polar)
# ============================================================================
# Notice: R[x]/(x^2+1) WITHOUT naming `i` has automorphism group Z/2Z (conjugation),
# so it would FAIL rigidity! Including the distinguished `i` breaks the symmetry
# and makes Mod(ComplexSpec) contractible (`Unique%(StructureIso(c1, c2))`).
`ComplexSpec = < :
  $base = `C : Type;
  `embedReal : Real <=>> C;
  `i : C;
  `add : C * C =>> C;
  `mul : C * C =>> C;
  `iSquared : mul(i, i) =% embedReal(0 - 1);
  `decompUnique : ∀%{ C`z =>> Prop :
    ∃!%{ Real`a * Real`b =>> Prop : z =% add(embedReal a, mul(embedReal b, i)) }
  };
>;

`complexSpecUniqueIso : ∀%{ ComplexSpec`c1 * ComplexSpec`c2 =>> Prop :
  Unique%(StructureIso(c1, c2))
} = $TBS;

`ComplexNum = NewType @< NewTypeData :
  Spec = ComplexSpec;
  Unique = complexSpecUniqueIso;
>;

# Implementation 1: Cartesian (optimal for O(1) addition & subtraction)
`CartesianComplex : ComplexSpec = @< ComplexSpec :
  C = Complex;
  embedReal = { Real`r <=>> Complex`z :
    z = @< Complex : re = r; im = 0; >;
    r = z | { : $.im = 0 ; $.re };
  };
  i = i;
  add = addC;
  mul = mulC;
  iSquared = $TBS;
  decompUnique = $TBS;
>;

ComplexNum implementedBy CartesianComplex;

# Implementation 2: Polar quotient (r >= 0, angle theta) -- optimal for O(1) mul/pow!
`NonNegReal = Real // { : $ >=% 0 };
`PolarRaw = < : `r : NonNegReal; `theta : Real; >;
`PolarEquiv : Equivalence(PolarRaw) = @< Equivalence(PolarRaw) :
  # Two polar pairs denote the same complex number iff both have r = 0,
  # or same r > 0 and angles differ by an integer multiple of 2*pi.
  Rel% = $TBS;
  refl% = $TBS;
  sym% = $TBS;
  trans% = $TBS;
>;

ComplexNum implementedBy (PolarRaw, PolarEquiv, $TBS);

# Because ComplexSpec is rigid (distinguished `i` kills conjugation!), the compiler
# or runtime can freely switch between CartesianComplex (for sums) and PolarRaw
# (for products / powers / FFT rotations)!

%^export Complex, i, zeroC, oneC, addC, mulC,
         ComplexSpec, ComplexNum, CartesianComplex, PolarRaw
