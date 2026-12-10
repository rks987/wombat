%/include ../wlib/wombat.wh
# examples/nat_impls.w -- Multiple implementations of Nat, fast 🕱-discharged
# overrides, and a verified fast converter (separately compiled against wombat.spec.nat).

%^package wombat.examples.nat_impls
%^import wombat.spec.nat

# ============================================================================
# Implementation 1: Unary Peano representation (List of Units / inductive tag)
# ============================================================================
`UnaryRep = DisjointUnion(.z -> Unit, .s -> UnaryRep);

`unaryZero : UnaryRep = UnaryRep.z(unit);
`unarySucc : UnaryRep <=>> UnaryRep = { UnaryRep`u <=>> UnaryRep`v :
  v = UnaryRep.s(u);
  u = v | { : $ = UnaryRep.s(`inner) ; inner };
};

`NatUnary : NatSpec(UnaryRep) = @< NatSpec(UnaryRep) :
  Nat = UnaryRep;
  zero = unaryZero;
  succ = unarySucc;
  succNotZero = $TBS; # disjoint union tags .s and .z are distinct
  foldUnique = $TBS;  # universal recursor on UnaryRep
  induct = $TBS;      # structural induction on UnaryRep
>;

Nat implementedBy NatUnary;

# ============================================================================
# Implementation 2: Canonical Binary representation (LSB-first, no trailing 0s)
#   BZero       = 0
#   BEven(p)    = 2 * p         (for p > 0, represented via PosBin)
#   BOdd(n)     = 2 * n + 1
# Canonical encoding ensures 1-to-1 bijection with Nat (no duplicate zeros).
# ============================================================================
`PosBin = DisjointUnion(
  .one -> Unit,      # 1
  .x2  -> PosBin,    # 2 * p       (p >= 1)
  .x2p1 -> PosBin    # 2 * p + 1   (p >= 1)
);
`BinRep = DisjointUnion(.zero -> Unit, .pos -> PosBin);

`posSucc : PosBin =>> PosBin = { PosBin`p =>> PosBin :
  p | (
    { : $ = PosBin.one(unit) ; PosBin.x2(PosBin.one(unit)) }
  + { : $ = PosBin.x2(`q)    ; PosBin.x2p1(q) }
  + { : $ = PosBin.x2p1(`q)  ; PosBin.x2(posSucc q) }
  )
};

`posPred : PosBin => BinRep = { PosBin`p => BinRep :
  p | (
    { : $ = PosBin.one(unit) ; BinRep.zero(unit) }
  + { : $ = PosBin.x2p1(`q)  ; BinRep.pos(PosBin.x2 q) }
  + { : $ = PosBin.x2(`q)    ;
      posPred(q) | (
        { : $ = BinRep.zero(unit) ; BinRep.pos(PosBin.one(unit)) }
      + { : $ = BinRep.pos(`r)    ; BinRep.pos(PosBin.x2p1 r) }
      )
    }
  )
};

`binZero : BinRep = BinRep.zero(unit);
`binSucc : BinRep <=>> BinRep = { BinRep`b <=>> BinRep`c :
  c = b | (
    { : $ = BinRep.zero(unit) ; BinRep.pos(PosBin.one(unit)) }
  + { : $ = BinRep.pos(`p)    ; BinRep.pos(posSucc p) }
  );
  b = c | { : $ = BinRep.pos(`p) ; posPred(p) };
};

`NatBinary : NatSpec(BinRep) = @< NatSpec(BinRep) :
  Nat = BinRep;
  zero = binZero;
  succ = binSucc;
  succNotZero = $TBS; # binSucc always produces BinRep.pos(_)
  foldUnique = $TBS;  # universal recursor on BinRep
  induct = $TBS;      # strong induction on bit-length of BinRep
>;

# No conflict with NatUnary: NatSpec is rigid (NewTypeData.Unique)!
Nat implementedBy NatBinary;

# ============================================================================
# Fast O(log n) addition override on NatBinary (evil 🕱 discharged by proof)
# ============================================================================
`posAdd : PosBin * PosBin =>> PosBin = { PosBin`a * PosBin`b =>> PosBin :
  (a, b) | (
    { : $ = (PosBin.one(unit), `q)        ; posSucc q }
  + { : $ = (`p, PosBin.one(unit))        ; posSucc p }
  + { : $ = (PosBin.x2(`p), PosBin.x2(`q))     ; PosBin.x2(posAdd(p, q)) }
  + { : $ = (PosBin.x2(`p), PosBin.x2p1(`q))   ; PosBin.x2p1(posAdd(p, q)) }
  + { : $ = (PosBin.x2p1(`p), PosBin.x2(`q))   ; PosBin.x2p1(posAdd(p, q)) }
  + { : $ = (PosBin.x2p1(`p), PosBin.x2p1(`q)) ; PosBin.x2(posSucc(posAdd(p, q))) }
  )
};

# Marked 🕱=>> because it peeks under Nat's abstraction at BinRep directly
`binAddFast : BinRep * BinRep 🕱=>> BinRep = { BinRep`a * BinRep`b 🕱=>> BinRep :
  (a, b) | (
    { : $ = (BinRep.zero(unit), `y) ; y }
  + { : $ = (`x, BinRep.zero(unit)) ; x }
  + { : $ = (BinRep.pos(`p), BinRep.pos(`q)) ; BinRep.pos(posAdd(p, q)) }
  )
};

# Discharging evilness: prove binAddFast agrees with Nat.addNat across the canonical iso
binAddFast fastOverride Nat.addNat by $TBS;

# ============================================================================
# Verified fast converter BinRep -> UnaryRep
# Because NatSpec is rigid, proving `binToUnary` is a NatHom automatically proves
# it equals the unique canonical isomorphism from NatBinary to NatUnary!
# ============================================================================
`unaryDouble : UnaryRep =>> UnaryRep = { UnaryRep`u =>> UnaryRep :
  u | (
    { : $ = UnaryRep.z(unit) ; UnaryRep.z(unit) }
  + { : $ = UnaryRep.s(`k)   ; UnaryRep.s(UnaryRep.s(unaryDouble k)) }
  )
};

`posToUnary : PosBin =>> UnaryRep = { PosBin`p =>> UnaryRep :
  p | (
    { : $ = PosBin.one(unit) ; UnaryRep.s(UnaryRep.z(unit)) }
  + { : $ = PosBin.x2(`q)    ; unaryDouble(posToUnary q) }
  + { : $ = PosBin.x2p1(`q)  ; UnaryRep.s(unaryDouble(posToUnary q)) }
  )
};

`binToUnary : BinRep =>> UnaryRep = { BinRep`b =>> UnaryRep :
  b | (
    { : $ = BinRep.zero(unit) ; UnaryRep.z(unit) }
  + { : $ = BinRep.pos(`p)    ; posToUnary p }
  )
};

`binToUnaryHom : NatHom(NatBinary, NatUnary) = @< NatHom(NatBinary, NatUnary) :
  fn = binToUnary;
  presZero = @(binToUnary(binZero) =% unaryZero);
  presSucc = $TBS; # induction on PosBin
>;

binToUnary fastConvert (NatBinary, NatUnary) by binToUnaryHom;

# ============================================================================
# Pragma-guided usage & subset lowering
# ============================================================================
`sumFast : Nat * Nat =>> Nat = { Nat`a * Nat`b =>> Nat :
  {% useImpl NatBinary %}
  a + b
};

# Values narrowed to Nat64 lower directly to unboxed 64-bit machine words
`smallAdd : Nat64 * Nat64 =>> Nat = { Nat64`a * Nat64`b =>> Nat :
  a + b
};

%^export NatUnary, NatBinary, binAddFast, binToUnary, sumFast, smallAdd
