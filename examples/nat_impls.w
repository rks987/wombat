%/include ../wlib/wombat.wh
# examples/nat_impls.w -- Multiple implementations of Dedekind's Nat,
# fast 🕱-discharged overrides, and a verified fast converter.

%^package wombat.examples.nat_impls
%^import wombat.spec.nat

# Implementation 1: Unary Peano representation
`UnaryRep = DisjointUnion(.z -> Unit, .s -> UnaryRep);

`unaryZero : UnaryRep = UnaryRep.z(unit);
`unarySucc : UnaryRep <=>> UnaryRep = { UnaryRep`u <=>> UnaryRep`v :
  v = UnaryRep.s(u);
  u = v | { : $ = UnaryRep.s(`inner) ; inner };
};

`NatUnary : NatSpec = @< NatSpec :
  Nat = UnaryRep;
  zero = unaryZero;
  succ = unarySucc;
  succNotZero = $TBS;
  induct = $TBS;
>;

Nat implementedBy NatUnary;

# Implementation 2: Canonical Binary representation (LSB-first, no trailing 0s)
`PosBin = DisjointUnion(
  .one  -> Unit,
  .x2   -> PosBin,
  .x2p1 -> PosBin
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

`NatBinary : NatSpec = @< NatSpec :
  Nat = BinRep;
  zero = binZero;
  succ = binSucc;
  succNotZero = $TBS;
  induct = $TBS;
>;

# No conflict with NatUnary: Mod(NatSpec) is contractible!
Nat implementedBy NatBinary;

# Fast O(log n) addition override on NatBinary (evil 🕱 discharged by proof)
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

`binAddFast : BinRep * BinRep 🕱=>> BinRep = { BinRep`a * BinRep`b 🕱=>> BinRep :
  (a, b) | (
    { : $ = (BinRep.zero(unit), `y) ; y }
  + { : $ = (`x, BinRep.zero(unit)) ; x }
  + { : $ = (BinRep.pos(`p), BinRep.pos(`q)) ; BinRep.pos(posAdd(p, q)) }
  )
};

binAddFast fastOverride Nat.addNat by $TBS;

# Verified fast converter BinRep -> UnaryRep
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
  presSucc = $TBS;
>;

binToUnary fastConvert (NatBinary, NatUnary) by binToUnaryHom;

`sumFast : Nat * Nat =>> Nat = { Nat`a * Nat`b =>> Nat :
  {% useImpl NatBinary %}
  a + b
};

`smallAdd : Nat64 * Nat64 =>> Nat = { Nat64`a * Nat64`b =>> Nat :
  a + b
};

%^export NatUnary, NatBinary, binAddFast, binToUnary, sumFast, smallAdd
