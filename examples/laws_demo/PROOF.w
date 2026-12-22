%/include ../../wlib/wombat.wh
%/include LAWS.wh
# examples/laws_demo/PROOF.w -- Complete Zero-Hole Proofs Discharging LAWS.wh
#
# Verified end-to-end by:
#   ./build/wombat_c verify-laws wlib examples/laws_demo

# Defining equations of Nat.addNat (from wombat.spec.nat)
`addZeroLeft : ∀%{ Nat`n =>> Prop : add(zero, n) =% n } =
  toForAll% { Nat`n =>> (add(zero, n) =% n) :
    {% apply Nat.addNat %}
    @(add(zero, n) =% n)
  };

`addSuccLeft : ∀%{ Nat`k * Nat`n =>> Prop : add(succ k, n) =% succ(add(k, n)) } =
  toForAll% { Nat`k * Nat`n =>> (add(succ k, n) =% succ(add(k, n))) :
    {% apply Nat.addNat %}
    @(add(succ k, n) =% succ(add(k, n)))
  };

# Discharges AddZeroRight% from LAWS.wh (zero $TBS holes)
`proofAddZeroRight : AddZeroRight% = (
  `P = { Nat`n =>> Prop : add(n, zero) =% n };
  `base : P(zero) = addZeroLeft.at(zero);
  `step = toForAll% { Nat`k =>> (P(k) Implies% P(succ k)) :
    toImplies% { P(k)`ih =>> P(succ k) :
      addSuccLeft.at(k, zero).trans(ih.bothSides(succ))
    }
  };
  Nat.induct.at(P).given(base and% step)
);

# Discharges AddAssoc% from LAWS.wh (zero $TBS holes)
`proofAddAssoc : AddAssoc% = (
  `P = { Nat`x =>> Prop :
    ∀%{ Nat`y * Nat`z =>> Prop : add(x, add(y, z)) =% add(add(x, y), z) }
  };

  `base : P(zero) = toForAll% { Nat`y * Nat`z =>> (add(zero, add(y, z)) =% add(add(zero, y), z)) :
    `lhs : add(zero, add(y, z)) =% add(y, z) = addZeroLeft.at(add(y, z));
    `rhs : add(add(zero, y), z) =% add(y, z) =
      addZeroLeft.at(y).bothSides({ Nat`u =>> Nat : add(u, z) });
    lhs.trans(rhs.sym)
  };

  `step = toForAll% { Nat`k =>> (P(k) Implies% P(succ k)) :
    toImplies% { P(k)`ih =>> P(succ k) :
      toForAll% { Nat`y * Nat`z =>> (add(succ k, add(y, z)) =% add(add(succ k, y), z)) :
        `s1 : add(succ k, add(y, z)) =% succ(add(k, add(y, z))) =
          addSuccLeft.at(k, add(y, z));
        `s2 : succ(add(k, add(y, z))) =% succ(add(add(k, y), z)) =
          ih.at(y, z).bothSides(succ);
        `s3 : succ(add(add(k, y), z)) =% add(succ(add(k, y)), z) =
          addSuccLeft.at(add(k, y), z).sym;
        `s4 : add(succ(add(k, y)), z) =% add(add(succ k, y), z) =
          addSuccLeft.at(k, y).sym.bothSides({ Nat`u =>> Nat : add(u, z) });
        s1.trans(s2).trans(s3).trans(s4)
      }
    }
  };

  `ind = Nat.induct.at(P).given(base and% step);
  toForAll% { Nat`x * Nat`y * Nat`z =>> (add(x, add(y, z)) =% add(add(x, y), z)) :
    ind.at(x).at(y, z)
  }
);

# CounterSafe% and CounterLive% from LAWS.wh are discharged by Mini-TLC!
unit
