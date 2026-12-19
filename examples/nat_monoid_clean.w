%/include ../wlib/wombat.wh
# examples/nat_monoid_clean.w -- Clean canonical Wombat4 proof that
# (Nat, addNat, zero) forms a Monoid, compiled solely against the specification
# interface `wombat.spec.nat` (completely independent of whether Nat is backed
# by NatUnary, NatBinary, or machine-word limbs!).

%^package wombat.examples.nat_monoid_clean
%^import wombat.spec.nat

`zero = Nat.zero;
`succ = Nat.succ;
`add  = Nat.addNat;

# Fundamental defining equations of Nat.addNat (from wombat.spec.nat)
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

# Lemma 1: Right identity -- ∀ n, add(n, zero) =% n
`addZeroRight : ∀%{ Nat`n =>> Prop : add(n, zero) =% n } = (
  `P = { Nat`n =>> Prop : add(n, zero) =% n };
  `base : P(zero) = addZeroLeft.at(zero);
  `step = toForAll% { Nat`k =>> (P(k) Implies% P(succ k)) :
    toImplies% { P(k)`ih =>> P(succ k) :
      addSuccLeft.at(k, zero).trans(ih.bothSides(succ))
    }
  };
  Nat.induct.at(P).given(base and% step)
);

# Lemma 2: Two-sided unit law
`addTwoSidedUnit : ∀%{ Nat`n =>> Prop : add(n, zero) =% n =% add(zero, n) } =
  toForAll% { Nat`n =>> (add(n, zero) =% n =% add(zero, n)) :
    addZeroRight.at(n) and% addZeroLeft.at(n).sym
  };

# Lemma 3: Associativity -- ∀ x y z, add(x, add(y, z)) =% add(add(x, y), z)
`addAssoc : ∀%{ Nat`x * Nat`y * Nat`z =>> Prop :
    add(x, add(y, z)) =% add(add(x, y), z)
} = (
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

# Lemma 2b: Unique identity (∃!% witness: if u is any two-sided unit, u =% zero)
`addHasUnit% : ∃!%{ Nat`u =>> Prop : ∀%{ Nat`n =>> Prop : add(n, u) =% n =% add(u, n) } } = (
  `onlyZero = toForAll% { Nat`u =>>
      ((∀%{ Nat`n =>> Prop : add(n, u) =% n =% add(u, n) }) Implies% (u =% zero)) :
    toImplies% { (∀%{ Nat`n =>> Prop : add(n, u) =% n =% add(u, n) })`hu =>> (u =% zero) :
      `s1 : u =% add(zero, u) = addZeroLeft.at(u).sym;
      `s2 : add(zero, u) =% zero = hu.at(zero).left;
      s1.trans(s2)
    }
  };
  toExists%(zero, addTwoSidedUnit and% onlyZero)
);

# Assemble the verified Monoid witness (works identically for ANY Nat implementation!)
`NatAddMonoid : Monoid = @< Monoid :
  T = Nat;
  op = add;
  assoc = addAssoc;
  hasUnit% = addHasUnit%;
>;

%^export addZeroLeft, addSuccLeft, addZeroRight, addTwoSidedUnit, addHasUnit%, addAssoc, NatAddMonoid
