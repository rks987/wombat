# Proof that any two models of NatSpec are uniquely isomorphic (Dedekind's uniqueness theorem)
# Written against the canonical Wombat4 design in docs/wombat-ai-guide.md.

`NatSpec = < :
  `Nat : Type ;
  `zero : Nat ;
  `succ : Nat <=>> Nat ;
  `succNotZero : ∀%{ Nat`n =>> Prop : Neq%(Nat)(succ n, zero) } ;
  `induct : ∀%{ (Nat =>> Prop)`p =>> Prop :
    (p(zero) And% ∀%{ Nat`n =>> Prop : p(n) Implies% p(succ n) })
    Implies% ∀%{ Nat`n =>> Prop : p(n) }
  } ;
>;

`NatHomType (``ns1:NatSpec, ``ns2:NatSpec) = < :
  `f : ns1.Nat =>> ns2.Nat ;
  `presZero : f(ns1.zero) =% ns2.zero ;
  `presSucc : ∀%{ ns1.Nat`x =>> Prop : f(ns1.succ x) =% ns2.succ(f x) } ;
>;

`NatIsoType (``ns1:NatSpec, ``ns2:NatSpec) = < :
  `iso : ns1.Nat <<=>> ns2.Nat ;
  `presZero : iso(ns1.zero) =% ns2.zero ;
  `presSucc : ∀%{ ns1.Nat`x =>> Prop : iso(ns1.succ x) =% ns2.succ(iso x) } ;
>;

# Part 1: Construct a homomorphism f : ns1 -> ns2 via the smallest relation R
`buildNatHom = { NatSpec`ns1 * NatSpec`ns2 =>> NatHomType(ns1, ns2) :
  `N1 = ns1.Nat ; `z1 = ns1.zero ; `s1 = ns1.succ ;
  `N2 = ns2.Nat ; `z2 = ns2.zero ; `s2 = ns2.succ ;

  `Qrel = N1 * N2 =>> Prop ;
  `QokPred = { Qrel`Q =>> Prop :
    Q(z1, z2) And%
    ∀%{ N1`a * N2`b =>> Prop : Q(a, b) Implies% Q(s1 a, s2 b) }
  } ;
  `Qok = Qrel // QokPred ;
  `R = { N1`x * N2`y =>> Prop : ∀%{ Qok`qok =>> Prop : qok(x, y) } } ;

  # Closure properties of R
  `rZero : R(z1, z2) = toForAll% { Qok`qok =>> qok(z1, z2) :
    Qok.witness(qok).left
  } ;
  `rStep = toForAll% { N1`x * N2`y =>> (R(x, y) Implies% R(s1 x, s2 y)) :
    toImplies% { R(x, y)`rxy =>> R(s1 x, s2 y) :
      toForAll% { Qok`qok =>> qok(s1 x, s2 y) :
        Qok.witness(qok).right.at(x, y).given(rxy.at(qok))
      }
    }
  } ;

  # Step A: Existence (forall x:N1, exists y:N2, R(x, y))
  `Pex = { N1`x =>> Prop : ∃%{ N2`y =>> Prop : R(x, y) } } ;
  `exBase : Pex(z1) = toExists%(z2, rZero) ;
  `exStep = toForAll% { N1`x =>> (Pex(x) Implies% Pex(s1 x)) :
    toImplies% { Pex(x)`px =>> Pex(s1 x) :
      (`y, `rxy) = px.pickOne ;
      toExists%(s2 y, rStep.at(x, y).given(rxy))
    }
  } ;
  `rExists : ∀%{ N1`x =>> Prop : Pex(x) } =
    ns1.induct.at(Pex).given(exBase and% exStep) ;

  # Step B: Inversion Lemma for R
  `Qinv : Qrel = { N1`x * N2`y =>> Prop :
    (x =% z1 And% y =% z2) Or%
    ∃%{ N1`a * N2`b =>> Prop : (x =% s1 a And% y =% s2 b) And% R(a, b) }
  } ;
  `qinvZero : Qinv(z1, z2) = toOr(@(z1 =% z1) and% @(z2 =% z2)) ;
  `qinvToR = toForAll% { N1`a * N2`b =>> (Qinv(a, b) Implies% R(a, b)) :
    toImplies% { Qinv(a, b)`qab =>> R(a, b) :
      qab.elim(
        { (a =% z1 And% b =% z2)`eqs =>> R(a, b) :
          `r_az2 : R(a, z2) = eqs.left.sym.subst({ N1`u =>> Prop : R(u, z2) }, rZero) ;
          eqs.right.sym.subst({ N2`v =>> Prop : R(a, v) }, r_az2)
        },
        { ∃%{ N1`a' * N2`b' =>> Prop : (a =% s1 a' And% b =% s2 b') And% R(a', b') }`ex =>> R(a, b) :
          ((`a', `b'), `w) = ex.pickOne ;
          `rs : R(s1 a', s2 b') = rStep.at(a', b').given(w.right) ;
          `r_asb : R(a, s2 b') = w.left.left.sym.subst({ N1`u =>> Prop : R(u, s2 b') }, rs) ;
          w.left.right.sym.subst({ N2`v =>> Prop : R(a, v) }, r_asb)
        }
      )
    }
  } ;
  `qinvStep = toForAll% { N1`a * N2`b =>> (Qinv(a, b) Implies% Qinv(s1 a, s2 b)) :
    toImplies% { Qinv(a, b)`qab =>> Qinv(s1 a, s2 b) :
      `rab : R(a, b) = qinvToR.at(a, b).given(qab) ;
      toOr(toExists%((a, b), (@(s1 a =% s1 a) and% @(s2 b =% s2 b)) and% rab))
    }
  } ;
  `QinvOk : Qok = Qok.from(Qinv, qinvZero and% qinvStep) ;
  `rInv = toForAll% { N1`x * N2`y =>> (R(x, y) Implies% Qinv(x, y)) :
    toImplies% { R(x, y)`rxy =>> Qinv(x, y) : rxy.at(QinvOk) }
  } ;

  # Step C: Uniqueness (forall x:N1, y1,y2:N2, R(x,y1) And% R(x,y2) Implies% y1=%y2)
  `Puniq = { N1`x =>> Prop :
    ∀%{ N2`y1 * N2`y2 =>> Prop : (R(x, y1) And% R(x, y2)) Implies% (y1 =% y2) }
  } ;
  `rZeroIsZ2 = toForAll% { N2`y =>> (R(z1, y) Implies% (y =% z2)) :
    toImplies% { R(z1, y)`r =>> (y =% z2) :
      rInv.at(z1, y).given(r).elim(
        { (z1 =% z1 And% y =% z2)`eqs =>> (y =% z2) : eqs.right },
        { ∃%{ N1`a * N2`b =>> Prop : (z1 =% s1 a And% y =% s2 b) And% R(a, b) }`ex =>> (y =% z2) :
          ((`a, `b), `w) = ex.pickOne ;
          contradict(w.left.left.sym, ns1.succNotZero.at(a))  # Empty upcasts to (y =% z2)
        }
      )
    }
  } ;
  `uniqBase : Puniq(z1) = toForAll% { N2`y1 * N2`y2 =>> ((R(z1, y1) And% R(z1, y2)) Implies% (y1 =% y2)) :
    toImplies% { (R(z1, y1) And% R(z1, y2))`rs =>> (y1 =% y2) :
      rZeroIsZ2.at(y1).given(rs.left).trans(rZeroIsZ2.at(y2).given(rs.right).sym)
    }
  } ;
  `rSuccPred = toForAll% { N1`x * N2`y =>> (R(s1 x, y) Implies% ∃%{ N2`b =>> Prop : (y =% s2 b) And% R(x, b) }) :
    toImplies% { R(s1 x, y)`r =>> ∃%{ N2`b =>> Prop : (y =% s2 b) And% R(x, b) } :
      rInv.at(s1 x, y).given(r).elim(
        { (s1 x =% z1 And% y =% z2)`eqs =>> ∃%{ N2`b =>> Prop : (y =% s2 b) And% R(x, b) } :
          contradict(eqs.left, ns1.succNotZero.at(x))
        },
        { ∃%{ N1`a * N2`b =>> Prop : (s1 x =% s1 a And% y =% s2 b) And% R(a, b) }`ex =>> ∃%{ N2`b =>> Prop : (y =% s2 b) And% R(x, b) } :
          ((`a, `b), `w) = ex.pickOne ;
          `eq_xa : x =% a = (N1 <=>> N1).injective(s1).at(x, a).given(w.left.left) ;
          `rxb : R(x, b) = eq_xa.sym.subst({ N1`u =>> Prop : R(u, b) }, w.right) ;
          toExists%(b, w.left.right and% rxb)
        }
      )
    }
  } ;
  `uniqStep = toForAll% { N1`x =>> (Puniq(x) Implies% Puniq(s1 x)) :
    toImplies% { Puniq(x)`ih =>> Puniq(s1 x) :
      toForAll% { N2`y1 * N2`y2 =>> ((R(s1 x, y1) And% R(s1 x, y2)) Implies% (y1 =% y2)) :
        toImplies% { (R(s1 x, y1) And% R(s1 x, y2))`rs =>> (y1 =% y2) :
          (`b1, `w1) = rSuccPred.at(x, y1).given(rs.left).pickOne ;
          (`b2, `w2) = rSuccPred.at(x, y2).given(rs.right).pickOne ;
          `eq_b : b1 =% b2 = ih.at(b1, b2).given(w1.right and% w2.right) ;
          w1.left.trans(eq_b.bothSides(s2)).trans(w2.left.sym)
        }
      }
    }
  } ;
  `rUniq : ∀%{ N1`x =>> Prop : Puniq(x) } =
    ns1.induct.at(Puniq).given(uniqBase and% uniqStep) ;

  # Step D: Extract the unique function f : N1 =>> N2 and its homomorphism laws
  `rUniqueFor = { N1`x =>> ∃!%{ N2`y =>> Prop : R(x, y) } :
    (`y, `rxy) = rExists.at(x).pickOne ;
    `onlyY = toForAll% { N2`y' =>> (R(x, y') Implies% (y' =% y)) :
      toImplies% { R(x, y')`rxy' =>> (y' =% y) :
        rUniq.at(x).at(y', y).given(rxy' and% rxy)
      }
    } ;
    toExists%(y, rxy and% onlyY)
  } ;
  `f = { N1`x =>> N2 : rUniqueFor(x).pickIt } ;
  `rf : ∀%{ N1`x =>> Prop : R(x, f x) } = toForAll% { N1`x =>> R(x, f x) :
    (N2 // { N2`y =>> Prop : R(x, y) }).witness(rUniqueFor(x).pickIt)
  } ;
  `presZero : f(z1) =% z2 =
    rUniq.at(z1).at(f z1, z2).given(rf.at(z1) and% rZero) ;
  `presSucc = toForAll% { N1`x =>> (f(s1 x) =% s2(f x)) :
    `r_s : R(s1 x, s2(f x)) = rStep.at(x, f x).given(rf.at(x)) ;
    rUniq.at(s1 x).at(f(s1 x), s2(f x)).given(rf.at(s1 x) and% r_s)
  } ;
  @< NatHomType(ns1, ns2) : f = f ; presZero = presZero ; presSucc = presSucc ; >
} ;

# Part 2: Any two homomorphisms ns1 -> ns2 are equal (simple induction)
`natHomUnique = { NatSpec`ns1 * NatSpec`ns2 =>>
    ∀%{ NatHomType(ns1, ns2)`h1 * NatHomType(ns1, ns2)`h2 =>> Prop : h1.f =% h2.f } :
  toForAll% { NatHomType(ns1, ns2)`h1 * NatHomType(ns1, ns2)`h2 =>> (h1.f =% h2.f) :
    `Peq = { ns1.Nat`x =>> Prop : h1.f x =% h2.f x } ;
    `base : Peq(ns1.zero) = h1.presZero.trans(h2.presZero.sym) ;
    `step = toForAll% { ns1.Nat`x =>> (Peq(x) Implies% Peq(ns1.succ x)) :
      toImplies% { Peq(x)`ih =>> Peq(ns1.succ x) :
        h1.presSucc.at(x).trans(ih.bothSides(ns2.succ)).trans(h2.presSucc.at(x).sym)
      }
    } ;
    `ptwise : ∀%{ ns1.Nat`x =>> Prop : Peq(x) } =
      ns1.induct.at(Peq).given(base and% step) ;
    # Lift pointwise equality to Wombat's Eq%(ns1.Nat =>> ns2.Nat)
    toForAll% { ns1.Nat`x1 * ns1.Nat`x2 =>> ((x1 =% x2) Implies% (h1.f x1 =% h2.f x2)) :
      toImplies% { (x1 =% x2)`eq =>> (h1.f x1 =% h2.f x2) :
        ptwise.at(x1).trans(eq.bothSides(h2.f))
      }
    }
  }
} ;

# Part 3: Unique isomorphism between any two NatSpec models
`natSpecUniqueIso = { NatSpec`ns1 * NatSpec`ns2 =>> ∃!%{ NatIsoType(ns1, ns2)`i =>> Prop : i =% i } :
  `h12 = buildNatHom(ns1, ns2) ;
  `h21 = buildNatHom(ns2, ns1) ;

  # Compose h21 after h12 and compare with id on ns1 via natHomUnique
  `id1 = @< NatHomType(ns1, ns1) :
    f = { ns1.Nat`x =>> ns1.Nat : x } ;
    presZero = @(ns1.zero =% ns1.zero) ;
    presSucc = toForAll% { ns1.Nat`x =>> (ns1.succ x =% ns1.succ x) : @(ns1.succ x =% ns1.succ x) } ;
  > ;
  `gfHom = @< NatHomType(ns1, ns1) :
    f = { ns1.Nat`x =>> ns1.Nat : h21.f(h12.f x) } ;
    presZero = h12.presZero.bothSides(h21.f).trans(h21.presZero) ;
    presSucc = toForAll% { ns1.Nat`x =>> (h21.f(h12.f(ns1.succ x)) =% ns1.succ(h21.f(h12.f x))) :
      h12.presSucc.at(x).bothSides(h21.f).trans(h21.presSucc.at(h12.f x))
    } ;
  > ;
  `gf_eq_id : gfHom.f =% id1.f = natHomUnique(ns1, ns1).at(gfHom, id1) ;

  # Symmetrically, f after g equals id on ns2
  `id2 = @< NatHomType(ns2, ns2) :
    f = { ns2.Nat`y =>> ns2.Nat : y } ;
    presZero = @(ns2.zero =% ns2.zero) ;
    presSucc = toForAll% { ns2.Nat`y =>> (ns2.succ y =% ns2.succ y) : @(ns2.succ y =% ns2.succ y) } ;
  > ;
  `fgHom = @< NatHomType(ns2, ns2) :
    f = { ns2.Nat`y =>> ns2.Nat : h12.f(h21.f y) } ;
    presZero = h21.presZero.bothSides(h12.f).trans(h12.presZero) ;
    presSucc = toForAll% { ns2.Nat`y =>> (h12.f(h21.f(ns2.succ y)) =% ns2.succ(h12.f(h21.f y))) :
      h21.presSucc.at(y).bothSides(h12.f).trans(h12.presSucc.at(h21.f y))
    } ;
  > ;
  `fg_eq_id : fgHom.f =% id2.f = natHomUnique(ns2, ns2).at(fgHom, id2) ;

  # Package as a NatIsoType (using gf_eq_id & fg_eq_id to witness <<=>>)
  `theIso = @< NatIsoType(ns1, ns2) :
    iso = { ns1.Nat`x <<=>> ns2.Nat`y : y = h12.f(x) ; x = h21.f(y) } ;
    presZero = h12.presZero ;
    presSucc = h12.presSucc ;
  > ;

  # Uniqueness of the isomorphism itself follows directly from natHomUnique(ns1, ns2)
  `onlyIso = toForAll% { NatIsoType(ns1, ns2)`other =>> ((other =% other) Implies% (other =% theIso)) :
    toImplies% { (other =% other)`refl =>> (other =% theIso) :
      `NatIso = ns1.Nat <<=>> ns2.Nat ;
      `otherHom = @< NatHomType(ns1, ns2) :
        f = NatIso.to(other.iso) ; presZero = other.presZero ; presSucc = other.presSucc ;
      > ;
      `sameTo : NatIso.to(other.iso) =% NatIso.to(theIso.iso) = natHomUnique(ns1, ns2).at(otherHom, h12) ;
      @(other =% theIso)  # structure equality from sameTo + proof irrelevance on Prop fields
    }
  } ;
  toExists%(theIso, @(theIso =% theIso) and% onlyIso)
} ;
