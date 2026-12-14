# wsym.py -- Exact Non-Commutative Symbolic Bosonic Oscillator & Virasoro Algebra over Q[i]
#
# Provides exact, zero-floating-point-drift operator algebras for bosonic string theory:
#   1. `OscSig(p, q)`: D = p + q dimensional bosonic string oscillator algebra with
#      canonical commutation relation `[alpha^mu_m, alpha^nu_n] = m * eta^{mu,nu} * delta_{m+n,0}`
#      and exact confluent Wick normal ordering (creation n<0 left, zero-mode n=0 middle,
#      annihilation n>0 right).
#   2. Microscopic Virasoro operators `L_m = (1/2) sum_{mu,k} eta_{mu,mu} :alpha^mu_{m-k} alpha^mu_k:`
#      whose Wick-contracted commutator `[L_m, L_{-m}]` produces the exact central charge
#      `c = D` (`(D/12) m (m^2 - 1)`) directly from oscillator CCRs!
#   3. Exact Virasoro Universal Enveloping Algebra `VirSig(c)` with exact bracket
#      `[L_m, L_n] = (m - n) L_{m+n} + (c/12) m (m^2 - 1) delta_{m+n,0}` and Verma-module
#      highest-weight action `L_m |h>` (`L_0 |h> = h |h>`, `L_n |h> = 0` for `n > 0`),
#      enabling exact algebraic proofs of intercept `a = 1` and critical dimension `c = 26`!

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

import wga as GA

CFrac = GA.CFrac
CFRAC_ZERO = GA.CFRAC_ZERO
CFRAC_ONE = GA.CFRAC_ONE


# ---------------------------------------------------------------------------
# 1. Microscopic Bosonic String Oscillator Algebra (Exact Wick Normal Ordering)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class OscSig:
    """Signature `(p, q)` of a `D = p + q` dimensional bosonic string (`eta = (+1^p, -1^q)`)."""
    p: int
    q: int

    @property
    def dim(self) -> int:
        return self.p + self.q

    def metric(self, mu: int) -> int:
        """1-based spacetime index `1..p` -> `+1`, `p+1..p+q` -> `-1`."""
        return 1 if mu <= self.p else -1

    def display(self) -> str:
        return f"BosonicString({self.p},{self.q})"


# A normal-ordered oscillator monomial is a tuple of `(mode_n, mu)` sorted by `(mode_n, mu)`:
# creation operators (`n < 0`) on the left, zero modes (`n == 0`) middle, annihilation (`n > 0`) right.
OscMono = Tuple[Tuple[int, int], ...]
OscTerms = Tuple[Tuple[OscMono, CFrac], ...]


def _clean_osc(acc: Dict[OscMono, CFrac]) -> OscTerms:
    return tuple((m, c) for m, c in sorted(acc.items()) if not c.is_zero())


def osc_scalar(c: CFrac) -> OscTerms:
    return () if c.is_zero() else (((), c),)


def osc_alpha(mu: int, n: int) -> OscTerms:
    return ((((n, mu),), CFRAC_ONE),)


def osc_add_sub(ops: Sequence[str], exprs: Sequence[OscTerms]) -> OscTerms:
    acc: Dict[OscMono, CFrac] = {}
    for m, c in exprs[0]:
        acc[m] = acc.get(m, CFRAC_ZERO) + c
    for op_s, expr in zip(ops, exprs[1:]):
        for m, c in expr:
            prev = acc.get(m, CFRAC_ZERO)
            acc[m] = (prev + c) if op_s == "+" else (prev - c)
    return _clean_osc(acc)


def osc_scale(expr: OscTerms, s: CFrac) -> OscTerms:
    if s.is_zero():
        return ()
    return _clean_osc({m: c * s for m, c in expr})


def _insert_mode_left(sig: OscSig, mode: Tuple[int, int], mono: OscMono) -> Dict[OscMono, CFrac]:
    """Compute exact normal-ordered product `alpha_mode * mono` where `mono` is already normal-ordered!
    Uses `[alpha^mu_m, alpha^nu_n] = m * eta^{mu,nu} * delta_{m+n,0}`.
    """
    n, mu = mode
    # Creation (n < 0) or zero-mode (n == 0) commutes past everything to its sorted spot
    # EXCEPT annihilation (n > 0) moving right past creation (-n, mu)!
    if n <= 0:
        idx = 0
        while idx < len(mono) and mono[idx] <= mode:
            idx += 1
        return {mono[:idx] + (mode,) + mono[idx:]: CFRAC_ONE}

    # n > 0 (annihilation): move right past all creation modes, generating a Wick contraction
    # whenever we pass `(-n, mu)`!
    acc: Dict[OscMono, CFrac] = {}
    eta = sig.metric(mu)
    c_val = CFrac(Fraction(n * eta))
    target = (-n, mu)
    # 1. Pure normal-ordered term (insert `(n, mu)` into sorted position)
    idx = 0
    while idx < len(mono) and mono[idx] <= mode:
        idx += 1
    no_mono = mono[:idx] + (mode,) + mono[idx:]
    acc[no_mono] = acc.get(no_mono, CFRAC_ZERO) + CFRAC_ONE
    # 2. Contraction terms: each occurrence of `(-n, mu)` in `mono` contracts with `(n, mu)`
    for i, item in enumerate(mono):
        if item == target:
            contracted = mono[:i] + mono[i + 1:]
            acc[contracted] = acc.get(contracted, CFRAC_ZERO) + c_val
    return acc


def osc_mul(sig: OscSig, a: OscTerms, b: OscTerms) -> OscTerms:
    """Exact Wick-normal-ordered product `A * B`."""
    if not a or not b:
        return ()
    acc: Dict[OscMono, CFrac] = {}
    for ma, ca in a:
        for mb, cb in b:
            # Multiply `ma * mb` by inserting modes of `ma` from right to left onto `mb`
            cur: Dict[OscMono, CFrac] = {mb: ca * cb}
            for mode in reversed(ma):
                nxt: Dict[OscMono, CFrac] = {}
                for cur_m, cur_c in cur.items():
                    for res_m, res_c in _insert_mode_left(sig, mode, cur_m).items():
                        nxt[res_m] = nxt.get(res_m, CFRAC_ZERO) + cur_c * res_c
                cur = {k: v for k, v in nxt.items() if not v.is_zero()}
            for res_m, res_c in cur.items():
                acc[res_m] = acc.get(res_m, CFRAC_ZERO) + res_c
    return _clean_osc(acc)


def _monos_commute(ma: OscMono, mb: OscMono) -> bool:
    """True iff no nonzero mode `(n, mu)` in `ma` has its conjugate `(-n, mu)` in `mb`."""
    if not ma or not mb:
        return True
    b_set = set(mb)
    for n, mu in ma:
        if n != 0 and (-n, mu) in b_set:
            return False
    return True


def osc_comm(sig: OscSig, a: OscTerms, b: OscTerms) -> OscTerms:
    """Exact Wick-normal-ordered commutator `[A, B] = A*B - B*A` (skips trivially commuting pairs)."""
    if not a or not b:
        return ()
    acc: Dict[OscMono, CFrac] = {}
    for ma, ca in a:
        for mb, cb in b:
            if _monos_commute(ma, mb):
                continue
            ab = osc_mul(sig, ((ma, ca),), ((mb, cb),))
            ba = osc_mul(sig, ((mb, cb),), ((ma, ca),))
            for m, c in ab:
                acc[m] = acc.get(m, CFRAC_ZERO) + c
            for m, c in ba:
                acc[m] = acc.get(m, CFRAC_ZERO) - c
    return _clean_osc(acc)


def osc_vev(expr: OscTerms) -> CFrac:
    """Vacuum expectation value `<0| expr |0>` (coefficient of the empty normal-ordered monomial)."""
    for m, c in expr:
        if m == ():
            return c
    return CFRAC_ZERO


def osc_apply_vac(sig: OscSig, op: OscTerms, state: OscTerms) -> OscTerms:
    """Act with operator `op` on a Fock state `state |0>` (drops terms with annihilation `n > 0`)."""
    prod = osc_mul(sig, op, state)
    kept = tuple((m, c) for m, c in prod if all(n <= 0 for n, _ in m))
    return kept


def osc_virasoro(sig: OscSig, m: int, cutoff: int) -> OscTerms:
    """Construct exact normal-ordered microscopic bosonic Virasoro generator
    `L_m = (1/2) sum_{mu=1}^D eta_{mu,mu} sum_{k} :alpha^mu_{m-k} alpha^mu_k:`
    over modes with `|k| <= cutoff` and `|m - k| <= cutoff`.
    """
    acc: Dict[OscMono, CFrac] = {}
    half = CFrac(Fraction(1, 2))
    for mu in range(1, sig.dim + 1):
        eta = sig.metric(mu)
        coeff = half if eta == 1 else -half
        for k in range(-cutoff, cutoff + 1):
            j = m - k
            if -cutoff <= j <= cutoff:
                pair = ((j, mu), (k, mu)) if (j, mu) <= (k, mu) else ((k, mu), (j, mu))
                acc[pair] = acc.get(pair, CFRAC_ZERO) + coeff
    return _clean_osc(acc)


def osc_display(sig: OscSig, terms: OscTerms) -> str:
    if not terms:
        return f"0({sig.display()})"
    parts: List[str] = []
    for mono, c in terms:
        if not mono:
            parts.append(c.display())
            continue
        m_str = "*".join(f"α^{mu}_{n}" for n, mu in mono)
        if c == CFRAC_ONE:
            parts.append(m_str)
        elif c == -CFRAC_ONE:
            parts.append(f"-{m_str}")
        else:
            parts.append(f"{c.display()}*{m_str}")
    return " + ".join(parts).replace("+ -", "- ")


def osc_to_latex(terms: OscTerms) -> str:
    if not terms:
        return "0"
    parts: List[str] = []
    for mono, c in terms:
        if not mono:
            parts.append(c.to_latex())
            continue
        m_str = " ".join(rf"\alpha^{{{mu}}}_{{{n}}}" for n, mu in mono)
        if c == CFRAC_ONE:
            parts.append(m_str)
        elif c == -CFRAC_ONE:
            parts.append(f"-{m_str}")
        else:
            parts.append(f"{c.to_latex()} {m_str}")
    return " + ".join(parts).replace("+ -", "- ")


# ---------------------------------------------------------------------------
# 2. Exact Virasoro Universal Enveloping Algebra & Verma Module Action
# ---------------------------------------------------------------------------

# A PBW-ordered Virasoro monomial is a tuple of mode integers `m_1 <= m_2 <= ... <= m_k`
# (negative raising modes L_{-n} on the left, L_0 in middle, positive lowering L_{+n} on right).
VirMono = Tuple[int, ...]
VirTerms = Tuple[Tuple[VirMono, CFrac], ...]


def _clean_vir(acc: Dict[VirMono, CFrac]) -> VirTerms:
    return tuple((m, c) for m, c in sorted(acc.items()) if not c.is_zero())


def vir_scalar(val: CFrac) -> VirTerms:
    return () if val.is_zero() else (((), val),)


def vir_gen(m: int) -> VirTerms:
    return (((m,), CFRAC_ONE),)


def vir_add_sub(ops: Sequence[str], exprs: Sequence[VirTerms]) -> VirTerms:
    acc: Dict[VirMono, CFrac] = {}
    for m, c in exprs[0]:
        acc[m] = acc.get(m, CFRAC_ZERO) + c
    for op_s, expr in zip(ops, exprs[1:]):
        for m, c in expr:
            prev = acc.get(m, CFRAC_ZERO)
            acc[m] = (prev + c) if op_s == "+" else (prev - c)
    return _clean_vir(acc)


def vir_scale(expr: VirTerms, s: CFrac) -> VirTerms:
    if s.is_zero():
        return ()
    return _clean_vir({m: c * s for m, c in expr})


def _vir_insert_left(c_charge: CFrac, m: int, mono: VirMono) -> Dict[VirMono, CFrac]:
    """PBW-order `L_m * mono` using `[L_m, L_n] = (m - n) L_{m+n} + (c/12) m(m^2 - 1) delta_{m+n,0}`."""
    if not mono or m <= mono[0]:
        return {(m,) + mono: CFRAC_ONE}
    # Swap `L_m` past `L_n` (`n = mono[0] < m`):
    #   L_m L_n = L_n L_m + (m - n) L_{m+n} + (c/12) m(m^2 - 1) delta_{m+n,0}
    n = mono[0]
    rest = mono[1:]
    acc: Dict[VirMono, CFrac] = {}
    # Term 1: L_n * (L_m * rest)
    sub1 = _vir_insert_left(c_charge, m, rest)
    for sm, sc in sub1.items():
        # n <= every element of rest, and n < m, so n <= sm[0] unless sm starts with something < n?
        # Re-insert n safely just in case a bracket produced a smaller index!
        for rm, rc in _vir_insert_left(c_charge, n, sm).items():
            acc[rm] = acc.get(rm, CFRAC_ZERO) + sc * rc
    # Term 2: (m - n) * L_{m+n} * rest
    coeff_mn = CFrac(Fraction(m - n))
    if not coeff_mn.is_zero():
        for rm, rc in _vir_insert_left(c_charge, m + n, rest).items():
            acc[rm] = acc.get(rm, CFRAC_ZERO) + coeff_mn * rc
    # Term 3: central extension if m + n == 0
    if m + n == 0:
        anom = c_charge * CFrac(Fraction(m * (m * m - 1), 12))
        if not anom.is_zero():
            acc[rest] = acc.get(rest, CFRAC_ZERO) + anom
    return {k: v for k, v in acc.items() if not v.is_zero()}


def vir_mul(c_charge: CFrac, a: VirTerms, b: VirTerms) -> VirTerms:
    """Exact PBW-ordered multiplication in the Virasoro algebra `Vir(c)`."""
    if not a or not b:
        return ()
    acc: Dict[VirMono, CFrac] = {}
    for ma, ca in a:
        for mb, cb in b:
            cur: Dict[VirMono, CFrac] = {mb: ca * cb}
            for m in reversed(ma):
                nxt: Dict[VirMono, CFrac] = {}
                for cm, cc in cur.items():
                    for rm, rc in _vir_insert_left(c_charge, m, cm).items():
                        nxt[rm] = nxt.get(rm, CFRAC_ZERO) + cc * rc
                cur = {k: v for k, v in nxt.items() if not v.is_zero()}
            for rm, rc in cur.items():
                acc[rm] = acc.get(rm, CFRAC_ZERO) + rc
    return _clean_vir(acc)


def vir_comm(c_charge: CFrac, a: VirTerms, b: VirTerms) -> VirTerms:
    return vir_add_sub(["-"], [vir_mul(c_charge, a, b), vir_mul(c_charge, b, a)])


def vir_apply_hw(c_charge: CFrac, op: VirTerms, state: VirTerms, weight_h: CFrac) -> VirTerms:
    """Act with Virasoro operator `op` on Verma-module state `state |h>`:
    PBW-orders `op * state`, kills any monomial ending with `L_n (n > 0)`,
    and replaces every trailing `L_0` with the exact conformal weight `h`!
    """
    prod = vir_mul(c_charge, op, state)
    acc: Dict[VirMono, CFrac] = {}
    for mono, coeff in prod:
        if any(m > 0 for m in mono):
            continue
        # Count trailing L_0's (since mono is sorted ascending and has no m > 0, all 0's are at the end!)
        k0 = 0
        while k0 < len(mono) and mono[len(mono) - 1 - k0] == 0:
            k0 += 1
        pure_raising = mono[:len(mono) - k0]
        scale = coeff
        for _ in range(k0):
            scale = scale * weight_h
        if not scale.is_zero():
            acc[pure_raising] = acc.get(pure_raising, CFRAC_ZERO) + scale
    return _clean_vir(acc)


def vir_display(c_charge: CFrac, terms: VirTerms) -> str:
    if not terms:
        return f"0(Vir({c_charge.display()}))"
    parts: List[str] = []
    for mono, c in terms:
        if not mono:
            parts.append(c.display())
            continue
        m_str = "*".join(f"L_{m}" for m in mono)
        if c == CFRAC_ONE:
            parts.append(m_str)
        elif c == -CFRAC_ONE:
            parts.append(f"-{m_str}")
        else:
            parts.append(f"{c.display()}*{m_str}")
    return " + ".join(parts).replace("+ -", "- ")


def vir_to_latex(terms: VirTerms) -> str:
    if not terms:
        return "0"
    parts: List[str] = []
    for mono, c in terms:
        if not mono:
            parts.append(c.to_latex())
            continue
        m_str = " ".join(f"L_{{{m}}}" for m in mono)
        if c == CFRAC_ONE:
            parts.append(m_str)
        elif c == -CFRAC_ONE:
            parts.append(f"-{m_str}")
        else:
            parts.append(f"{c.to_latex()} {m_str}")
    return " + ".join(parts).replace("+ -", "- ")
