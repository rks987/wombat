# wga.py -- Pure-Python Geometric Algebra (Real Clifford Algebra Cl(p, q, r)) Engine
#
# Supports arbitrary signatures (p, q, r):
#   - VGA2 = Cl(2, 0, 0), VGA3 = Cl(3, 0, 0)
#   - STA  = Cl(1, 3, 0)  (Spacetime Algebra)
#   - PGA2 = Cl(2, 0, 1), PGA3 = Cl(3, 0, 1)  (Plane-based Projective GA, e0^2 = 0)
#   - CGA3 = Cl(4, 1, 0)  (Conformal GA)
#
# All products (geometric *, outer ∧, regressive ∨, inner ·, Dorst contractions ⌋/⌊),
# degenerate-safe Poincaré duality, versor/general inverse, sandwich R >>> x,
# bivector exp(B), and exact bridges to Matrices & Tensors live here.

from __future__ import annotations

from fractions import Fraction
import math
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

_EPS = 1e-13


@dataclass(frozen=True)
class CFrac:
    """Exact Gaussian rational `re + im * i` in Q[i] for drift-free Clifford/Lie/spinor algebra."""
    re: Fraction
    im: Fraction = Fraction(0)

    def __add__(self, other: CFrac) -> CFrac:
        return CFrac(self.re + other.re, self.im + other.im)

    def __sub__(self, other: CFrac) -> CFrac:
        return CFrac(self.re - other.re, self.im - other.im)

    def __neg__(self) -> CFrac:
        return CFrac(-self.re, -self.im)

    def __mul__(self, other: CFrac) -> CFrac:
        return CFrac(self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re)

    def __truediv__(self, other: CFrac) -> CFrac:
        denom = other.re * other.re + other.im * other.im
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q[i]")
        return CFrac(
            (self.re * other.re + self.im * other.im) / denom,
            (self.im * other.re - self.re * other.im) / denom,
        )

    def conj(self) -> CFrac:
        return CFrac(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def is_zero(self) -> bool:
        return self.re == 0 and self.im == 0

    def display(self) -> str:
        def _f(x: Fraction) -> str:
            return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"
        if self.im == 0:
            return _f(self.re)
        if self.re == 0:
            if self.im == 1:
                return "i"
            if self.im == -1:
                return "-i"
            return f"{_f(self.im)}i"
        sign = "+" if self.im > 0 else "-"
        ai = abs(self.im)
        im_s = "i" if ai == 1 else f"{_f(ai)}i"
        return f"({_f(self.re)} {sign} {im_s})"

    def to_latex(self) -> str:
        def _f(x: Fraction) -> str:
            if x.denominator == 1:
                return str(x.numerator)
            if x < 0:
                return f"-\\tfrac{{{-x.numerator}}}{{{x.denominator}}}"
            return f"\\tfrac{{{x.numerator}}}{{{x.denominator}}}"
        if self.im == 0:
            return _f(self.re)
        if self.re == 0:
            if self.im == 1:
                return "i"
            if self.im == -1:
                return "-i"
            return f"{_f(self.im)} i"
        sign = "+" if self.im > 0 else "-"
        ai = abs(self.im)
        im_s = "i" if ai == 1 else f"{_f(ai)} i"
        return f"({_f(self.re)} {sign} {im_s})"


CFRAC_ZERO = CFrac(Fraction(0), Fraction(0))
CFRAC_ONE = CFrac(Fraction(1), Fraction(0))
CFRAC_I = CFrac(Fraction(0), Fraction(1))


@dataclass(frozen=True)
class CliffordSig:
    """Signature of a Real Clifford Algebra Cl(p, q, r).

    When `r > 0` (e.g. PGA2 = Cl(2, 0, 1), PGA3 = Cl(3, 0, 1)), degenerate basis
    vectors are placed first at bits `0..r-1` (`e0` has `e0^2 = 0`), followed by
    `p` positive (`+1`) bits `e1..ep` and `q` negative (`-1`) bits.
    When `r == 0`, bits `0..p-1` are `+1` (`e1..ep`) and `p..p+q-1` are `-1`.
    """
    p: int
    q: int
    r: int = 0
    name: str = ""

    @property
    def dim(self) -> int:
        return self.p + self.q + self.r

    @property
    def num_blades(self) -> int:
        return 1 << self.dim

    @property
    def metric(self) -> Tuple[int, ...]:
        if self.r > 0:
            return (0,) * self.r + (1,) * self.p + (-1,) * self.q
        return (1,) * self.p + (-1,) * self.q

    @property
    def pseudoscalar_mask(self) -> int:
        return (1 << self.dim) - 1

    def bit_label(self, bit: int) -> str:
        if self.r >= 1:
            return str(bit)
        return str(bit + 1)  # 1-based: bit 0 -> '1', ..., bit 11 -> '12'

    def blade_name(self, mask: int) -> str:
        if mask == 0:
            return "1"
        parts = [self.bit_label(i) for i in range(self.dim) if (mask >> i) & 1]
        if self.dim >= 10:
            return "e_{" + ",".join(parts) + "}"
        return "e" + "".join(parts)

    def blade_latex(self, mask: int) -> str:
        if mask == 0:
            return "1"
        parts = [self.bit_label(i) for i in range(self.dim) if (mask >> i) & 1]
        sep = "," if self.dim >= 10 else ""
        return "e_{" + sep.join(parts) + "}"

    def display(self) -> str:
        if self.name:
            return self.name
        return f"Cl({self.p}, {self.q}, {self.r})"


# Standard named algebras
VGA2 = CliffordSig(2, 0, 0, "VGA2")
VGA3 = CliffordSig(3, 0, 0, "VGA3")
STA = CliffordSig(1, 3, 0, "STA")
PGA2 = CliffordSig(2, 0, 1, "PGA2")
PGA3 = CliffordSig(3, 0, 1, "PGA3")
CGA3 = CliffordSig(4, 1, 0, "CGA3")
CL11_1 = CliffordSig(11, 1, 0, "Cl(11,1)")


def _clean_terms(terms: Dict[int, float]) -> Tuple[Tuple[int, float], ...]:
    out = [(m, c) for m, c in sorted(terms.items()) if abs(c) > _EPS]
    return tuple(out)


def _reorder_sign(a: int, b: int, dim: int) -> int:
    """Parity sign (+1 or -1) of moving basis bits of `b` past higher bits of `a`."""
    swaps = 0
    for i in range(dim):
        if (b >> i) & 1:
            swaps += (a >> (i + 1)).bit_count()
    return -1 if (swaps & 1) else 1


def blade_gp_sign(sig: CliffordSig, a: int, b: int) -> int:
    """Sign in {-1, 0, +1} of `e_a * e_b = sign * e_(a ^ b)` in `sig`."""
    sign = _reorder_sign(a, b, sig.dim)
    common = a & b
    if common:
        met = sig.metric
        for i in range(sig.dim):
            if (common >> i) & 1:
                m = met[i]
                if m == 0:
                    return 0
                sign *= m
    return sign


def ga_add_sub(
    sig: CliffordSig,
    ops: Sequence[str],
    mvs: Sequence[Tuple[Tuple[int, float], ...]],
) -> Tuple[Tuple[int, float], ...]:
    buckets: Dict[int, List[float]] = {}
    for m, c in mvs[0]:
        buckets.setdefault(m, []).append(c)
    for op_s, terms in zip(ops, mvs[1:]):
        sgn = 1.0 if op_s == "+" else -1.0
        for m, c in terms:
            buckets.setdefault(m, []).append(sgn * c)
    acc = {m: math.fsum(vals) for m, vals in buckets.items()}
    return _clean_terms(acc)


def ga_scale(terms: Tuple[Tuple[int, float], ...], s: float) -> Tuple[Tuple[int, float], ...]:
    if abs(s) <= _EPS:
        return ()
    return _clean_terms({m: c * s for m, c in terms})


def ga_gp(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    buckets: Dict[int, List[float]] = {}
    for ma, ca in a:
        for mb, cb in b:
            s = blade_gp_sign(sig, ma, mb)
            if s != 0:
                buckets.setdefault(ma ^ mb, []).append(s * ca * cb)
    return _clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})


def ga_wedge(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    buckets: Dict[int, List[float]] = {}
    dim = sig.dim
    for ma, ca in a:
        for mb, cb in b:
            if (ma & mb) == 0:
                s = _reorder_sign(ma, mb, dim)
                buckets.setdefault(ma | mb, []).append(s * ca * cb)
    return _clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})


def ga_lcontract(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    """Dorst left contraction `a ⌋ b`: keeps terms where `grade(a ^ b) == grade(b) - grade(a)`."""
    buckets: Dict[int, List[float]] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            if ga <= gb and (ma & mb) == ma:
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    buckets.setdefault(ma ^ mb, []).append(s * ca * cb)
    return _clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})


def ga_rcontract(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    """Dorst right contraction `a ⌊ b`: keeps terms where `grade(a ^ b) == grade(a) - grade(b)`."""
    buckets: Dict[int, List[float]] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            if gb <= ga and (ma & mb) == mb:
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    buckets.setdefault(ma ^ mb, []).append(s * ca * cb)
    return _clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})


def ga_inner(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    """Symmetric inner (dot) product: keeps terms where `grade(a ^ b) == |grade(a) - grade(b)|`."""
    buckets: Dict[int, List[float]] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            mc = ma ^ mb
            if mc.bit_count() == abs(ga - gb):
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    buckets.setdefault(mc, []).append(s * ca * cb)
    return _clean_terms({m: math.fsum(vs) for m, vs in buckets.items()})


def ga_dual(sig: CliffordSig, a: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    """Poincaré right complement dual (exact even in degenerate PGA where I^2 = 0):
    satisfies `e_A ∧ dual(e_A) = e_I` for every basis blade `A`.
    """
    I = sig.pseudoscalar_mask
    dim = sig.dim
    out: Dict[int, float] = {}
    for m, c in a:
        comp = I ^ m
        s = _reorder_sign(m, comp, dim)
        out[comp] = out.get(comp, 0.0) + s * c
    return _clean_terms(out)


def ga_undual(sig: CliffordSig, a: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    """Inverse of `ga_dual` (`undual(dual(x)) == x == dual(undual(x))` in every signature)."""
    I = sig.pseudoscalar_mask
    dim = sig.dim
    out: Dict[int, float] = {}
    for m, c in a:
        comp = I ^ m
        s = _reorder_sign(comp, m, dim)
        out[comp] = out.get(comp, 0.0) + s * c
    return _clean_terms(out)


def ga_vee(
    sig: CliffordSig,
    a: Tuple[Tuple[int, float], ...],
    b: Tuple[Tuple[int, float], ...],
) -> Tuple[Tuple[int, float], ...]:
    """Regressive (vee) product `a ∨ b = undual(dual(a) ∧ dual(b))` (exact join in PGA!)."""
    return ga_undual(sig, ga_wedge(sig, ga_dual(sig, a), ga_dual(sig, b)))


def ga_reverse(terms: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    out: List[Tuple[int, float]] = []
    for m, c in terms:
        k = m.bit_count()
        sgn = -1.0 if ((k * (k - 1) // 2) & 1) else 1.0
        out.append((m, sgn * c))
    return tuple(out)


def ga_involute(terms: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    return tuple((m, (-c if (m.bit_count() & 1) else c)) for m, c in terms)


def ga_clifford_conj(terms: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    out: List[Tuple[int, float]] = []
    for m, c in terms:
        k = m.bit_count()
        sgn = -1.0 if ((k * (k + 1) // 2) & 1) else 1.0
        out.append((m, sgn * c))
    return tuple(out)


def ga_grade(terms: Tuple[Tuple[int, float], ...], k: int) -> Tuple[Tuple[int, float], ...]:
    return tuple((m, c) for m, c in terms if m.bit_count() == k)


def ga_scalar(terms: Tuple[Tuple[int, float], ...]) -> float:
    for m, c in terms:
        if m == 0:
            return c
    return 0.0


def ga_norm(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> float:
    nsq = ga_scalar(ga_gp(sig, terms, ga_reverse(terms)))
    return math.sqrt(abs(nsq))


def ga_left_matrix(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> List[List[float]]:
    """Build the `2^n x 2^n` left-multiplication matrix representation `L_M` of `M`."""
    N = sig.num_blades
    mat = [[0.0] * N for _ in range(N)]
    for col in range(N):
        for ma, ca in terms:
            s = blade_gp_sign(sig, ma, col)
            if s != 0:
                mat[ma ^ col][col] += s * ca
    return mat


def _solve_dense(A: List[List[float]], b: List[float]) -> Optional[List[float]]:
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv_row][col]) < 1e-14:
            return None
        if piv_row != col:
            M[col], M[piv_row] = M[piv_row], M[col]
        for r in range(col + 1, n):
            factor = M[r][col] / M[col][col]
            if factor != 0.0:
                for c in range(col, n + 1):
                    M[r][c] -= factor * M[col][c]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        s = math.fsum(M[i][c] * x[c] for c in range(i + 1, n))
        x[i] = (M[i][n] - s) / M[i][i]
    return x


def ga_inv(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> Optional[Tuple[Tuple[int, float], ...]]:
    """Exact multivector inverse: fast versor path `M† / (M M†)` with general `2^n x 2^n` fallback."""
    if not terms:
        return None
    rev = ga_reverse(terms)
    prod = ga_gp(sig, terms, rev)
    # Fast versor/blade path: M * M† is a pure nonzero scalar
    if len(prod) == 1 and prod[0][0] == 0 and abs(prod[0][1]) > _EPS:
        return ga_scale(rev, 1.0 / prod[0][1])
    # General multivector inverse via left-multiplication matrix representation
    N = sig.num_blades
    L = ga_left_matrix(sig, terms)
    rhs = [1.0] + [0.0] * (N - 1)
    sol = _solve_dense(L, rhs)
    if sol is None:
        return None
    return _clean_terms({i: sol[i] for i in range(N)})


def ga_sandwich(
    sig: CliffordSig,
    versor: Tuple[Tuple[int, float], ...],
    x: Tuple[Tuple[int, float], ...],
) -> Optional[Tuple[Tuple[int, float], ...]]:
    inv_v = ga_inv(sig, versor)
    if inv_v is None:
        return None
    return ga_gp(sig, ga_gp(sig, versor, x), inv_v)


def ga_pow(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...], k: int) -> Optional[Tuple[Tuple[int, float], ...]]:
    one = ((0, 1.0),)
    if k == 0:
        return one
    base = terms
    exp_k = k
    if k < 0:
        inv_m = ga_inv(sig, terms)
        if inv_m is None:
            return None
        base = inv_m
        exp_k = -k
    acc = one
    cur = base
    while exp_k > 0:
        if exp_k & 1:
            acc = ga_gp(sig, acc, cur)
        exp_k >>= 1
        if exp_k > 0:
            cur = ga_gp(sig, cur, cur)
    return acc


def ga_exp(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> Tuple[Tuple[int, float], ...]:
    """Exponential `exp(M)` for bivectors (closed-form for simple elliptic/hyperbolic/null
    bivectors; scaling-and-squaring Taylor series for general multivectors / PGA3 screw motors).
    """
    if not terms:
        return ((0, 1.0),)
    # Closed-form fast path when M^2 is a pure scalar (covers VGA2/3 rotors, STA boosts, PGA translators!)
    b2 = ga_gp(sig, terms, terms)
    if not b2:
        # Nilpotent (B^2 = 0, e.g. PGA3 translation bivector): exp(B) = 1 + B exact!
        return ga_add_sub(sig, ["+"], [((0, 1.0),), terms])
    if len(b2) == 1 and b2[0][0] == 0:
        alpha = b2[0][1]
        if alpha < 0.0:
            w = math.sqrt(-alpha)
            return ga_add_sub(sig, ["+"], [((0, math.cos(w)),), ga_scale(terms, math.sin(w) / w)])
        w = math.sqrt(alpha)
        return ga_add_sub(sig, ["+"], [((0, math.cosh(w)),), ga_scale(terms, math.sinh(w) / w)])
    # General scaling-and-squaring Taylor series (handles general PGA3 screws & arbitrary multivectors!)
    max_c = max(abs(c) for _, c in terms)
    squarings = max(0, int(math.ceil(math.log2(max(max_c, 1.0)))) + 2)
    scaled = ga_scale(terms, 1.0 / (1 << squarings))
    acc: Tuple[Tuple[int, float], ...] = ((0, 1.0),)
    term: Tuple[Tuple[int, float], ...] = ((0, 1.0),)
    for k in range(1, 22):
        term = ga_scale(ga_gp(sig, term, scaled), 1.0 / k)
        if not term:
            break
        acc = ga_add_sub(sig, ["+"], [acc, term])
    for _ in range(squarings):
        acc = ga_gp(sig, acc, acc)
    return acc


def ga_outermorphism(
    sig: CliffordSig,
    mat_rows: int,
    mat_cols: int,
    mat_data: Tuple[float, ...],
    mv_terms: Tuple[Tuple[int, float], ...],
) -> Optional[Tuple[Tuple[int, float], ...]]:
    """Lift a linear map `A : n x n` (`Matrix`) to its unique outermorphism on ALL grades of `sig`!
    `outermorphism(A, u1 ∧ ... ∧ uk) = (A u1) ∧ ... ∧ (A uk)` and `outermorphism(A, I) = det(A) I`.
    """
    n = sig.dim
    if mat_rows != n or mat_cols != n:
        return None
    # Column j of A is the image vector A(e_j)
    col_vecs: List[Tuple[Tuple[int, float], ...]] = []
    for j in range(n):
        col_vecs.append(_clean_terms({(1 << i): mat_data[i * n + j] for i in range(n)}))
    acc: Tuple[Tuple[int, float], ...] = ()
    for mask, coeff in mv_terms:
        if mask == 0:
            term: Tuple[Tuple[int, float], ...] = ((0, coeff),)
        else:
            term = ((0, coeff),)
            for bit in range(n):
                if (mask >> bit) & 1:
                    term = ga_wedge(sig, term, col_vecs[bit])
        acc = ga_add_sub(sig, ["+"], [acc, term]) if acc else term
    return acc


def ga_rotor_from_so3(mat_data: Tuple[float, ...]) -> Optional[Tuple[Tuple[int, float], ...]]:
    """Convert an orthogonal `3x3` rotation matrix `Q ∈ SO(3)` to a unit `Rotor` in `VGA3`
    (Shepperd's method), obeying `R * v * R† = Q * v` (`toMatrix(fromMatrix(Q)) == Q`).
    """
    m00, m01, m02, m10, m11, m12, m20, m21, m22 = mat_data
    tr = m00 + m11 + m22
    if tr > 0.0:
        s = 2.0 * math.sqrt(max(1.0 + tr, 0.0))
        w = 0.25 * s
        qx = (m21 - m12) / s
        qy = (m02 - m20) / s
        qz = (m10 - m01) / s
    elif m00 > m11 and m00 > m22:
        s = 2.0 * math.sqrt(max(1.0 + m00 - m11 - m22, 0.0))
        w = (m21 - m12) / s
        qx = 0.25 * s
        qy = (m01 + m10) / s
        qz = (m02 + m20) / s
    elif m11 > m22:
        s = 2.0 * math.sqrt(max(1.0 + m11 - m00 - m22, 0.0))
        w = (m02 - m20) / s
        qx = (m01 + m10) / s
        qy = 0.25 * s
        qz = (m12 + m21) / s
    else:
        s = 2.0 * math.sqrt(max(1.0 + m22 - m00 - m11, 0.0))
        w = (m10 - m01) / s
        qx = (m02 + m20) / s
        qy = (m12 + m21) / s
        qz = 0.25 * s
    # Standard quaternion (w, qx, qy, qz) -> VGA3 rotor:
    # R = w - qz e12 + qy e13 - qx e23  (since e23^2 = -1, e13^2 = -1, e12^2 = -1
    # and R e1 R† rotates counterclockwise in e12 for positive angle θ around +z!).
    # Bit masks in VGA3: e1=1, e2=2, e3=4 -> e12=3, e13=5, e23=6
    nrm = math.sqrt(w * w + qx * qx + qy * qy + qz * qz)
    if nrm < _EPS:
        return None
    w, qx, qy, qz = w / nrm, qx / nrm, qy / nrm, qz / nrm
    return _clean_terms({0: w, 3: -qz, 5: qy, 6: -qx})


def ga_display(sig: CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> str:
    if not terms:
        return f"0({sig.display()})"
    parts: List[str] = []
    for m, c in terms:
        b = sig.blade_name(m)
        if m == 0:
            parts.append(f"{c:.6g}")
        elif abs(c - 1.0) <= 1e-12:
            parts.append(b)
        elif abs(c + 1.0) <= 1e-12:
            parts.append(f"-{b}")
        else:
            parts.append(f"{c:.6g}*{b}")
    return " + ".join(parts).replace("+ -", "- ")


# ---------------------------------------------------------------------------
# Exact Complexified Clifford Algebra C ⊗ Cl(p, q, r) over Q[i] (up to dim 26)
# ---------------------------------------------------------------------------

ExactTerms = Tuple[Tuple[int, CFrac], ...]


def _clean_exact(terms: Dict[int, CFrac]) -> ExactTerms:
    return tuple((m, c) for m, c in sorted(terms.items()) if not c.is_zero())


def ega_add_sub(ops: Sequence[str], mvs: Sequence[ExactTerms]) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    for m, c in mvs[0]:
        acc[m] = acc.get(m, CFRAC_ZERO) + c
    for op_s, terms in zip(ops, mvs[1:]):
        for m, c in terms:
            prev = acc.get(m, CFRAC_ZERO)
            acc[m] = (prev + c) if op_s == "+" else (prev - c)
    return _clean_exact(acc)


def ega_scale(terms: ExactTerms, s: CFrac) -> ExactTerms:
    if s.is_zero():
        return ()
    return _clean_exact({m: c * s for m, c in terms})


def ega_gp(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    for ma, ca in a:
        for mb, cb in b:
            s = blade_gp_sign(sig, ma, mb)
            if s != 0:
                prod = ca * cb if s == 1 else -(ca * cb)
                mc = ma ^ mb
                acc[mc] = acc.get(mc, CFRAC_ZERO) + prod
    return _clean_exact(acc)


def ega_wedge(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    dim = sig.dim
    for ma, ca in a:
        for mb, cb in b:
            if (ma & mb) == 0:
                s = _reorder_sign(ma, mb, dim)
                prod = ca * cb if s == 1 else -(ca * cb)
                mc = ma | mb
                acc[mc] = acc.get(mc, CFRAC_ZERO) + prod
    return _clean_exact(acc)


def ega_lcontract(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            if ga <= gb and (ma & mb) == ma:
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    prod = ca * cb if s == 1 else -(ca * cb)
                    mc = ma ^ mb
                    acc[mc] = acc.get(mc, CFRAC_ZERO) + prod
    return _clean_exact(acc)


def ega_rcontract(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            if gb <= ga and (ma & mb) == mb:
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    prod = ca * cb if s == 1 else -(ca * cb)
                    mc = ma ^ mb
                    acc[mc] = acc.get(mc, CFRAC_ZERO) + prod
    return _clean_exact(acc)


def ega_inner(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    acc: Dict[int, CFrac] = {}
    for ma, ca in a:
        ga = ma.bit_count()
        for mb, cb in b:
            gb = mb.bit_count()
            mc = ma ^ mb
            if mc.bit_count() == abs(ga - gb):
                s = blade_gp_sign(sig, ma, mb)
                if s != 0:
                    prod = ca * cb if s == 1 else -(ca * cb)
                    acc[mc] = acc.get(mc, CFRAC_ZERO) + prod
    return _clean_exact(acc)


def ega_reverse(terms: ExactTerms) -> ExactTerms:
    out: List[Tuple[int, CFrac]] = []
    for m, c in terms:
        k = m.bit_count()
        out.append((m, -c if ((k * (k - 1) // 2) & 1) else c))
    return tuple(out)


def ega_conj(sig: CliffordSig, terms: ExactTerms) -> ExactTerms:
    """Canonical Hermitian adjoint `M^†` in `C ⊗ Cl(p, q, r)`:
    reverses blades, conjugates `Q[i]` scalars, and flips each timelike (`e^2 = -1`)
    factor (`e_k^† = ε_k e_k`) so `(γ+)^† = γ-`, `H^† = H`, and `v0^† = v0` in all signatures!
    """
    out: List[Tuple[int, CFrac]] = []
    p = sig.p
    q_end = sig.p + sig.q
    for m, c in terms:
        k = m.bit_count()
        neg_parity = (k * (k - 1) // 2) & 1
        # Count timelike basis factors (indices in [p, p+q))
        t_bits = 0
        mm = m >> p
        for _ in range(q_end - p):
            t_bits += mm & 1
            mm >>= 1
        cc = c.conj()
        if (neg_parity ^ (t_bits & 1)) != 0:
            cc = -cc
        out.append((m, cc))
    return tuple(out)


def ega_involute(terms: ExactTerms) -> ExactTerms:
    return tuple((m, -c if (m.bit_count() & 1) else c) for m, c in terms)


def ega_grade(terms: ExactTerms, k: int) -> ExactTerms:
    return tuple((m, c) for m, c in terms if m.bit_count() == k)


def ega_scalar(terms: ExactTerms) -> CFrac:
    for m, c in terms:
        if m == 0:
            return c
    return CFRAC_ZERO


def ega_comm(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    """Associative Lie commutator `[A, B] = A*B - B*A`."""
    ab = ega_gp(sig, a, b)
    ba = ega_gp(sig, b, a)
    return ega_add_sub(["-"], [ab, ba])


def ega_anticomm(sig: CliffordSig, a: ExactTerms, b: ExactTerms) -> ExactTerms:
    """Associative anticommutator `{A, B} = A*B + B*A` (CAR: `{γ+, γ-} = 1`)."""
    ab = ega_gp(sig, a, b)
    ba = ega_gp(sig, b, a)
    return ega_add_sub(["+"], [ab, ba])


def ega_pow(sig: CliffordSig, terms: ExactTerms, k: int) -> Optional[ExactTerms]:
    one: ExactTerms = ((0, CFRAC_ONE),)
    if k == 0:
        return one
    base = terms
    exp_k = k
    if k < 0:
        inv_m = ega_inv(sig, terms)
        if inv_m is None:
            return None
        base = inv_m
        exp_k = -k
    acc = one
    cur = base
    while exp_k > 0:
        if exp_k & 1:
            acc = ega_gp(sig, acc, cur)
        exp_k >>= 1
        if exp_k > 0:
            cur = ega_gp(sig, cur, cur)
    return acc


def ega_inv(sig: CliffordSig, terms: ExactTerms) -> Optional[ExactTerms]:
    """Exact versor/blade inverse `M† / (M M†)` over Q[i]."""
    if not terms:
        return None
    rev = ega_reverse(terms)
    prod = ega_gp(sig, terms, rev)
    if len(prod) == 1 and prod[0][0] == 0 and not prod[0][1].is_zero():
        return ega_scale(rev, CFRAC_ONE / prod[0][1])
    return None


def ega_eigenval(sig: CliffordSig, op: ExactTerms, state: ExactTerms) -> Optional[CFrac]:
    """Check `op * state == λ * state` and return exact `λ ∈ Q[i]`, or `None` if not an eigenstate."""
    if not state:
        return None
    lhs = ega_gp(sig, op, state)
    if not lhs:
        return CFRAC_ZERO
    # Find ratio from first nonzero component of `state`
    m0, c0 = state[0]
    lhs_d = dict(lhs)
    if m0 not in lhs_d:
        return None
    lam = lhs_d[m0] / c0
    scaled = ega_scale(state, lam)
    return lam if scaled == lhs else None


def ega_witt_pair(
    sig: CliffordSig,
    ea: ExactTerms,
    eb: ExactTerms,
) -> Optional[Tuple[ExactTerms, ExactTerms, ExactTerms, ExactTerms]]:
    """Given two orthogonal unit basis vectors `(eA, eB)`:
    returns `(gamma_plus, gamma_minus, cartan_H, idempotent_v0)` satisfying:
      - `gamma_plus^2 = gamma_minus^2 = 0`
      - `{gamma_plus, gamma_minus} = gamma_plus*gamma_minus + gamma_minus*gamma_plus = 1`
      - `v0 = gamma_minus * gamma_plus` satisfies `v0^2 = v0`
      - `H * v0 = -1/2 * v0` and `H * (gamma_plus * v0) = +1/2 * (gamma_plus * v0)`.
    """
    if ega_anticomm(sig, ea, eb):
        return None
    a2 = ega_gp(sig, ea, ea)
    b2 = ega_gp(sig, eb, eb)
    if not (len(a2) == 1 and a2[0][0] == 0 and len(b2) == 1 and b2[0][0] == 0):
        return None
    sa, sb = a2[0][1], b2[0][1]
    half = CFrac(Fraction(1, 2))
    # Euclidean pair (+1, +1)
    if sa == CFRAC_ONE and sb == CFRAC_ONE:
        i_eb = ega_scale(eb, CFRAC_I)
        gp_op = ega_scale(ega_add_sub(["+"], [ea, i_eb]), half)
        gm_op = ega_scale(ega_add_sub(["-"], [ea, i_eb]), half)
        eab = ega_gp(sig, ea, eb)
        h_op = ega_scale(eab, CFrac(Fraction(0), Fraction(-1, 2)))  # -i/2 eA eB
        v0 = ega_gp(sig, gm_op, gp_op)
        return gp_op, gm_op, h_op, v0
    # Lorentz pair (+1, -1) or (-1, +1)
    if (sa == CFRAC_ONE and sb == -CFRAC_ONE) or (sa == -CFRAC_ONE and sb == CFRAC_ONE):
        pos_v, neg_v = (ea, eb) if sa == CFRAC_ONE else (eb, ea)
        gp_op = ega_scale(ega_add_sub(["+"], [pos_v, neg_v]), half)
        gm_op = ega_scale(ega_add_sub(["-"], [pos_v, neg_v]), half)
        epn = ega_gp(sig, pos_v, neg_v)
        h_op = ega_scale(epn, CFrac(Fraction(-1, 2)))  # -1/2 e_+ e_-
        v0 = ega_gp(sig, gm_op, gp_op)
        return gp_op, gm_op, h_op, v0
    # Negative Euclidean pair (-1, -1)
    if sa == -CFRAC_ONE and sb == -CFRAC_ONE:
        i_eb = ega_scale(eb, CFRAC_I)
        gp_op = ega_scale(ega_add_sub(["+"], [ea, i_eb]), CFrac(Fraction(0), Fraction(1, 2)))
        gm_op = ega_scale(ega_add_sub(["-"], [ea, i_eb]), CFrac(Fraction(0), Fraction(1, 2)))
        eab = ega_gp(sig, ea, eb)
        h_op = ega_scale(eab, CFrac(Fraction(0), Fraction(1, 2)))
        v0 = ega_gp(sig, gm_op, gp_op)
        return gp_op, gm_op, h_op, v0
    return None


def ega_display(sig: CliffordSig, terms: ExactTerms) -> str:
    if not terms:
        return f"0({sig.display()})"
    parts: List[str] = []
    for m, c in terms:
        b = sig.blade_name(m)
        if m == 0:
            parts.append(c.display())
        elif c == CFRAC_ONE:
            parts.append(b)
        elif c == -CFRAC_ONE:
            parts.append(f"-{b}")
        else:
            parts.append(f"{c.display()}*{b}")
    return " + ".join(parts).replace("+ -", "- ")


def ega_to_latex(sig: CliffordSig, terms: ExactTerms) -> str:
    if not terms:
        return "0"
    parts: List[str] = []
    for m, c in terms:
        b = sig.blade_latex(m)
        if m == 0:
            parts.append(c.to_latex())
        elif c == CFRAC_ONE:
            parts.append(b)
        elif c == -CFRAC_ONE:
            parts.append(f"-{b}")
        else:
            parts.append(f"{c.to_latex()} {b}")
    return " + ".join(parts).replace("+ -", "- ")
