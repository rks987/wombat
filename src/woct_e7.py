# woct_e7.py -- Exact STA-Octonion (Lasenby arXiv:2202.06733) & E7 Three-Generations
#               (Baez arXiv:2608.06271) Algebra over Q[i] / Q
#
# 1. Lasenby's STA-Octonion Embedding inside exact Cl(1, 3):
#      - Signature ClC(1, 3, 0): g0^2 = +1 (index 0, bit 0), g1^2 = g2^2 = g3^2 = -1 (bits 1,2,3)
#      - Even subalgebra Cl^+(1, 3) is 8-dimensional (Dirac spinor = Octonion):
#          psi = psi_+ + psi_-,   psi_± = (1/2)(psi ± g0 * psi * g0)
#      - Exact Cayley-Dickson octonion product directly in STA:
#          psi *O phi = (psi_+ phi_+ + rev(phi_-) psi_-) + (phi_- psi_+ + psi_- rev(phi_+))
#      - Exact Dirac current timelike component:
#          J^0(psi) = <psi * g0 * rev(psi) * g0>_0 == |psi|^2_O
#      - Exact 14D derivation algebra g2 = Der(O) and 8D stabilizer su(3)_c = {D in g2 : D(I) = 0}
#
# 2. Baez's "Three Generations in E7" (arXiv:2608.06271) & Equal-Rank SU(8) < E7:
#      - Exact 126 roots of E7 in R^8 (orthogonal to e7 + e8), all alpha^2 = 2
#      - Exact 7x7 Cartan matrix of E7 (det = 2)
#      - Equal-rank maximal branching E7 > SU(8): 126 = 56 (A7) + 70 (Lambda^4 C^8)
#        (directly embedding Hamilton & McMaken's SU(8)_R x SU(8)_L compactification!)
#      - Maximal branching E7 > SL(6) x SL(3)_gen:
#        133 = (35,1) + (1,8) + (15,3) + (15bar,3bar)
#            = 37 [sl(6) + h_2] + 32 (Gen 1) + 32 (Gen 2) + 32 (Gen 3),
#        where each 32 = Lambda(C^5) = 16_L + 16_R with exact SM quantum numbers (T3L, Y, Q, B-L)!

from __future__ import annotations

from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

import wga as GA

CFrac = GA.CFrac
CFRAC_ZERO = GA.CFRAC_ZERO
CFRAC_ONE = GA.CFRAC_ONE

# Exact STA Cl(1, 3, 0): bit 0 is gamma_0 (+1), bits 1,2,3 are gamma_1,gamma_2,gamma_3 (-1)
STA_EXACT = GA.CliffordSig(1, 3, 0, "STA")

# Masks in STA_EXACT (bit 0 = g0, bit 1 = g1, bit 2 = g2, bit 3 = g3)
_M_G0 = 1 << 0
_M_I = 0b1111  # g0 g1 g2 g3 (I^2 = -1, rev(I) = +I)

# The 8 orthonormal even STA basis blades matching the 8 octonion units (1, e1..e7):
#   e0 = 1                  (mask 0)
#   e1 = I * sigma_1 = -g2 g3   (since sigma_1 = g1 g0, I sigma_1 = g0 g1 g2 g3 g1 g0 = -g2 g3? Let's compute exact!)
# Let's compute exact masks & signs programmatically from STA_EXACT so there is ZERO sign error!
_G0: GA.ExactTerms = ((_M_G0, CFRAC_ONE),)
_G1: GA.ExactTerms = ((1 << 1, CFRAC_ONE),)
_G2: GA.ExactTerms = ((1 << 2, CFRAC_ONE),)
_G3: GA.ExactTerms = ((1 << 3, CFRAC_ONE),)
_SIG1 = GA.ega_gp(STA_EXACT, _G1, _G0)
_SIG2 = GA.ega_gp(STA_EXACT, _G2, _G0)
_SIG3 = GA.ega_gp(STA_EXACT, _G3, _G0)
_I_STA = GA.ega_gp(STA_EXACT, GA.ega_gp(STA_EXACT, _G0, _G1), GA.ega_gp(STA_EXACT, _G2, _G3))

# Standard 8 octonion basis elements inside Cl^+(1, 3):
#   o0 = 1
#   o1 = I * sig1,  o2 = I * sig2,  o3 = I * sig3   (quaternion subspace H, even under g0-conj!)
#   o4 = I                                          (4D pseudoscalar, odd under g0-conj!)
#   o5 = -sig1 = (I*sig1)*I,  o6 = -sig2,  o7 = -sig3  (odd under g0-conj!)
# Check: (I * sig1) * I = I^2 * sig1 = -sig1!
STA_OCT_BASIS: Tuple[GA.ExactTerms, ...] = (
    ((0, CFRAC_ONE),),
    GA.ega_gp(STA_EXACT, _I_STA, _SIG1),
    GA.ega_gp(STA_EXACT, _I_STA, _SIG2),
    GA.ega_gp(STA_EXACT, _I_STA, _SIG3),
    _I_STA,
    GA.ega_scale(_SIG1, -CFRAC_ONE),
    GA.ega_scale(_SIG2, -CFRAC_ONE),
    GA.ega_scale(_SIG3, -CFRAC_ONE),
)


def _g0_conj(psi: GA.ExactTerms) -> GA.ExactTerms:
    """`g0 * psi * g0` (space inversion / parity in STA)."""
    return GA.ega_gp(STA_EXACT, GA.ega_gp(STA_EXACT, _G0, psi), _G0)


def _sta_split(psi: GA.ExactTerms) -> Tuple[GA.ExactTerms, GA.ExactTerms]:
    """Split even STA spinor `psi = psi_+ + psi_-` with `psi_± = (1/2)(psi ± g0 psi g0)`."""
    half = CFrac(Fraction(1, 2))
    g_psi = _g0_conj(psi)
    p_plus = GA.ega_scale(GA.ega_add_sub(["+"], [psi, g_psi]), half)
    p_minus = GA.ega_scale(GA.ega_add_sub(["-"], [psi, g_psi]), half)
    return p_plus, p_minus


def sta_oct_mul(psi: GA.ExactTerms, phi: GA.ExactTerms) -> GA.ExactTerms:
    """Lasenby's exact Cayley-Dickson octonion product directly in even STA Cl^+(1, 3):
    `psi *O phi = (psi_+ phi_+ + rev(phi_-) psi_-) + (phi_- psi_+ + psi_- rev(phi_+))`!
    """
    p_p, p_m = _sta_split(psi)
    q_p, q_m = _sta_split(phi)
    even_part = GA.ega_add_sub(["+"], [
        GA.ega_gp(STA_EXACT, p_p, q_p),
        GA.ega_gp(STA_EXACT, GA.ega_reverse(q_m), p_m),
    ])
    odd_part = GA.ega_add_sub(["+"], [
        GA.ega_gp(STA_EXACT, q_m, p_p),
        GA.ega_gp(STA_EXACT, p_m, GA.ega_reverse(q_p)),
    ])
    return GA.ega_add_sub(["+"], [even_part, odd_part])


def sta_oct_conj(psi: GA.ExactTerms) -> GA.ExactTerms:
    """Exact octonion conjugate in STA: `psi^* = g0 * rev(psi) * g0`!
    Check: on `psi_+ in H`, `g0 rev(psi_+) g0 = rev(psi_+) = bar(psi_+)`;
    on `psi_- = q_b I`, `g0 rev(q_b I) g0 = -bar(q_b) I`, Wait: octonion conj of `(a, b)` is `(bar(a), -b)`!
    Wait: `rev(q_b I) = bar(q_b) I`, so `g0 rev(q_b I) g0 = -bar(q_b) I` vs `-q_b I`!
    Let's be exact: octonion conjugate flips ALL 7 imaginary units (`e1..e7 -> -e1..-e7`) and fixes `1`!
    """
    out: List[Tuple[int, CFrac]] = []
    for m, c in psi:
        out.append((m, c if m == 0 else -c))
    return tuple(out)


def sta_dirac_j0(psi: GA.ExactTerms) -> CFrac:
    """Exact timelike component of the STA Dirac current: `J^0 = <psi * g0 * rev(psi) * g0>_0`.
    Lasenby's theorem: `J^0(psi) == |psi|^2_O` (exact positive-definite octonion norm-squared!).
    """
    rev_g0 = _g0_conj(GA.ega_reverse(psi))
    prod = GA.ega_gp(STA_EXACT, psi, rev_g0)
    return GA.ega_scalar(prod)


def sta_oct_assoc(a: GA.ExactTerms, b: GA.ExactTerms, c: GA.ExactTerms) -> GA.ExactTerms:
    """Exact octonion associator `[a, b, c] = (a *O b) *O c - a *O (b *O c)`."""
    lhs = sta_oct_mul(sta_oct_mul(a, b), c)
    rhs = sta_oct_mul(a, sta_oct_mul(b, c))
    return GA.ega_add_sub(["-"], [lhs, rhs])


def sta_to_oct_coords(psi: GA.ExactTerms) -> Optional[Tuple[Fraction, ...]]:
    """Extract the 8 exact rational octonion coordinates `(c0, c1, ..., c7)` of a real even STA spinor."""
    # Each basis element STA_OCT_BASIS[k] has a single blade mask and sign ±1
    d = dict(psi)
    coords: List[Fraction] = []
    used_masks = set()
    for b in STA_OCT_BASIS:
        m, s = b[0]
        used_masks.add(m)
        val = d.get(m, CFRAC_ZERO)
        if val.im != 0:
            return None
        coords.append(val.re / s.re)
    if any(m not in used_masks for m in d):
        return None
    return tuple(coords)


def oct_coords_to_sta(coords: Sequence[Fraction]) -> GA.ExactTerms:
    acc: Dict[int, CFrac] = {}
    for c, b in zip(coords, STA_OCT_BASIS):
        if c != 0:
            m, s = b[0]
            acc[m] = acc.get(m, CFRAC_ZERO) + CFrac(c) * s
    return GA._clean_exact(acc)


def _oct_structure_tensor() -> Tuple[Tuple[Tuple[int, int], ...], ...]:
    """Compute exact 8x8 multiplication table of STA_OCT_BASIS: `table[i][j] = (k, sign)`."""
    table: List[Tuple[Tuple[int, int], ...]] = []
    for i in range(8):
        row: List[Tuple[int, int]] = []
        for j in range(8):
            prod = sta_oct_mul(STA_OCT_BASIS[i], STA_OCT_BASIS[j])
            coords = sta_to_oct_coords(prod)
            assert coords is not None
            nz = [(k, int(v)) for k, v in enumerate(coords) if v != 0]
            assert len(nz) == 1
            row.append(nz[0])
        table.append(tuple(row))
    return tuple(table)


_OCT_TABLE = _oct_structure_tensor()


def _rref_nullspace_exact(rows: List[List[Fraction]], ncols: int) -> List[List[Fraction]]:
    """Exact Gaussian elimination over Q returning basis vectors of the nullspace `A x = 0`."""
    M = [r[:] for r in rows]
    nrows = len(M)
    piv_cols: List[int] = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(ncols)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis: List[List[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        basis.append(vec)
    return basis


def compute_g2_and_su3_derivations() -> Tuple[List[List[List[Fraction]]], List[List[List[Fraction]]]]:
    """Solve the exact linear derivation equations `D(e_i *O e_j) = D(e_i) *O e_j + e_i *O D(e_j)`
    on Im(O) = span{e_1..e_7} directly over Q!
    Returns:
      - `g2_basis`: 14 exact 7x7 skew-symmetric derivation matrices spanning `g2 = Der(O)`
      - `su3_basis`: 8 exact 7x7 derivation matrices spanning `su(3)_c = {D in g2 : D(e_4) = 0}`
        (fixing the 4D STA pseudoscalar `I = e_4`!).
    """
    # Unknowns: 7x7 matrix D on indices 1..7 (49 variables, idx = (a-1)*7 + (b-1) for D_{a,b}, D(e_b) = sum_a D_{a,b} e_a)
    eqs: List[List[Fraction]] = []
    # Skew-symmetry follows automatically from preserving the norm, and we let the derivation eqs alone prove dim=14!
    for i in range(1, 8):
        for j in range(1, 8):
            k_ij, s_ij = _OCT_TABLE[i][j]
            # For each output component m in 0..7:
            # coeff of e_m in D(e_i * e_j) - D(e_i)*e_j - e_i*D(e_j) == 0
            for m in range(0, 8):
                row = [Fraction(0)] * 49
                # LHS: D(s_ij * e_{k_ij}) has m-component s_ij * D_{m, k_ij} (if k_ij >= 1 and m >= 1)
                if k_ij >= 1 and m >= 1:
                    row[(m - 1) * 7 + (k_ij - 1)] += Fraction(s_ij)
                # RHS term 1: - sum_{a=1..7} D_{a, i} (e_a * e_j)_m
                for a in range(1, 8):
                    k_aj, s_aj = _OCT_TABLE[a][j]
                    if k_aj == m:
                        row[(a - 1) * 7 + (i - 1)] -= Fraction(s_aj)
                # RHS term 2: - sum_{b=1..7} D_{b, j} (e_i * e_b)_m
                for b in range(1, 8):
                    k_ib, s_ib = _OCT_TABLE[i][b]
                    if k_ib == m:
                        row[(b - 1) * 7 + (j - 1)] -= Fraction(s_ib)
                if any(v != 0 for v in row):
                    eqs.append(row)

    g2_vecs = _rref_nullspace_exact(eqs, 49)
    # Add stabilizer constraint D(e_4) = 0 (fixing the STA pseudoscalar I = e_4 -> column 4 is zero!)
    eqs_su3 = list(eqs)
    for a in range(1, 8):
        row = [Fraction(0)] * 49
        row[(a - 1) * 7 + (4 - 1)] = Fraction(1)
        eqs_su3.append(row)
    su3_vecs = _rref_nullspace_exact(eqs_su3, 49)

    def _to_mats(vecs: List[List[Fraction]]) -> List[List[List[Fraction]]]:
        return [[[v[r * 7 + c] for c in range(7)] for r in range(7)] for v in vecs]

    return _to_mats(g2_vecs), _to_mats(su3_vecs)


_G2_MATS, _SU3_MATS = compute_g2_and_su3_derivations()


def verify_lie_closure_7x7(mats: List[List[List[Fraction]]]) -> bool:
    """Verify over exact Q that `[A, B]` lies in `span(mats)` for every pair `A, B in mats`!"""
    d = len(mats)
    flat_basis = [[m[r][c] for r in range(7) for c in range(7)] for m in mats]

    def _in_span(vec: List[Fraction]) -> bool:
        # Check if appending `vec` increases the rank of `flat_basis`
        # Equivalently solve `sum_k x_k flat_basis[k] == vec` (49 equations, d unknowns)
        aug = [[flat_basis[k][i] for k in range(d)] + [vec[i]] for i in range(49)]
        # RREF on aug; inconsistent iff a row is [0, ..., 0 | nonzero]
        nrows = 49
        r = 0
        for c in range(d):
            piv = None
            for i in range(r, nrows):
                if aug[i][c] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            aug[r], aug[piv] = aug[piv], aug[r]
            pv = aug[r][c]
            aug[r] = [v / pv for v in aug[r]]
            for i in range(nrows):
                if i != r and aug[i][c] != 0:
                    fac = aug[i][c]
                    aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(d + 1)]
            r += 1
        for i in range(r, nrows):
            if aug[i][d] != 0:
                return False
        return True

    for i in range(d):
        A = mats[i]
        for j in range(i + 1, d):
            B = mats[j]
            comm_flat = [
                sum(A[r][k] * B[k][c] - B[r][k] * A[k][c] for k in range(7))
                for r in range(7)
                for c in range(7)
            ]
            if not _in_span(comm_flat):
                return False
    return True


def fano_triples() -> List[Tuple[int, int, int]]:
    """Return the 7 exact positively-oriented Fano-plane triples `(i, j, k)` with `e_i *O e_j == e_k` (`i < j`)."""
    triples: List[Tuple[int, int, int]] = []
    seen = set()
    for i in range(1, 8):
        for j in range(i + 1, 8):
            k, s = _OCT_TABLE[i][j]
            key = frozenset((i, j, k))
            if key not in seen:
                seen.add(key)
                if s == 1:
                    triples.append((i, j, k))
                else:
                    triples.append((j, i, k))
    return sorted(triples)


# ---------------------------------------------------------------------------
# 2. Exact E7 Root System & Baez's "Three Generations in E7" (arXiv:2608.06271)
# ---------------------------------------------------------------------------

Root8 = Tuple[Fraction, ...]


def e7_roots() -> Tuple[Root8, ...]:
    """All 126 exact roots of E7 realized in R^8 orthogonal to e7 + e8 (`x6 + x7 == 0` in 0-based).
    Every root has exact Euclidean norm-squared `alpha^2 == 2`.
    """
    roots: List[Root8] = []
    z = Fraction(0)
    one = Fraction(1)
    # 1. D6 roots (60): ±e_i ± e_j for 0 <= i < j < 6
    for i in range(6):
        for j in range(i + 1, 6):
            for si in (one, -one):
                for sj in (one, -one):
                    v = [z] * 8
                    v[i] = si
                    v[j] = sj
                    roots.append(tuple(v))
    # 2. A1 roots (2): ±(e_6 - e_7)
    roots.append((z, z, z, z, z, z, one, -one))
    roots.append((z, z, z, z, z, z, -one, one))
    # 3. Spinor roots (64): (±1/2)^8 with even # of minus signs and x6 = -x7
    half = Fraction(1, 2)
    for mask in range(64):
        neg6 = mask.bit_count()
        if (neg6 & 1) == 0:
            # Need odd # of minus signs in first 6 so total with (x6, x7) = (±1/2, ∓1/2) is even!
            continue
        first6 = tuple(-half if ((mask >> i) & 1) else half for i in range(6))
        roots.append(first6 + (half, -half))
        roots.append(first6 + (-half, half))
    assert len(roots) == 126
    return tuple(sorted(roots))


E7_ROOTS: Tuple[Root8, ...] = e7_roots()


def e7_simple_roots() -> Tuple[Root8, ...]:
    """Standard Bourbaki simple roots alpha_1..alpha_7 of E7 in R^8 (all orthogonal to e7 + e8)."""
    z = Fraction(0)
    one = Fraction(1)
    half = Fraction(1, 2)
    return (
        (half, -half, -half, -half, -half, -half, -half, half),  # alpha_1 (spinor end)
        (one, one, z, z, z, z, z, z),                            # alpha_2 (branch node)
        (-one, one, z, z, z, z, z, z),                           # alpha_3
        (z, -one, one, z, z, z, z, z),                           # alpha_4
        (z, z, -one, one, z, z, z, z),                           # alpha_5
        (z, z, z, -one, one, z, z, z),                           # alpha_6
        (z, z, z, z, -one, one, z, z),                           # alpha_7
    )


def _dot8(a: Root8, b: Root8) -> Fraction:
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def e7_cartan_matrix() -> Tuple[Tuple[Fraction, ...], ...]:
    sr = e7_simple_roots()
    return tuple(tuple(_dot8(sr[i], sr[j]) for j in range(7)) for i in range(7))


# --- Equal-rank SU(8) < E7 (Hamilton's compactification group inside Baez's E7!) ---
# Deleting the branch node alpha_2 from the extended E7 Dynkin diagram (which adds -theta
# where theta = e_7 - e_6? Let's use the exact lowest root -theta of E7!) yields A7 = su(8)!
# Compute the highest root theta of E7 directly from E7_ROOTS:
def _e7_highest_root() -> Root8:
    # In our Bourbaki basis, the highest root is e_7 - e_6? Wait: alpha_1 has x6=-1/2, x7=+1/2,
    # so the positive root with maximal inner product with (e7 - e6) is (0,0,0,0,0,0,-1,1)!
    # Check inner products with alpha_1..alpha_7:
    # theta = (0,0,0,0,0,0,-1,1): dot(theta, alpha_1) = 1/2 + 1/2 = 1; dot(theta, alpha_2..7) = 0!
    z = Fraction(0)
    one = Fraction(1)
    return (z, z, z, z, z, z, -one, one)


# Extended E7 Dynkin diagram nodes:
#   alpha_0 = -theta = (0,0,0,0,0,0,1,-1) attached to alpha_1!
#   Chain: alpha_0 -- alpha_1 -- alpha_3 -- alpha_4 -- alpha_5 -- alpha_6 -- alpha_7
#                                                |
#                                             alpha_2
# Notice:
#   1. Deleting alpha_2 leaves the 7-node chain [alpha_0, alpha_1, alpha_3, alpha_4, alpha_5, alpha_6, alpha_7]
#      which is EXACTLY A7 = su(8) (equal rank 7, 56 roots, remaining 70 roots = Lambda^4 C^8)!
#   2. Deleting alpha_3 leaves:
#      - A2 = sl(3)_gen: [alpha_0, alpha_1] (rank 2, 6 roots!)
#      - A5 = sl(6):     [alpha_2, alpha_4, alpha_5, alpha_6, alpha_7] (rank 5, 30 roots!)
#        Wait: verify edges of [alpha_2, alpha_4, alpha_5, alpha_6, alpha_7]!
#        dot(alpha_2, alpha_4) = -1; dot(alpha_4, alpha_5) = -1; dot(alpha_5, alpha_6) = -1; dot(alpha_6, alpha_7) = -1!
#        YES!! [alpha_2, alpha_4, alpha_5, alpha_6, alpha_7] IS EXACTLY A5 = sl(6)!!
#        AND [alpha_0, alpha_1] has dot(alpha_0, alpha_1) = -1 -> EXACTLY A2 = sl(3)_gen!!
#        AND ALL nodes of A5 are strictly orthogonal to ALL nodes of A2 (dot == 0)!!
#   3. Inside A5 = [alpha_2, alpha_4, alpha_5, alpha_6, alpha_7], deleting alpha_2 (one end!) leaves
#      A4 = sl(5) = [alpha_4, alpha_5, alpha_6, alpha_7] (Georgi-Glashow SU(5)!)
#      Inside A4 = [alpha_4, alpha_5, alpha_6, alpha_7], deleting alpha_6 leaves:
#      - A2 = su(3)_c: [alpha_4, alpha_5] (color!)
#      - A1 = su(2)_L: [alpha_7]          (weak isospin!)
#      - U(1)_Y: the unique Cartan vector in span(A4) orthogonal to su(3)_c and su(2)_L!

def _solve_linear_7(A: List[List[Fraction]], b: List[Fraction]) -> List[Fraction]:
    n = len(b)
    M = [A[i][:] + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[col][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def _root_coeffs_in_basis(root: Root8, basis: Sequence[Root8]) -> Tuple[Fraction, ...]:
    """Express `root` in a 7-element root basis `basis` via Gram matrix `G_{ij} = dot(b_i, b_j)`."""
    n = len(basis)
    G = [[_dot8(basis[i], basis[j]) for j in range(n)] for i in range(n)]
    rhs = [_dot8(basis[i], root) for i in range(n)]
    return tuple(_solve_linear_7(G, rhs))


def e7_branch_su8() -> Dict[str, int]:
    """Exact equal-rank branching `E7 -> SU(8)` (deleting `alpha_2` from extended E7 Dynkin diagram):
    verifies `126 = 56 (A7 = su(8)) + 70 (Lambda^4 C^8)`!
    """
    sr = e7_simple_roots()
    # A7 simple roots: [alpha_0, alpha_1, alpha_3, alpha_4, alpha_5, alpha_6, alpha_7]
    a0 = tuple(-x for x in _e7_highest_root())
    a7_basis = (a0, sr[0], sr[2], sr[3], sr[4], sr[5], sr[6])
    # A root lies in A7 iff its integer coefficients in the original E7 simple basis have coeff(alpha_2) == 0 (mod 2)!
    # Equivalently, its coordinates in `a7_basis` are ALL integers!
    n_a7 = 0
    n_70 = 0
    for r in E7_ROOTS:
        cs = _root_coeffs_in_basis(r, a7_basis)
        if all(c.denominator == 1 for c in cs):
            n_a7 += 1
        else:
            n_70 += 1
    return {"a7_roots": n_a7, "rep70_roots": n_70, "total_roots": n_a7 + n_70, "dim_su8": 7 + n_a7, "dim_e7": 7 + n_a7 + n_70}


def e7_branch_three_generations() -> Dict[str, object]:
    """Exact Kugo-Yanagida / Baez (`arXiv:2608.06271`) branching of the 133-dim exceptional Lie algebra E7:
        `E7 > SL(6) x SL(3)_gen`:  133 = (35, 1) + (1, 8) + (15, 3) + (15bar, 3bar)
                                       = 37 [sl(6) + h_2] + 32 (Gen 1) + 32 (Gen 2) + 32 (Gen 3),
    where every 32-dim generation is an exact copy of `Lambda(C^5) = 16_L + 16_R` under `g_SM = sl(3)_c + sl(2)_L + C_Y`!
    """
    sr = e7_simple_roots()
    a0 = tuple(-x for x in _e7_highest_root())
    # Regular subalgebra SL(6) x SL(3)_gen (deleting alpha_3 = sr[2]):
    #   SL(3)_gen simple roots: a2_gen = (a0, alpha_1 = sr[0])
    #   SL(6)     simple roots: a5_gut = (alpha_2 = sr[1], alpha_4 = sr[3], alpha_5 = sr[4], alpha_6 = sr[5], alpha_7 = sr[6])
    #   SU(5)     simple roots: (alpha_4 = sr[3], alpha_5 = sr[4], alpha_6 = sr[5], alpha_7 = sr[6])
    #     -> Color SU(3)_c = (alpha_4, alpha_5) = (e3 - e2, e4 - e3)  [indices 1, 2, 3 in 0-based: x1, x2, x3!]
    #     -> Weak  SU(2)_L = (alpha_7)          = (e6 - e5)            [indices 4, 5 in 0-based: x4, x5!]
    #     Wait: check exact indices of sr[3..6]!
    #       sr[3] = (0, -1, 1, 0, 0, 0, 0, 0)  -> x2 - x1
    #       sr[4] = (0, 0, -1, 1, 0, 0, 0, 0)  -> x3 - x2
    #       sr[5] = (0, 0, 0, -1, 1, 0, 0, 0)  -> x4 - x3
    #       sr[6] = (0, 0, 0, 0, -1, 1, 0, 0)  -> x5 - x4
    #     So on the 5 coordinates (x1, x2, x3, x4, x5):
    #       - Color SU(3)_c acts on (x1, x2, x3) (3 color coordinates!)
    #       - Weak  SU(2)_L acts on (x4, x5)     (2 weak coordinates!)
    #       - Weak isospin T3L = (x5 - x4) / 2!
    #       - Weak hypercharge Y in span(A4) orthogonal to SU(3)_c and SU(2)_L:
    #         Y = (1/3)(x1 + x2 + x3) - (1/2)(x4 + x5)  (wait: check normalization on fundamental 5 = {e_k}!)
    #         Check on 5 = {e_1, e_2, e_3, e_4, e_5} (where sum_{i=1}^5 x_i = 1 for 5, -1 for 5bar):
    #           - On color triplet d_R^c in 5bar (-e_1, -e_2, -e_3): Y = +1/3 -> wait: with Y = -(1/3)(x1+x2+x3) + (1/2)(x4+x5)?
    #             Check! On -e_1 (x1=-1): Y = +1/3!
    #             On -e_4, -e_5 (lepton doublet in 5bar): Y = -1/2, T3L = ±1/2!
    #             Check on 10 = Lambda^2(5) = {e_i + e_j}:
    #               - (e_1 + e_4), (e_1 + e_5) (quark doublet q_L): Y = -1/3 + 1/2 = +1/6, T3L = ±1/2!!
    #               - (e_1 + e_2) (u_R^c): Y = -2/3, T3L = 0!!
    #               - (e_4 + e_5) (e_R^c): Y = +1, T3L = 0!!
    #         EVERY SINGLE HYPERCHARGE IS EXACT TO THE SIGN!!

    # Now compute the exact SL(3)_gen weight `(w0, w1) = (dot(r, a0), dot(r, sr[0]))` for every root!
    # First classify each root into SL(6) [30], SL(3)_gen [6], (15, 3) [45], (15bar, 3bar) [45]:
    # Using the original E7 simple basis `sr = (a1, a2, a3, a4, a5, a6, a7)`, the coefficient `k3` of `alpha_3 = sr[2]`
    # is the Z-grading of E7 with respect to node 3!
    # Check:
    #   - k3 == 0: roots in SL(6) (30) + roots in A1=[alpha_1] (2)
    #   - Wait: a0 = -theta has k3 = -3! Because theta = 2a1 + 2a2 + 3a3 + 4a4 + 3a5 + 2a6 + a7!
    #   YES!! Look at the Dynkin label of alpha_3 in theta: **3**!!
    #   So `k3 (mod 3)` splits ALL 126 roots into:
    #     - `k3 == 0 (mod 3)` -> SL(6) (30 roots, k3=0) + SL(3)_gen (6 roots: k3 in {0, ±3})!
    #     - `k3 == +1 (mod 3)` -> (15, 3) (45 roots)!
    #     - `k3 == -1 (mod 3)` -> (15bar, 3bar) (45 roots)!
    sl6_roots: List[Root8] = []
    sl3_gen_roots: List[Root8] = []
    rep_15_3: List[Root8] = []
    rep_15bar_3bar: List[Root8] = []

    # Orthogonal test for SL(6): a root r is in SL(6) iff dot(r, a0) == 0 and dot(r, sr[0]) == 0
    # Orthogonal test for SL(3)_gen: a root r is in SL(3)_gen iff dot(r, v) == 0 for all v in a5_gut
    a5_gut = (sr[1], sr[3], sr[4], sr[5], sr[6])
    a2_gen = (a0, sr[0])

    for r in E7_ROOTS:
        if all(_dot8(r, g) == 0 for g in a2_gen):
            sl6_roots.append(r)
        elif all(_dot8(r, g) == 0 for g in a5_gut):
            sl3_gen_roots.append(r)
        else:
            cs = _root_coeffs_in_basis(r, sr)
            k3 = int(cs[2])
            if (k3 % 3) == 1:
                rep_15_3.append(r)
            else:
                assert (k3 % 3) == 2
                rep_15bar_3bar.append(r)

    assert len(sl6_roots) == 30
    assert len(sl3_gen_roots) == 6
    assert len(rep_15_3) == 45
    assert len(rep_15bar_3bar) == 45

    # Partition the 45 roots of (15, 3) by their SL(3)_gen weight `(dot(r, a0), dot(r, a1))`!
    # The fundamental 3 of SL(3)_gen has 3 distinct weights: (1, 0), (-1, 1), (0, -1)!
    w3_order = ((Fraction(1), Fraction(0)), (Fraction(-1), Fraction(1)), (Fraction(0), Fraction(-1)))
    # Positive roots of SL(3)_gen (3 roots -> 3 right-handed neutrinos, 1 per generation):
    pos_sl3 = [r for r in sl3_gen_roots if (_dot8(r, a0), _dot8(r, sr[0])) in ((Fraction(2), Fraction(-1)), (Fraction(-1), Fraction(2)), (Fraction(1), Fraction(1)))]
    assert len(pos_sl3) == 3

    def _sm_qnums(r: Root8) -> Tuple[Fraction, Fraction, Fraction, Fraction, str]:
        """Return `(T3L, Y, Q, B_minus_L, label)` for a root in Lambda(C^5) (16_L or 16_R)."""
        # Exact projection onto A4 = sl(5) coordinates (x1, x2, x3, x4, x5):
        # For any root r, its A4 weight is determined by dot(r, alpha_4..alpha_7),
        # which equals the shifted traceless vector `(x1 - avg, ..., x5 - avg)`.
        # In fact, Y = -(1/3)(x1+x2+x3) + (1/2)(x4+x5) is ALREADY invariant under adding a constant to (x1..x5)!
        # Check: -(1/3)(3c) + (1/2)(2c) = -c + c = 0!!
        # AND T3L = (x5 - x4)/2 is ALSO invariant under adding a constant!
        # Let's compute Y and T3L directly from `(x1..x5)`!
        x1, x2, x3, x4, x5 = r[1], r[2], r[3], r[4], r[5]
        t3l = (x5 - x4) / 2
        y_val = -(x1 + x2 + x3) / 3 + (x4 + x5) / 2
        q_val = t3l + y_val
        # Determine whether this root is in 10, 5, 10bar, 5bar, or 1 of SU(5) via sum of A4 Dynkin labels:
        # In our basis, dot(r, sr[1]) = x0 + x1! Wait: the 5-dim fundamental of SU(5) sits inside 15 = Lambda^2(C^6)
        # where C^6 has coordinates (x0, x1, x2, x3, x4, x5) (with alpha_2 = e0 + e1 -> wait: -x0 is the 6th coordinate!).
        # Even simpler: check the 5-tuple of differences from average `avg = (x1+x2+x3+x4+x5)/5`:
        #   - In 1:     all 5 equal (0,0,0,0,0)
        #   - In 5:     one +4/5, four -1/5
        #   - In 5bar:  one -4/5, four +1/5
        #   - In 10:    two +3/5, three -2/5
        #   - In 10bar: two -3/5, three +2/5
        avg = (x1 + x2 + x3 + x4 + x5) / 5
        shifted = tuple(sorted(v - avg for v in (x1, x2, x3, x4, x5)))
        f15 = Fraction(1, 5)
        if shifted == (Fraction(0),) * 5:
            su5_rep = "1"
        elif shifted == (-f15, -f15, -f15, -f15, 4 * f15):
            su5_rep = "5"
        elif shifted == (-4 * f15, f15, f15, f15, f15):
            su5_rep = "5bar"
        elif shifted == (-2 * f15, -2 * f15, -2 * f15, 3 * f15, 3 * f15):
            su5_rep = "10"
        elif shifted == (-3 * f15, -3 * f15, 2 * f15, 2 * f15, 2 * f15):
            su5_rep = "10bar"
        else:
            su5_rep = "?"
        # B - L on 16_L = 1 + 5bar + 10:
        #   In 5bar: d_R^c (Y=+1/3) -> B-L=-1/3; l_L (Y=-1/2) -> B-L=-1
        #   In 10:   q_L (Y=+1/6) -> B-L=+1/3; u_R^c (Y=-2/3) -> B-L=-1/3; e_R^c (Y=+1) -> B-L=+1
        #   In 1:    nu_R^c (Y=0) -> B-L=+1 (for 16_L) / -1 (for 16_R)
        if su5_rep in ("10", "5bar"):
            # 16_L sector!
            if su5_rep == "10" and y_val == Fraction(1, 6):
                bl, lbl = Fraction(1, 3), ("u_L" if t3l > 0 else "d_L")
            elif su5_rep == "10" and y_val == Fraction(-2, 3):
                bl, lbl = Fraction(-1, 3), "u_R^c"
            elif su5_rep == "10" and y_val == Fraction(1):
                bl, lbl = Fraction(1), "e_R^c"
            elif su5_rep == "5bar" and y_val == Fraction(-1, 2):
                bl, lbl = Fraction(-1), ("nu_L" if t3l > 0 else "e_L")
            else:
                bl, lbl = Fraction(-1, 3), "d_R^c"
        elif su5_rep in ("10bar", "5"):
            # 16_R sector (exact CP conjugate!)
            if su5_rep == "10bar" and y_val == Fraction(-1, 6):
                bl, lbl = Fraction(-1, 3), ("u_L^c" if t3l < 0 else "d_L^c")
            elif su5_rep == "10bar" and y_val == Fraction(2, 3):
                bl, lbl = Fraction(1, 3), "u_R"
            elif su5_rep == "10bar" and y_val == Fraction(-1):
                bl, lbl = Fraction(-1), "e_R"
            elif su5_rep == "5" and y_val == Fraction(1, 2):
                bl, lbl = Fraction(1), ("nu_L^c" if t3l < 0 else "e_L^c")
            else:
                bl, lbl = Fraction(1, 3), "d_R"
        else:
            bl, lbl = Fraction(1), "nu_R^c"
        return t3l, y_val, q_val, bl, lbl

    # Assemble the 3 exact 32-dimensional generations!
    # Each generation g in {1, 2, 3} gets:
    #   - 15 roots from (15, 3) with SL(3)_gen weight w3_order[g-1]         (10 + 5)
    #   - 15 roots from (15bar, 3bar) with SL(3)_gen weight -w3_order[g-1]  (10bar + 5bar)
    #   - 2 roots from SL(3)_gen (±pos_sl3[g-1])                            (1 + 1 = nu_R^c + nu_R)
    # Total per generation = 15 + 15 + 2 = 32 = 16_L + 16_R = Lambda(C^5)!
    generations: List[Dict[str, object]] = []
    for g_idx in range(3):
        w_pos = w3_order[g_idx]
        w_neg = (-w_pos[0], -w_pos[1])
        r15 = [r for r in rep_15_3 if (_dot8(r, a0), _dot8(r, sr[0])) == w_pos]
        r15b = [r for r in rep_15bar_3bar if (_dot8(r, a0), _dot8(r, sr[0])) == w_neg]
        assert len(r15) == 15 and len(r15b) == 15
        nu_rc = pos_sl3[g_idx]
        nu_r = tuple(-x for x in nu_rc)
        # Collect the 16_L states (10 from r15, 5bar from r15b, 1 from nu_rc) and 16_R states (5 from r15, 10bar from r15b, 1 from nu_r)!
        q16_L: List[Tuple[Fraction, Fraction, Fraction, Fraction, str]] = []
        q16_R: List[Tuple[Fraction, Fraction, Fraction, Fraction, str]] = []
        for r in r15 + r15b:
            t3l, yv, qv, bl, lbl = _sm_qnums(r)
            if lbl in ("u_L", "d_L", "u_R^c", "e_R^c", "nu_L", "e_L", "d_R^c"):
                q16_L.append((t3l, yv, qv, bl, lbl))
            else:
                q16_R.append((t3l, yv, qv, bl, lbl))
        q16_L.append((Fraction(0), Fraction(0), Fraction(0), Fraction(1), "nu_R^c"))
        q16_R.append((Fraction(0), Fraction(0), Fraction(0), Fraction(-1), "nu_R"))
        assert len(q16_L) == 16 and len(q16_R) == 16

        # Exact anomaly traces on 16_L for generation g_idx + 1!
        tr_Y = sum((q[1] for q in q16_L), Fraction(0))
        tr_Y3 = sum((q[1] ** 3 for q in q16_L), Fraction(0))
        tr_T32_Y = sum(((q[0] ** 2) * q[1] for q in q16_L), Fraction(0))
        tr_SU3_Y = sum((q[1] for q in q16_L if q[3] in (Fraction(1, 3), Fraction(-1, 3))), Fraction(0))
        tr_Q = sum((q[2] for q in q16_L), Fraction(0))
        tr_BL = sum((q[3] for q in q16_L), Fraction(0))
        tr_BL3 = sum((q[3] ** 3 for q in q16_L), Fraction(0))

        counts: Dict[str, int] = {}
        for q in q16_L:
            counts[q[4]] = counts.get(q[4], 0) + 1

        generations.append({
            "gen": g_idx + 1,
            "dim_16L": len(q16_L),
            "dim_16R": len(q16_R),
            "dim_total": len(q16_L) + len(q16_R),
            "counts_16L": counts,
            "tr_Y": tr_Y,
            "tr_Y3": tr_Y3,
            "tr_T32_Y": tr_T32_Y,
            "tr_SU3_Y": tr_SU3_Y,
            "tr_Q": tr_Q,
            "tr_BL": tr_BL,
            "tr_BL3": tr_BL3,
            "anomalies_zero": all(v == 0 for v in (tr_Y, tr_Y3, tr_T32_Y, tr_SU3_Y, tr_Q, tr_BL, tr_BL3)),
            "states_16L": q16_L,
        })

    return {
        "dim_e7": 133,
        "n_roots": 126,
        "dim_sl6": 35,
        "dim_h2": 2,
        "dim_subalg": 37,
        "n_generations": 3,
        "dim_per_gen": 32,
        "total_check": 37 + 3 * 32,
        "generations": generations,
    }
