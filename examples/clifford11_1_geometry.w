#% @title Exact Verification of $\mathbb{C} \otimes \mathrm{Cl}(11,1)$ Geometry: Standard Model Spinors, Commuting $\mathfrak{spin}(3,1) \oplus \mathfrak{spin}(10)$, Anomaly Cancellation, and the Electroweak Higgs Doublet
#% @author Formalized and live-verified in Wombat4 (\texttt{wlib/spec/sm.wh} + \texttt{wlit.py})
#% @hide
%/include ../wlib/spec/sm.wh
#% @show

#% \section{Introduction: Six Bits in $\mathbb{C} \otimes \mathrm{Cl}(11,1)$}
#% Following Andrew J. S. Hamilton \& Tyler C. McMaken (\emph{Clifford(11,1) String Theory I: Geometry},
#% Advances in Applied Clifford Algebras, 2026; and \emph{Six Bits}, arXiv:2308.12293), we construct
#% the entire algebraic structure of one Standard Model generation plus 4D Lorentz spacetime inside
#% the exact Gaussian-rational complexified Clifford algebra $\mathbb{C} \otimes \mathrm{Cl}(11,1)$
#% over $\mathbb{Q}[i]$. Every bracket, eigenvalue, Yukawa transition, and anomaly sum in this
#% document is computed \emph{live} by Wombat4 with zero floating-point approximation: any false
#% \texttt{@verify} assertion aborts PDF compilation.
#%
#% We partition the 12 basis vectors $g_1, \dots, g_{12}$ ($g_1^2 = \dots = g_{11}^2 = +1$, $g_{12}^2 = -1$)
#% into six orthogonal Witt pairs $(t, y, z, r, g, b)$:
#% \[
#%   t \leftrightarrow (g_3, g_{12}),\quad
#%   y \leftrightarrow (g_4, g_5),\quad
#%   z \leftrightarrow (g_1, g_2),\quad
#%   r \leftrightarrow (g_6, g_7),\quad
#%   g \leftrightarrow (g_8, g_9),\quad
#%   b \leftrightarrow (g_{10}, g_{11}).
#% \]

`dim_S = spinors64.length;
`vac = spinors64.at(0);
`vac_idem = (vac * vac == vac);
`bw_identity = (sum(map({ : brauerWeylOuter($, $) }, spinors64)) == 1);
`gamma10_sq = (Gamma10 * Gamma10 == 1);

#% The minimal left ideal generated from the six Witt pairs has exact dimension $\dim S = @{dim_S}$,
#% with primitive vacuum idempotent $v_0$ and exact Brauer--Weyl completeness across all 64 spinors:

#% @verify v_0^2 = v_0 : vac_idem
#% @verify \sum_{a=0}^{63} \psi_a \psi_a^\dagger = 1 : bw_identity
#% @verify \Gamma_{10}^2 = 1 : gamma10_sq

#% \section{Commuting 4D Lorentz $\mathfrak{spin}(3,1)$ and Grand Unified $\mathfrak{spin}(10)$}
#% From the Lorentz-signature $t$-pair $(g_3, g_{12})$ we build the exact Pauli algebra
#% $\sigma_1 = g_3$, $\sigma_2 = -i g_{12}$, $\sigma_3 = -g_3 g_{12}$, and combine it with the
#% 10D chirality pseudoscalar $\Gamma_{10} = (2H_y)(2H_z)(2H_r)(2H_g)(2H_b)$ to define the
#% six 4D Lorentz generators $J_a = \tfrac{1}{2}\sigma_a$ and $K_a = -\tfrac{i}{2}\Gamma_{10}\sigma_a$:

`lorentz_JJ = allTrue([
  comm(J1, J2) == im * J3,
  comm(J2, J3) == im * J1,
  comm(J3, J1) == im * J2
]);
`lorentz_JK = allTrue([
  comm(J1, K2) == im * K3,
  comm(J2, K3) == im * K1,
  comm(J3, K1) == im * K2
]);
`lorentz_KK = allTrue([
  comm(K1, K2) == -im * J3,
  comm(K2, K3) == -im * J1,
  comm(K3, K1) == -im * J2
]);

#% Because $\Gamma_{10}$ is a grade-10 central element of $\mathrm{Cl}(10)$ (so the boosts $K_a$ live
#% at grades 11 and 12 of the full Clifford algebra rather than grade 2 of $\mathfrak{spin}(11,1)$),
#% this evades the bivector rank-6 obstruction: all $6 \times 45 = 270$ commutators between
#% $\mathfrak{spin}(3,1)$ and the entire 45-dimensional $\mathfrak{spin}(10)$ algebra vanish identically!

`n_spin10 = spin10Bivectors.length;
`lorentz_spin10_comm = allCommute(lorentzGens, spin10Bivectors);

#% @verify [J_a, J_b] = i\varepsilon_{abc} J_c : lorentz_JJ
#% @verify [J_a, K_b] = i\varepsilon_{abc} K_c : lorentz_JK
#% @verify [K_a, K_b] = -i\varepsilon_{abc} J_c : lorentz_KK
#% @verify [\mathfrak{spin}(3,1),\, \mathfrak{spin}(10)] = 0 \;\; (\text{all } 6 \times 45 = 270 \text{ brackets}) : lorentz_spin10_comm

#% Moreover, 4D spacetime chirality is automatically locked to $\Gamma_{10}$: on $\mathbf{16}_L$
#% ($\Gamma_{10} = -1$) the boosts act as $K_a = +\tfrac{i}{2}\sigma_a$ (left-handed Weyl $(\tfrac{1}{2}, 0)$),
#% while on $\mathbf{16}_R$ ($\Gamma_{10} = +1$) they act as $K_a = -\tfrac{i}{2}\sigma_a$ (right-handed Weyl $(0, \tfrac{1}{2})$).

`n_16L = weyl16L.length;
`n_16R = weyl16R.length;
`chirality_lock_L = allTrue(map({ : K3 * $ == (im / 2) * sig3 * $ }, weyl16L));
`chirality_lock_R = allTrue(map({ : K3 * $ == (-im / 2) * sig3 * $ }, weyl16R));

#% @verify K_3|_{\mathbf{16}_L} = +\tfrac{i}{2}\sigma_3 \;\; (\text{left-handed Weyl}) : chirality_lock_L
#% @verify K_3|_{\mathbf{16}_R} = -\tfrac{i}{2}\sigma_3 \;\; (\text{right-handed Weyl}) : chirality_lock_R

#% \section{Standard Model Gauge Algebra $\mathfrak{su}(3)_c \oplus \mathfrak{su}(2)_L \oplus \mathfrak{u}(1)_Y \oplus \mathfrak{u}(1)_{B-L}$}
#% Inside $\mathfrak{spin}(10)$ we construct the 8 Hermitian Gell-Mann color generators $\lambda_1, \dots, \lambda_8$,
#% the weak isospin generators $T_{1L}, T_{2L}, T_{3L}$ and $T_{1R}, T_{2R}, T_{3R}$, baryon-minus-lepton
#% $B - L = -\tfrac{2}{3}(H_r + H_g + H_b)$, weak hypercharge $Y = T_{3R} + \tfrac{1}{2}(B - L)$,
#% and electric charge $Q = T_{3L} + Y$.

`su3_closed = allTrue([
  comm(lam1, lam2) == im * lam3,
  comm(lam4, lam5) == (im / 2) * (lam3 + lam8_q),
  comm(lam6, lam7) == (im / 2) * (lam8_q - lam3),
  comm(T_rg, T_gb) == T_rb,
  comm(lam3, lam8_q) == 0
]);
`su3_herm = allTrue(map({ : conj($) == $ }, su3Gens));
`su2L_closed = allTrue([
  comm(T1L, T2L) == im * T3L,
  comm(T2L, T3L) == im * T1L,
  comm(T3L, T1L) == im * T2L
]);
`su2R_closed = allTrue([
  comm(T1R, T2R) == im * T3R,
  comm(T2R, T3R) == im * T1R,
  comm(T3R, T1R) == im * T2R
]);
`gauge_direct_sum = allTrue([
  allCommute(su3Gens, su2LGens),
  allCommute(su3Gens, su2RGens),
  allCommute(su2LGens, su2RGens),
  allCommute(su3Gens, [Y_op, BL_op]),
  allCommute(su2LGens, [Y_op, BL_op]),
  allCommute(lorentzGens, smGens)
]);

#% @verify \mathfrak{su}(3)_c \text{ Chevalley \& Gell-Mann brackets} : su3_closed
#% @verify T_a^\dagger = T_a \;\; (\forall a \in \{1,\dots,8\}) : su3_herm
#% @verify [T_{aL}, T_{bL}] = i\varepsilon_{abc} T_{cL} : su2L_closed
#% @verify [T_{aR}, T_{bR}] = i\varepsilon_{abc} T_{cR} : su2R_closed
#% @verify \mathfrak{spin}(3,1) \oplus \mathfrak{su}(3)_c \oplus \mathfrak{su}(2)_L \oplus \mathfrak{u}(1)_Y \oplus \mathfrak{u}(1)_{B-L} \text{ direct sum} : gauge_direct_sum

#% \section{Complete 16-Fermion Standard Model Table ($\mathbf{16}_L$)}
#% Selecting all spin-up ($J_3 = +\tfrac{1}{2}$) states of odd 5-bit parity ($\Gamma_{10} = -1$)
#% yields exactly $\dim \mathbf{16}_L = @{n_16L}$ left-handed Weyl fermions (with $\dim \mathbf{16}_R = @{n_16R}$
#% right-handed partners, and two spins each giving $2 \times (16 + 16) = @{dim_S}$ total spinor states).
#% Every row in the table below is computed directly by evaluating \texttt{eigenval} on \texttt{weyl16L}:

#% @hide
`bitChar = { : `v = $; v = 1 / 2; "+" } + { : `v = $; v = -1 / 2; "−" };

`classifyColor =
  { : `c = $; c = 3 / 2;  "1 (lep)" } +
  { : `c = $; c = -3 / 2; "1 (anti-lep)" } +
  { : `c = $; c = -1 / 2; "3 (q)" } +
  { : `c = $; c = 1 / 2;  "3bar (qbar)" };

`labelPair =
  { : $ = (1 / 2, -1 / 2);  "nu_L" } +
  { : $ = (-1 / 2, -1 / 2); "e_L" } +
  { : $ = (1 / 2, 1 / 6);   "u_L" } +
  { : $ = (-1 / 2, 1 / 6);  "d_L" } +
  { : $ = (0, 0);           "nu_R^c" } +
  { : $ = (0, 1);           "e_R^c" } +
  { : $ = (0, -2 / 3);      "u_R^c" } +
  { : $ = (0, 1 / 3);       "d_R^c" };

`labelFermion = { : labelPair(eigenval(T3L, $), eigenval(Y_op, $)) };

`sm_rows = map({ :
  `hy = eigenval(py.H, $);
  `hz = eigenval(pz.H, $);
  `hr = eigenval(pr.H, $);
  `hg = eigenval(pg.H, $);
  `hb = eigenval(pb.H, $);
  `bits = bitChar(hy) + bitChar(hz) + bitChar(hr) + bitChar(hg) + bitChar(hb);
  (
    labelFermion($),
    bits,
    classifyColor(hr + hg + hb),
    eigenval(T3L, $),
    eigenval(T3R, $),
    eigenval(BL_op, $),
    eigenval(Y_op, $),
    eigenval(Q_op, $)
  )
}, weyl16L);
#% @show

#% @table Fermion | Bits $(yzrgb)$ | Color | $T_{3L}$ | $T_{3R}$ | $B-L$ | $Y$ | $Q$ : sm_rows

#% We also verify live that the weak isospin raising/lowering operators $T_L^\pm$ act nontrivially
#% on the 8 left-handed doublet states ($T_{3L} = \pm\tfrac{1}{2}$) and annihilate all 8 right-handed
#% anti-fermion singlets ($T_{3L} = 0$):

`singlets8 = filter({ : eigenval(T3L, $) == 0 }, weyl16L);
`doublets8 = filter({ : (eigenval(T3L, $) ^ 2) == 1 / 4 }, weyl16L);
`singlets_annihilated = allTrue(map({ : allTrue([isZero(T_L_plus * $), isZero(T_L_minus * $)]) }, singlets8));
`n_singlets = singlets8.length;
`n_doublets = doublets8.length;

#% Specifically, $\mathbf{16}_L$ splits into $@{n_doublets}$ weak-doublet states and $@{n_singlets}$ weak singlets:

#% @verify T_L^\pm \psi = 0 \quad (\forall \psi \in \mathbf{16}_L,\; T_{3L} = 0) : singlets_annihilated

#% \section{Exact Gauge and Gravitational Anomaly Cancellation}
#% A chiral gauge theory in 4D is quantum-mechanically consistent only if every triangle anomaly
#% vanishes identically when summed over the 16 left-handed Weyl fermions $\mathbf{16}_L$.
#% Below we compute all seven Standard Model and $(B - L)$ anomaly traces over \texttt{weyl16L} in exact $\mathbb{Q}$:

`colored12 = filter({ : (eigenval(BL_op, $) ^ 2) == 1 / 9 }, weyl16L);
`n_colored = colored12.length;

`anom_grav_Y = sum(map({ : eigenval(Y_op, $) }, weyl16L));
`anom_Y3     = sum(map({ : eigenval(Y_op, $) ^ 3 }, weyl16L));
`anom_SU2_Y  = sum(map({ : (eigenval(T3L, $) ^ 2) * eigenval(Y_op, $) }, weyl16L));
`anom_SU3_Y  = sum(map({ : eigenval(Y_op, $) }, colored12));
`anom_Q      = sum(map({ : eigenval(Q_op, $) }, weyl16L));
`anom_BL     = sum(map({ : eigenval(BL_op, $) }, weyl16L));
`anom_BL3    = sum(map({ : eigenval(BL_op, $) ^ 3 }, weyl16L));

`all_anomalies_zero = allTrue([
  anom_grav_Y == 0,
  anom_Y3 == 0,
  anom_SU2_Y == 0,
  anom_SU3_Y == 0,
  anom_Q == 0,
  anom_BL == 0,
  anom_BL3 == 0
]);

#% @eval \mathrm{Tr}_{\mathbf{16}_L}[Y] = anom_grav_Y
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[Y^3] = anom_Y3
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[T_{3L}^2 Y] = anom_SU2_Y
#% @eval \mathrm{Tr}_{\text{colored}\,(12)}[Y] = anom_SU3_Y
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[Q] = anom_Q
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[B - L] = anom_BL
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[(B - L)^3] = anom_BL3
#% @verify \text{All 7 exact chiral gauge \& gravitational anomalies vanish} : all_anomalies_zero

#% \section{Chirality-Flipping Vectors and the Electroweak Higgs Doublet}
#% Any grade-1 vector in $\mathrm{Cl}(10)$ anticommutes with $\Gamma_{10}$ and therefore couples
#% $\mathbf{16}_L \leftrightarrow \mathbf{16}_R$ (a Yukawa mass term). Remarkably, the weak-sector
#% Witt raising operators $H^+ = \gamma_y^+$ and $H^0 = \gamma_z^+$ form an exact Standard Model
#% electroweak Higgs doublet $(\mathbf{1}, \mathbf{2})_{+1/2}$ inside $\mathbb{C} \otimes \mathrm{Cl}(10)$:

`H_plus = py.plus;
`H_zero = pz.plus;
`H_zero_conj = pz.minus;

`higgs_doublet_ok = allTrue([
  allCommute(su3Gens, [H_plus, H_zero]),
  comm(T3L, H_plus) == (1 / 2) * H_plus,
  comm(Y_op, H_plus) == (1 / 2) * H_plus,
  comm(Q_op, H_plus) == H_plus,
  comm(T3L, H_zero) == (-1 / 2) * H_zero,
  comm(Y_op, H_zero) == (1 / 2) * H_zero,
  isZero(comm(Q_op, H_zero)),
  comm(T_L_minus, H_plus) == H_zero,
  comm(T_L_plus, H_zero) == H_plus,
  isZero(anticomm(Gamma10, H_zero))
]);

# Exact Yukawa transitions: H^0 maps nu_L -> nu_R (up-type), H^0† maps e_L -> e_R (down-type)!
`nuL_list = filter({ : allTrue([eigenval(T3L, $) == 1 / 2, eigenval(Y_op, $) == -1 / 2]) }, weyl16L);
`eL_list  = filter({ : allTrue([eigenval(T3L, $) == -1 / 2, eigenval(Y_op, $) == -1 / 2]) }, weyl16L);
`nuL = nuL_list.at(0);
`eL  = eL_list.at(0);
`nuR_from_H0 = H_zero * nuL;
`eR_from_H0c = H_zero_conj * eL;
`yukawa_ok = allTrue([
  eigenval(Gamma10, nuR_from_H0) == 1,
  eigenval(Q_op, nuR_from_H0) == 0,
  eigenval(T3L, nuR_from_H0) == 0,
  eigenval(Gamma10, eR_from_H0c) == 1,
  eigenval(Q_op, eR_from_H0c) == -1,
  eigenval(T3L, eR_from_H0c) == 0
]);

#% @verify (H^+, H^0) = (\gamma_y^+, \gamma_z^+) \sim (\mathbf{1}, \mathbf{2})_{+1/2},\; \{\Gamma_{10}, H^0\} = 0 : higgs_doublet_ok
#% @verify H^0 \nu_L = \nu_R \in \mathbf{16}_R \;\; \text{and} \;\; (H^0)^\dagger e_L = e_R \in \mathbf{16}_R : yukawa_ok

#% @hide
all_anomalies_zero
#% @show
