#% @title Exact Verification of $\mathrm{Clifford}(11,1)$ String Theory II: 26D Bosonic Oscillators, Virasoro Criticality, $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$ Compactification, and $G^2(10) = \mathfrak{u}(16)$
#% @author Formalized and live-verified in Wombat4 (\texttt{wlib/spec/symbolic.wh} + \texttt{wlib/spec/sm.wh} + \texttt{wlit.py})
#% @hide
%/include ../wlib/spec/sm.wh
#% @show

#% \section{Introduction}
#% In Paper II (\emph{Clifford(11,1) String Theory II: Strings}, Advances in Applied Clifford Algebras, 2026),
#% Andrew J. S. Hamilton \& Tyler C. McMaken embed the $11+1$-dimensional fermionic D-brane of Paper I inside
#% non-supersymmetric 26-dimensional bosonic string theory, compactifying the remaining 14 dimensions on the
#% maximal torus of $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$, identifying the Chan--Paton gauge algebra with the
#% grade-$2\pmod 4$ Clifford subalgebra $G^2(10) = \mathfrak{u}(16)$, and interpreting the open-string tachyon
#% ($\alpha' M^2 = -1$) as a symmetry-breaking Higgs multiplet.
#% Every operator commutator, central anomaly, root-lattice count, and Clifford bracket below is computed
#% \emph{live} in exact $\mathbb{Q}[i]$ arithmetic by Wombat4.

#% \section{26D Bosonic Oscillators and Emergent Virasoro Central Charge $c = 26$}
#% We instantiate the exact $D = 26$ bosonic oscillator algebra \texttt{BosonicString(25, 1)} with canonical
#% commutation relations $[\alpha^\mu_m, \alpha^\nu_n] = m\,\eta^{\mu\nu}\,\delta_{m+n,0}$ and confluent
#% Wick normal ordering. First we verify the canonical commutators and the microscopic Virasoro ladder
#% relation $[L_m, \alpha^\nu_n] = -n\,\alpha^\nu_{m+n}$:

`S26 = BosonicString(25, 1);
`a1_p1  = S26.alpha(1, 1);
`a1_m1  = S26.alpha(1, -1);
`a26_p1 = S26.alpha(26, 1);
`a26_m1 = S26.alpha(26, -1);

`ccr_space = comm(a1_p1, a1_m1);
`ccr_time  = comm(a26_p1, a26_m1);
`ccr_cross = comm(a1_p1, a26_m1);

`L1_osc  = S26.L(1, 3);
`vir_ladder_ok = (comm(L1_osc, a1_m1) == S26.alpha(1, 0));

#% @eval [\alpha^1_1, \alpha^1_{-1}] = ccr_space
#% @eval [\alpha^{26}_1, \alpha^{26}_{-1}] = ccr_time
#% @eval [\alpha^1_1, \alpha^{26}_{-1}] = ccr_cross
#% @verify [L_1, \alpha^1_{-1}] = \alpha^1_0 : vir_ladder_ok

#% Now we compute the vacuum expectation value $\langle 0 | [L_m, L_{-m}] | 0 \rangle$ directly from
#% Wick contractions of the microscopic 26-dimensional oscillators $L_m = \tfrac{1}{2}\sum_{\mu=1}^{26} \eta_{\mu\mu} \sum_k :\!\alpha^\mu_{m-k}\alpha^\mu_k\!:$
#% for $m = 1, 2, 3, 4$, watching the exact Virasoro central anomaly $\tfrac{D}{12} m(m^2 - 1)$ with $D = 26$
#% emerge directly from normal ordering:

`c_m1 = vev(comm(S26.L(1, 1), S26.L(-1, 1)));
`c_m2 = vev(comm(S26.L(2, 2), S26.L(-2, 2)));
`c_m3 = vev(comm(S26.L(3, 3), S26.L(-3, 3)));
`c_m4 = vev(comm(S26.L(4, 4), S26.L(-4, 4)));

`central_26_ok = allTrue([
  c_m1 == 0,
  c_m2 == 26 * 2 * (4 - 1) / 12,
  c_m3 == 26 * 3 * (9 - 1) / 12,
  c_m4 == 26 * 4 * (16 - 1) / 12
]);

#% @eval \langle 0 | [L_1, L_{-1}] | 0 \rangle = c_m1
#% @eval \langle 0 | [L_2, L_{-2}] | 0 \rangle = c_m2
#% @eval \langle 0 | [L_3, L_{-3}] | 0 \rangle = c_m3
#% @eval \langle 0 | [L_4, L_{-4}] | 0 \rangle = c_m4
#% @verify \langle 0 | [L_m, L_{-m}] | 0 \rangle = \frac{26}{12} m(m^2 - 1) \;\; (m=1,2,3,4) : central_26_ok

#% \section{Verma-Module Proof of Intercept $a = 1$ and Critical Dimension $D = 26$}
#% Using the exact PBW-ordered Virasoro enveloping algebra \texttt{Virasoro(c)} acting on a highest-weight
#% state $|h\rangle$ ($L_0 |h\rangle = h |h\rangle$, $L_{n>0} |h\rangle = 0$):
#% \begin{enumerate}
#%   \item The Level-1 spurious state $|\chi_1\rangle = L_{-1} |h\rangle$ satisfies $L_1 |\chi_1\rangle = 2h |h\rangle$,
#%         which is a physical null state iff $h = 0$, fixing the intercept $a = 1$ (and hence the Level-0
#%         ground-state tachyon $\alpha' M^2 = 0 - a = -1$).
#%   \item The Level-2 spurious state $|\chi_2\rangle = (L_{-2} + \tfrac{3}{2} L_{-1}^2) |-1\rangle$ satisfies
#%         $L_1 |\chi_2\rangle = 0$ identically and $L_2 |\chi_2\rangle = (\tfrac{c}{2} - 13) |-1\rangle$,
#%         which vanishes \emph{if and only if} $c = D = 26$!
#% \end{enumerate}

`V26 = Virasoro(26);
`V12 = Virasoro(12);

# Level-1 null state fixes h = 0 -> intercept a = 1
`chi1_check = isZero(applyHW(V26.L(1), V26.L(-1), 0));

# Level-2 null state chi2 = (L_{-2} + 3/2 L_{-1}^2) |-1>
`chi2_26 = V26.L(-2) + (3 / 2) * (V26.L(-1) ^ 2);
`L1_chi2_26 = applyHW(V26.L(1), chi2_26, -1);
`L2_chi2_26 = applyHW(V26.L(2), chi2_26, -1);

# Contrast with non-critical D = 12 (the 11+1D D-brane alone has anomaly -7 != 0!)
`chi2_12 = V12.L(-2) + (3 / 2) * (V12.L(-1) ^ 2);
`L2_chi2_12 = applyHW(V12.L(2), chi2_12, -1);

`crit_26_ok = allTrue([isZero(L1_chi2_26), isZero(L2_chi2_26)]);
`noncrit_12_ok = (L2_chi2_12 == -7);

#% @verify L_1 (L_{-1} |0\rangle) = 0 \implies a = 1 : chi1_check
#% @eval L_2 \left(L_{-2} + \tfrac{3}{2} L_{-1}^2\right) |-1\rangle \Big|_{c=26} = L2_chi2_26
#% @eval L_2 \left(L_{-2} + \tfrac{3}{2} L_{-1}^2\right) |-1\rangle \Big|_{c=12} = L2_chi2_12
#% @verify \text{Critical ghost-free dimension } c = D = 26 : crit_26_ok
#% @verify D = 12 \text{ alone has anomaly } -7 \neq 0 \text{ (requires } 26 - 12 = 14 \text{ compact dims)} : noncrit_12_ok

#% \section{14D Compactification on the Maximal Torus of $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$}
#% To bridge the 12-dimensional $\mathrm{Cl}(11,1)$ D-brane to the critical dimension $D = 26$,
#% the remaining $14 = 7 + 7$ bosonic dimensions are compactified on the self-dual root lattice of
#% $A_7 \oplus A_7$, corresponding to the maximal torus of $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$.
#% We construct the $7 \times 7$ Cartan matrix $A_7$ and enumerate all 56 roots $\alpha \in \Lambda_R(A_7)$:

`C_A7 = aCartan(7);
`det_A7 = det(C_A7);
`roots_A7 = aRoots(7);
`n_roots_A7 = roots_A7.length;
`dim_su8 = 7 + n_roots_A7;
`dim_compact = 7 + 7;
`dim_total = 12 + dim_compact;

`rootNormSq = { : sum(map({ : $ ^ 2 }, $)) };
`all_roots_len2 = allTrue(map({ : rootNormSq($) == 2 }, roots_A7));
# At the self-dual radius, every root with alpha^2 = 2 gives a massless gauge boson: alpha' M^2 = alpha^2/2 - 1 = 0!
`all_roots_massless = allTrue(map({ : rootNormSq($) / 2 - 1 == 0 }, roots_A7));

#% We verify live that $\det(A_7) = @{det_A7}$, $|\Phi(A_7)| = @{n_roots_A7}$ roots (giving
#% $\dim\mathfrak{su}(8) = 7 + @{n_roots_A7} = @{dim_su8}$ massless gauge bosons per chirality),
#% and $12 + @{dim_compact} = @{dim_total}$ critical dimensions:

#% @eval \det(A_7) = det_A7
#% @verify \alpha^2 = 2 \;\; (\forall \alpha \in \Phi(A_7),\; 56 \text{ roots}) : all_roots_len2
#% @verify \alpha' M^2(\alpha) = \tfrac{1}{2}\alpha^2 - 1 = 0 \implies \mathrm{SU}(8)_R \times \mathrm{SU}(8)_L \text{ enhanced symmetry} : all_roots_massless

#% \section{Chan--Paton Gauge Algebra $G^2(10) = \mathfrak{u}(16)$ Inside $\mathbb{C}\otimes\mathrm{Cl}(11,1)$}
#% Open bosonic strings ending on the $11+1$-dimensional D-brane carry Chan--Paton degrees of freedom
#% indexed by the 16-dimensional chiral spinor $\mathbf{16}_L$ of $\mathrm{Cl}(10)$. By the Brauer--Weyl
#% theorem, the real anti-Hermitian endomorphisms $\mathfrak{u}(16)$ acting on $\mathbf{16}_L$ are spanned
#% by all multivectors of grade $k \equiv 2 \pmod 4$ in the transverse Clifford algebra $\mathrm{Cl}(10)$:
#% \[
#%   G^2(10) = \Lambda^2(\mathrm{Cl}(10)) \oplus \Lambda^6(\mathrm{Cl}(10)) \oplus \Lambda^{10}(\mathrm{Cl}(10)).
#% \]

`cl10Vecs = [g1, g2, g4, g5, g6, g7, g8, g9, g10, g11];
`blades2  = gradeBladesSub(cl10Vecs, 2);
`blades6  = gradeBladesSub(cl10Vecs, 6);
`blades10 = gradeBladesSub(cl10Vecs, 10);
`G2_10    = concat(blades2, concat(blades6, blades10));

`n_b2  = blades2.length;
`n_b6  = blades6.length;
`n_b10 = blades10.length;
`dim_G2_10 = G2_10.length;

`G2_dim_ok = (dim_G2_10 == 16 * 16);
`G2_antiHerm = allTrue(map({ : conj($) == -$ }, G2_10));
`G2_preserves_chiral = allCommute([Gamma10], G2_10);
`G2_commutes_lorentz = allCommute(lorentzGens, G2_10);

#% Evaluating all blades directly in \texttt{Cl11\_1} gives $\binom{10}{2} + \binom{10}{6} + \binom{10}{10} = @{n_b2} + @{n_b6} + @{n_b10} = @{dim_G2_10} = 16^2 = \dim_{\mathbb{R}}\mathfrak{u}(16)$:

#% @verify \dim G^2(10) = 45 + 210 + 1 = 256 = \dim_{\mathbb{R}} \mathfrak{u}(16) : G2_dim_ok
#% @verify B^\dagger = -B \;\; (\forall B \in G^2(10),\; \text{all } 256 \text{ generators anti-Hermitian}) : G2_antiHerm
#% @verify [\Gamma_{10}, G^2(10)] = 0 \;\; (\text{preserves } \mathbf{16}_L) : G2_preserves_chiral
#% @verify [\mathfrak{spin}(3,1),\, G^2(10)] = 0 \;\; (\text{all } 6 \times 256 = 1{,}536 \text{ brackets}) : G2_commutes_lorentz

#% \section{Open-String Spectrum and the Tachyon / Higgs Mass-Shell}
#% With intercept $a = 1$ fixed by the Level-1 Virasoro null condition, the open-string mass-shell
#% $\alpha' M^2 = N - 1$ organizes the low-lying spectrum of $\mathrm{Clifford}(11,1)$ string theory:

#% @hide
`spectrum_rows = [
  (0, 0 - 1, "Spin-0 Open Tachyon / Higgs Multiplet", "Adjoint of U(16) = G^2(10); triggers EWSB"),
  (1, 1 - 1, "Massless Spin-1 Gauge Bosons (+ Closed Graviton)", "U(16) on D-brane; SU(8)_R x SU(8)_L on 14D torus"),
  (2, 2 - 1, "First Massive String Tower", "Level-2 null state decouples at D = 26"),
  (3, 3 - 1, "Second Massive String Tower", "Regge trajectory alpha' M^2 = N - 1")
];
#% @show

#% @table Level $N$ | $\alpha' M^2$ | Sector | Role in $\mathrm{Clifford}(11,1)$ String Theory : spectrum_rows

#% @hide
G2_commutes_lorentz
#% @show
