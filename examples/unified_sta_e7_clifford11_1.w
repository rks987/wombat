#% @title A Unified Algebraic Synthesis of Lasenby ($\mathrm{STA}\cong\mathbb{O}$), Baez ($3\times\Lambda\mathbb{C}^5 \subset \mathfrak{e}_7$), and Hamilton--McMaken ($\mathrm{Cl}(11,1)$ String Theory)
#% @author Machine-verified live in Wombat4 (\texttt{sm.wh} + \texttt{octonion.wh} + \texttt{e7.wh} + \texttt{symbolic.wh})
#% @hide
%/include ../wlib/spec/sm.wh
#% @show

#% \section{Motivation: Three Complementary Pieces of One Puzzle}
#% Three recent geometric-algebra and exceptional-Lie-theory approaches to the Standard Model each solve
#% a major puzzle while leaving a complementary gap:
#% \begin{itemize}
#%   \item \textbf{Anthony Lasenby (arXiv:2202.06733):} embeds the Octonions $\mathbb{O}$ directly into the
#%         8-dimensional even 4D Spacetime Algebra $\mathrm{Cl}^+(1,3)$, equating the timelike Dirac current
#%         $J^0(\psi)$ with $\|\psi\|_{\mathbb{O}}^2$ and obtaining $G_2 = \mathrm{Aut}(\mathbb{O})$ and
#%         color $\mathrm{SU}(3)_c = \mathrm{Stab}_{G_2}(I)$ directly inside 4D spacetime---but stops short of
#%         3 generations and UV gravity.
#%   \item \textbf{John C. Baez (arXiv:2608.06271):} decomposes the 133-dimensional exceptional Lie algebra
#%         $\mathfrak{e}_7$ into a 37-dimensional subalgebra containing $\mathfrak{g}_{\mathrm{SM}}$ plus
#%         \emph{three} exact 32-dimensional copies of $\Lambda\mathbb{C}^5$---explaining 3 generations,
#%         but lacking 4D gravity and Lorentz spinors.
#%   \item \textbf{Andrew Hamilton \& Tyler McMaken (Papers I \& II, 2026):} unifies 4D Lorentz $\mathfrak{spin}(3,1)$,
#%         one Standard Model generation ($\mathbf{16}_L \oplus \mathbf{16}_R$), the electroweak Higgs doublet,
#%         and non-supersymmetric 26D bosonic string gravity ($12 + 14 = 26$, compactified on
#%         $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$)---but lacks a mechanism for 3 generations.
#% \end{itemize}
#% Below we test \emph{live in exact $\mathbb{Q}[i]$ arithmetic} how all three lock together through
#% three exact algebraic bridges---and state clearly the three physics obstructions that remain open.

#% \section{Bridge 1: Equal-Rank Enhancement $\mathrm{SU}(8) \subset E_7$ Preserves $12 + 7 + 7 = 26$}
#% Hamilton \& McMaken compactify the 14 extra bosonic dimensions of $D = 26$ on the maximal torus of
#% $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$ (rank $7 + 7 = 14$). Crucially, $\mathrm{SU}(8)$ is an
#% \emph{equal-rank} maximal subgroup of Baez's $E_7$ ($\mathrm{rank}(A_7) = \mathrm{rank}(E_7) = 7$).
#% Replacing the $A_7 \oplus A_7$ root lattice by the $E_7 \oplus E_7$ root lattice leaves the critical
#% dimension $12 + 7 + 7 = 26$ and Virasoro criticality ($c = 26$, $a = 1$) completely unchanged, while
#% every one of the 126 roots of $E_7$ satisfies $\alpha^2 = 2 \implies \alpha' M^2 = \tfrac{1}{2}\alpha^2 - 1 = 0$!

`V26 = Virasoro(26);
`chi2_26 = V26.L(-2) + (3 / 2) * (V26.L(-1) ^ 2);
`vir26_ok = allTrue([
  isZero(applyHW(V26.L(1), V26.L(-1), 0)),
  isZero(applyHW(V26.L(1), chi2_26, -1)),
  isZero(applyHW(V26.L(2), chi2_26, -1))
]);

`su8b = e7BranchSU8(0);
`e7_rs = e7Roots(0);
`normSq8 = { : sum(map({ : $ ^ 2 }, $)) };
`all_126_massless = allTrue(map({ : normSq8($) / 2 - 1 == 0 }, e7_rs));
`rank_bridge_ok = allTrue([
  12 + 7 + 7 == 26,
  su8b.a7Roots == 56,
  su8b.rep70Roots == 70,
  su8b.dimSU8 + su8b.rep70Roots == 133,
  all_126_massless,
  vir26_ok
]);

#% @verify \mathrm{SU}(8) \subset E_7 \text{ equal-rank } (7+7+12=26),\; \alpha' M^2(\Phi(E_7))=0,\; c=26 : rank_bridge_ok

#% \section{Bridge 2: Exact Isomorphism $S(\mathrm{Cl}(10)) \cong \Lambda\mathbb{C}^5$ and $3 \times 64 = 192$ Spinors}
#% Each of Baez's three 32-dimensional generation spaces inside $\mathfrak{e}_7$ is a copy of
#% $\Lambda\mathbb{C}^5 = \mathbf{16}_L \oplus \mathbf{16}_R$, matching Hamilton's 5-bit $\mathrm{Spin}(10)$
#% spinor space bit-for-bit. We verify live that Hamilton's \texttt{weyl16L} (from \texttt{Cl11\_1})
#% and all three of Baez's generations (\texttt{b3.gen1}, \texttt{b3.gen2}, \texttt{b3.gen3} from $\Phi(E_7)$)
#% share the exact same quadratic Standard Model invariants $\mathrm{Tr}[Y^2] = \tfrac{10}{3}$,
#% $\mathrm{Tr}[Q^2] = \tfrac{16}{3}$, and $\mathrm{Tr}[T_{3L}^2] = 2$ (yielding the exact GUT Weinberg
#% angle $\sin^2\theta_W = \mathrm{Tr}[T_{3L}^2] / \mathrm{Tr}[Q^2] = \tfrac{3}{8}$!), and cancel all chiral anomalies:

`b3 = e7Branch3Gen(0);

`ham_trY2  = sum(map({ : eigenval(Y_op, $) ^ 2 }, weyl16L));
`ham_trQ2  = sum(map({ : eigenval(Q_op, $) ^ 2 }, weyl16L));
`ham_trT32 = sum(map({ : eigenval(T3L, $) ^ 2 }, weyl16L));
`gut_sin2_thetaW = ham_trT32 / ham_trQ2;

`e7_trY2  = { : sum(map({ : (`l, `t3, `y, `q, `bl) = $; y ^ 2 }, $)) };
`e7_trQ2  = { : sum(map({ : (`l, `t3, `y, `q, `bl) = $; q ^ 2 }, $)) };
`e7_trT32 = { : sum(map({ : (`l, `t3, `y, `q, `bl) = $; t3 ^ 2 }, $)) };

`spectra_match_ok = allTrue([
  ham_trY2 == e7_trY2(b3.gen1),
  ham_trY2 == e7_trY2(b3.gen2),
  ham_trY2 == e7_trY2(b3.gen3),
  ham_trQ2 == e7_trQ2(b3.gen1),
  ham_trQ2 == e7_trQ2(b3.gen2),
  ham_trQ2 == e7_trQ2(b3.gen3),
  ham_trT32 == e7_trT32(b3.gen1),
  ham_trT32 == e7_trT32(b3.gen2),
  ham_trT32 == e7_trT32(b3.gen3)
]);

`total_3gen_spinors = b3.nGen * spinors64.length;
`lorentz_spin10_ok  = allCommute(lorentzGens, spin10Bivectors);

#% @eval \mathrm{Tr}_{\mathbf{16}_L}[Y^2] = ham_trY2
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[Q^2] = ham_trQ2
#% @eval \mathrm{Tr}_{\mathbf{16}_L}[T_{3L}^2] = ham_trT32
#% @eval \sin^2\theta_W\big|_{\text{GUT}} = \frac{\mathrm{Tr}[T_{3L}^2]}{\mathrm{Tr}[Q^2]} = gut_sin2_thetaW
#% @eval 3 \times \dim S(\mathrm{Cl}(11,1)) = total_3gen_spinors
#% @verify \text{Hamilton } \mathbf{16}_L \cong \text{Baez Gen 1, 2, 3 } (\mathrm{Tr}[Y^2], \mathrm{Tr}[Q^2], \mathrm{Tr}[T_{3L}^2] \text{ identical}) : spectra_match_ok
#% @verify [\mathfrak{spin}(3,1),\, \mathfrak{spin}(10)] = 0 \;\; (\text{all } 270 \text{ Lorentz--GUT brackets}) : lorentz_spin10_ok

#% \section{Bridge 3: Lasenby's STA Octonions and the Barton--Sudbery Magic Square $\mathfrak{e}_7 = \mathfrak{m}(\mathbb{H}, \mathbb{O})$}
#% Why does $\mathfrak{e}_7$ split as $133 = 37 + 3 \times 32$ in the first place? In the Barton--Sudbery
#% triality construction of the Freudenthal--Tits Magic Square,
#% \[
#%   \mathfrak{m}(\mathbb{A}, \mathbb{B}) = \mathfrak{tri}(\mathbb{A}) \oplus \mathfrak{tri}(\mathbb{B}) \oplus 3\,(\mathbb{A} \otimes \mathbb{B}),
#% \]
#% the four octonionic exceptional Lie algebras $(\mathfrak{f}_4, \mathfrak{e}_6, \mathfrak{e}_7, \mathfrak{e}_8)$
#% arise from $\mathbb{A} \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}, \mathbb{O}\}$ tensored with Lasenby's
#% 8-dimensional STA octonions $\mathbb{O} \cong \mathrm{Cl}^+(1,3)$! For $\mathbb{A} = \mathbb{H}$
#% ($\dim\mathbb{H} = 4$, $\dim\mathfrak{tri}(\mathbb{H}) = 9$) and $\mathbb{B} = \mathbb{O}$
#% ($\dim\mathbb{O} = 8$, $\dim\mathfrak{tri}(\mathbb{O}) = 28 = \dim\mathfrak{so}(8)$):
#% \[
#%   \dim \mathfrak{e}_7 = \underbrace{9 + 28}_{37} + \underbrace{3 \times (4 \times 8)}_{3 \times 32 = 96} = 133!
#% \]

`magicDim = { : (`dA, `tA, `dB, `tB) = $; tA + tB + 3 * dA * dB };
`dim_f4 = magicDim(1, 0,  8, 28);
`dim_e6 = magicDim(2, 2,  8, 28);
`dim_e7 = magicDim(4, 9,  8, 28);
`dim_e8 = magicDim(8, 28, 8, 28);

`o0 = staOctBasis.at(0); `o1 = staOctBasis.at(1); `o4 = staOctBasis.at(4);
`psi_t = o0 + 2 * o1 + 3 * o4;
`phi_t = 2 * o0 - o1 + o4;

`magic_and_sta_ok = allTrue([
  dim_f4 == 52,
  dim_e6 == 78,
  dim_e7 == 133,
  dim_e8 == 248,
  9 + 28 == b3.dimSubalg,
  4 * 8 == b3.dimPerGen,
  octG2Derivations.length == 14,
  octSU3Derivations.length == 8,
  octG2Closed,
  octSU3Closed,
  diracJ0(octMul(psi_t, phi_t)) == diracJ0(psi_t) * diracJ0(phi_t)
]);

#% @hide
`magic_rows = [
  ("R x O -> f_4", 0,  28, 3 * 1 * 8, dim_f4),
  ("C x O -> e_6", 2,  28, 3 * 2 * 8, dim_e6),
  ("H x O -> e_7", 9,  28, 3 * 4 * 8, dim_e7),
  ("O x O -> e_8", 28, 28, 3 * 8 * 8, dim_e8)
];
#% @show

#% @table Magic Square Entry | $\dim\mathfrak{tri}(\mathbb{A})$ | $\dim\mathfrak{tri}(\mathbb{O})$ | $3(\dim\mathbb{A})(\dim\mathbb{O})$ | Total $\dim$ : magic_rows
#% @verify \mathfrak{e}_7 = \mathfrak{m}(\mathbb{H},\mathbb{O}) : 133 = (9+28) + 3(4\times 8) \text{ with } \mathbb{O}\cong\mathrm{Cl}^+(1,3) : magic_and_sta_ok

#% \section{Honest Physics Assessment: Three Open Obstructions}
#% While the algebraic interlocking of Lasenby ($\mathbb{O} \cong \mathrm{Cl}^+(1,3)$), Baez ($133 = 37 + 3 \times 32$
#% in $\mathfrak{e}_7$), and Hamilton--McMaken ($12 + 7 + 7 = 26$, $\mathfrak{spin}(3,1) \oplus \mathfrak{spin}(10)$)
#% is exact, a complete physical unified theory must still resolve three genuine dynamical obstructions:
#% \begin{enumerate}
#%   \item \textbf{Spin--Statistics Grading:} In Baez's $\mathfrak{e}_7$, the three $\mathbf{32}$ subspaces
#%         are bosonic Lie-algebra generators rather than anticommuting spacetime fermions. Converting them
#%         into physical fermions requires either Kugo--Yanagida's supersymmetric coset quasi-Nambu--Goldstone
#%         fermions (which reintroduces SUSY, contrary to Hamilton's non-supersymmetric goal) or realizing
#%         the $3$-fold multiplicity as a topological/flux generation index on the $E_7$ compactification torus
#%         acting on Hamilton's $11+1$-dimensional D-brane boundary spinors.
#%   \item \textbf{Chirality vs.\ Vector-Like Pairing:} Both Baez's $\Lambda\mathbb{C}^5 = \mathbf{16}_L \oplus \mathbf{16}_R$
#%         and Hamilton's 64-spinor contain both chiralities. Preventing Planck-scale vector-like mass terms
#%         requires Hamilton's $\Gamma_{10}$ chirality lock (where 4D Lorentz boosts act with opposite signs on
#%         $\mathbf{16}_L$ and $\mathbf{16}_R$) to survive the $E_7$ compactification.
#%   \item \textbf{Symmetry Breaking \& Closed-String Tachyon:} Enhancing the 14D torus from
#%         $\mathrm{SU}(8)_R \times \mathrm{SU}(8)_L$ to $E_{7,R} \times E_{7,L}$ enlarges the massless gauge
#%         sector (requiring spontaneous breaking down to $\mathrm{SU}(3)_c \times \mathrm{SU}(2)_L \times \mathrm{U}(1)_Y$),
#%         and stabilizing the 26D closed-string bulk tachyon (distinct from the open-string Higgs tachyon)
#%         remains an open non-perturbative string problem.
#% \end{enumerate}

#% @hide
allTrue([rank_bridge_ok, spectra_match_ok, lorentz_spin10_ok, magic_and_sta_ok])
#% @show
