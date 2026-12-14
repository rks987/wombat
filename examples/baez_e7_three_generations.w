#% @title Exact Verification of Baez's \emph{Three Generations in $E_7$}: 126 Roots, $\mathfrak{e}_7 = 37 \oplus 3 \times \Lambda\mathbb{C}^5$, and 21 Chiral Anomaly Cancellations
#% @author Formalized and live-verified in Wombat4 (\texttt{wlib/spec/e7.wh} + \texttt{wlit.py})
#% @hide
%/include ../wlib/spec/e7.wh
#% @show

#% \section{Introduction: The 133-Dimensional Exceptional Lie Algebra $\mathfrak{e}_7$}
#% In \emph{Three Generations in $E_7$} (John C. Baez, arXiv:2608.06271, building on Kugo--Yanagida 1984
#% and Nasmith), the complexified Standard Model Lie algebra $\mathfrak{g}_{\mathrm{SM}} = \mathfrak{sl}(3)_c \oplus \mathfrak{sl}(2)_L \oplus \mathbb{C}_Y$
#% is embedded inside the 133-dimensional exceptional Lie algebra $\mathfrak{e}_7$, decomposing
#% $\mathfrak{e}_7$ into a 37-dimensional reductive subalgebra containing $\mathfrak{g}_{\mathrm{SM}}$
#% plus \emph{three} 32-dimensional copies of the exterior algebra $\Lambda\mathbb{C}^5$, each transforming
#% identically to one complete generation of Standard Model fermions and their antiparticles!
#%
#% We construct the exact 126-root system $\Phi(E_7) \subset \mathbb{R}^8$ (orthogonal to $e_7 + e_8$)
#% and the $7 \times 7$ Cartan matrix of $E_7$ directly over $\mathbb{Q}$:

`roots = e7Roots(0);
`n_roots = roots.length;
`dim_e7 = 7 + n_roots;
`C_E7 = e7Cartan(0);
`det_E7 = det(C_E7);

`normSq8 = { : sum(map({ : $ ^ 2 }, $)) };
`all_roots_norm2 = allTrue(map({ : normSq8($) == 2 }, roots));
`e7_basic_ok = allTrue([n_roots == 126, dim_e7 == 133, all_roots_norm2]);

#% @eval |\Phi(E_7)| = n_roots
#% @eval \dim \mathfrak{e}_7 = 7 + |\Phi(E_7)| = dim_e7
#% @eval \det(C_{E_7}) = det_E7
#% @verify \alpha^2 = 2 \;\; (\forall \alpha \in \Phi(E_7),\; \text{all } 126 \text{ roots simply-laced}) : all_roots_norm2

#% \section{Two Maximal Branchings of the Extended $E_7$ Dynkin Diagram}
#% Adding the lowest root $\alpha_0 = -\theta$ to the Bourbaki simple roots $\alpha_1, \dots, \alpha_7$
#% gives the extended $E_7$ Dynkin diagram:
#% \begin{enumerate}
#%   \item Deleting the branch node $\alpha_2$ yields the equal-rank maximal subalgebra
#%         $\mathfrak{su}(8) \subset \mathfrak{e}_7$: $\mathbf{133} = \mathbf{63} \oplus \mathbf{70} = \mathfrak{su}(8) \oplus \Lambda^4 \mathbb{C}^8$
#%         (56 roots of $A_7$ plus 70 roots of $\Lambda^4\mathbb{C}^8$).
#%   \item Deleting $\alpha_3$ (whose Dynkin mark in $\theta$ is $3$!) yields the maximal subalgebra
#%         $\mathfrak{sl}(6) \oplus \mathfrak{sl}(3)_{\text{gen}} \subset \mathfrak{e}_7$:
#%         \[
#%           \mathbf{133} = (\mathbf{35}, \mathbf{1}) \oplus (\mathbf{1}, \mathbf{8}) \oplus (\mathbf{15}, \mathbf{3}) \oplus (\overline{\mathbf{15}}, \overline{\mathbf{3}}).
#%         \]
#%         Splitting $\mathfrak{sl}(3)_{\text{gen}} = \mathfrak{h}_2 \oplus \mathbf{3}_{\text{pos}} \oplus \mathbf{3}_{\text{neg}}$
#%         and restricting to $\mathfrak{h}_{37} = \mathfrak{sl}(6) \oplus \mathfrak{h}_2 \supset \mathfrak{sl}(5) \supset \mathfrak{g}_{\mathrm{SM}}$
#%         regroups the remaining $96$ root spaces into three exact copies of $\Lambda\mathbb{C}^5 = \mathbf{16}_L \oplus \mathbf{16}_R$:
#%         \[
#%           \mathfrak{e}_7 = \big(\mathfrak{sl}(6) \oplus \mathbb{C}^2\big)_{37} \;\oplus\; \Lambda\mathbb{C}^5_{(1)} \;\oplus\; \Lambda\mathbb{C}^5_{(2)} \;\oplus\; \Lambda\mathbb{C}^5_{(3)}.
#%         \]
#% \end{enumerate}

`su8b = e7BranchSU8(0);
`b3   = e7Branch3Gen(0);

`su8_branch_ok = allTrue([
  su8b.a7Roots == 56,
  su8b.rep70Roots == 70,
  su8b.dimSU8 == 63,
  su8b.dimSU8 + su8b.rep70Roots == 133
]);
`gen3_branch_ok = allTrue([
  b3.dimSubalg == 37,
  b3.nGen == 3,
  b3.dimPerGen == 32,
  b3.dimSubalg + b3.nGen * b3.dimPerGen == 133
]);

#% @verify \mathfrak{e}_7 \supset \mathfrak{su}(8) : 133 = 63 + 70 \;\; (126 = 56 + 70 \text{ roots}) : su8_branch_ok
#% @verify \mathfrak{e}_7 = 37 + 3 \times 32 = 133 \;\; (\mathfrak{sl}(6)\oplus\mathbb{C}^2 \oplus 3\Lambda\mathbb{C}^5) : gen3_branch_ok

#% \section{Standard Model Quantum Numbers Extracted Directly from $E_7$ Roots}
#% Each of the three 32-dimensional subspaces splits under $\mathfrak{sl}(5) \supset \mathfrak{g}_{\mathrm{SM}}$
#% into $\mathbf{16}_L = \mathbf{1} \oplus \overline{\mathbf{5}} \oplus \mathbf{10}$ (16 left-handed Weyl fermions)
#% and its conjugate $\mathbf{16}_R = \mathbf{1} \oplus \mathbf{5} \oplus \overline{\mathbf{10}}$.
#% Below is the complete 16-fermion $\mathbf{16}_L$ spectrum of Generation 1 computed directly from $\Phi(E_7)$:

#% @hide
`g1_rows = b3.gen1;
`g2_rows = b3.gen2;
`g3_rows = b3.gen3;
#% @show

#% @table Fermion | $T_{3L}$ | $Y$ | $Q$ | $B - L$ : g1_rows

#% \section{Exact 21-Trace Anomaly Cancellation Across All Three Generations}
#% We compute all seven Standard Model and $(B - L)$ chiral anomaly traces independently for
#% Generation 1, Generation 2, and Generation 3 directly from the exact $E_7$ root weights:

`checkGenAnom = { :
  `gs = $;
  `trY   = sum(map({ : (`l, `t3, `y, `q, `bl) = $; y }, gs));
  `trY3  = sum(map({ : (`l, `t3, `y, `q, `bl) = $; y ^ 3 }, gs));
  `trT2Y = sum(map({ : (`l, `t3, `y, `q, `bl) = $; (t3 ^ 2) * y }, gs));
  `col   = filter({ : (`l, `t3, `y, `q, `bl) = $; (bl ^ 2) == 1 / 9 }, gs);
  `trC3Y = sum(map({ : (`l, `t3, `y, `q, `bl) = $; y }, col));
  `trQ   = sum(map({ : (`l, `t3, `y, `q, `bl) = $; q }, gs));
  `trBL  = sum(map({ : (`l, `t3, `y, `q, `bl) = $; bl }, gs));
  `trBL3 = sum(map({ : (`l, `t3, `y, `q, `bl) = $; bl ^ 3 }, gs));
  allTrue([trY == 0, trY3 == 0, trT2Y == 0, trC3Y == 0, trQ == 0, trBL == 0, trBL3 == 0])
};

`gen1_ok = checkGenAnom(g1_rows);
`gen2_ok = checkGenAnom(g2_rows);
`gen3_ok = checkGenAnom(g3_rows);
`all_3_gens_ok = allTrue([gen1_ok, gen2_ok, gen3_ok, g1_rows.length == 16, g2_rows.length == 16, g3_rows.length == 16]);

#% @hide
`gen_summary = [
  ("Generation 1", g1_rows.length, 32, gen1_ok),
  ("Generation 2", g2_rows.length, 32, gen2_ok),
  ("Generation 3", g3_rows.length, 32, gen3_ok)
];
#% @show

#% @table Generation | $\dim \mathbf{16}_L$ | $\dim \Lambda\mathbb{C}^5$ | All 7 Chiral Anomalies $= 0$ : gen_summary
#% @verify \text{All } 3 \times 7 = 21 \text{ exact chiral anomaly traces vanish across } E_7 : all_3_gens_ok

#% @hide
all_3_gens_ok
#% @show
