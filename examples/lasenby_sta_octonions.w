#% @title Exact Verification of Lasenby's STA--Octonion Embedding, Dirac Current Norm, $G_2 = \mathrm{Aut}(\mathbb{O})$, and $\mathrm{SU}(3)_c$ in 4D Spacetime Algebra
#% @author Formalized and live-verified in Wombat4 (\texttt{wlib/spec/octonion.wh} + \texttt{wlit.py})
#% @hide
%/include ../wlib/spec/octonion.wh
#% @show

#% \section{Introduction: Octonions Inside 4D Spacetime Algebra $\mathrm{Cl}(1,3)$}
#% In \emph{Some recent results for $\mathrm{SU}(3)$ and Octonions within the Geometric Algebra approach
#% to the fundamental forces of nature} (Anthony Lasenby, arXiv:2202.06733), the 8-dimensional
#% non-associative division algebra of Octonions $\mathbb{O}$ is embedded directly inside the
#% 8-dimensional \emph{even subalgebra} $\mathrm{Cl}^+(1,3) \cong \mathrm{Cl}(3,0)$ of 4D Spacetime
#% Algebra (STA)---the exact space of a 4D Dirac spinor $\psi \in \mathrm{Cl}^+(1,3)$.
#%
#% Splitting any even STA spinor under $\gamma_0$-conjugation into its quaternion ($\gamma_0$-even)
#% and pseudoscalar-quaternion ($\gamma_0$-odd) parts,
#% \[
#%   \psi = \psi_+ + \psi_-, \qquad \psi_\pm = \frac{1}{2}(\psi \pm \gamma_0 \psi \gamma_0),
#% \]
#% Lasenby's exact Cayley--Dickson octonion product in STA is
#% \[
#%   \psi \star \phi = (\psi_+ \phi_+ + \tilde{\phi}_- \psi_-) + (\phi_- \psi_+ + \psi_- \tilde{\phi}_+).
#% \]
#% Every identity below is evaluated \emph{live} in exact $\mathbb{Q}[i]$ arithmetic inside \texttt{STAC = ClC(1, 3, 0)}.

`o0 = staOctBasis.at(0);
`o1 = staOctBasis.at(1);
`o2 = staOctBasis.at(2);
`o3 = staOctBasis.at(3);
`o4 = staOctBasis.at(4);
`o5 = staOctBasis.at(5);
`o6 = staOctBasis.at(6);
`o7 = staOctBasis.at(7);

`imagUnits = [o1, o2, o3, o4, o5, o6, o7];
`all_imag_sq_neg1 = allTrue(map({ : octMul($, $) == -o0 }, imagUnits));

#% Here $o_0 = 1$, $o_1, o_2, o_3 = I\sigma_1, I\sigma_2, I\sigma_3$ span the quaternions $\mathbb{H}$,
#% $o_4 = I = \gamma_0\gamma_1\gamma_2\gamma_3$ is the 4D spacetime pseudoscalar, and
#% $o_5, o_6, o_7 = -\sigma_1, -\sigma_2, -\sigma_3$ are the spatial bivectors.

#% @verify o_k \star o_k = -1 \quad (\forall k \in \{1,\dots,7\}) : all_imag_sq_neg1

#% \section{Dirac Current $J^0$ Equals the Octonion Norm-Squared (Hurwitz Composition Law)}
#% For a Dirac spinor $\psi \in \mathrm{Cl}^+(1,3)$, the timelike component of the STA Dirac current
#% $J = \psi \gamma_0 \tilde{\psi}$ is $J^0(\psi) = \langle \psi \gamma_0 \tilde{\psi} \gamma_0 \rangle_0$.
#% We construct two generic 8-component Dirac spinors $\psi, \phi \in \mathrm{Cl}^+(1,3)$ with distinct
#% non-zero coefficients on all 8 basis blades and verify Lasenby's theorem and Hurwitz's norm-multiplicativity:

`psi = o0 + 2 * o1 - o2 + 3 * o3 + o4 - 2 * o5 + o6 + 2 * o7;
`phi = 2 * o0 - o1 + o2 + o3 - 3 * o4 + o5 + 2 * o6 - o7;

`j0_psi = diracJ0(psi);
`j0_phi = diracJ0(phi);
`j0_prod = diracJ0(octMul(psi, phi));
`oct_norm_psi = scalar(octMul(psi, octConj(psi)));

`dirac_equals_oct_norm = (j0_psi == oct_norm_psi);
`hurwitz_norm_law = (j0_prod == j0_psi * j0_phi);

#% @eval J^0(\psi) = j0_psi
#% @eval J^0(\phi) = j0_phi
#% @eval J^0(\psi \star \phi) = j0_prod
#% @verify J^0(\psi) = \langle \psi \star \psi^* \rangle_0 = \|\psi\|_{\mathbb{O}}^2 : dirac_equals_oct_norm
#% @verify J^0(\psi \star \phi) = J^0(\psi)\, J^0(\phi) \;\; (\text{Hurwitz composition algebra}) : hurwitz_norm_law

#% \section{Alternativity, Non-Associativity, and the Fano Plane in STA}
#% Unlike Clifford multiplication, the octonion product $\star$ is \emph{non-associative} yet strictly
#% \emph{alternative}: any two elements generate an associative subalgebra, so the associator
#% $[a, b, c] = (a \star b)\star c - a \star (b \star c)$ vanishes whenever two arguments coincide.

`left_alt_ok  = isZero(octAssoc(psi, psi, phi));
`right_alt_ok = isZero(octAssoc(psi, phi, phi));
`non_assoc_val = octAssoc(o1, o2, o4);
`is_non_assoc = (isZero(non_assoc_val) == Bool.false);
`anti_assoc_triple = (octMul(octMul(o1, o2), o4) == -octMul(o1, octMul(o2, o4)));

#% @verify [\psi, \psi, \phi] = 0 \;\; (\text{left alternativity on generic 8-spinors}) : left_alt_ok
#% @verify [\psi, \phi, \phi] = 0 \;\; (\text{right alternativity on generic 8-spinors}) : right_alt_ok
#% @verify (o_1 \star o_2) \star o_4 = -\, o_1 \star (o_2 \star o_4) \neq 0 : anti_assoc_triple

#% The seven associative quaternionic lines inside $\mathrm{Im}(\mathbb{O}) \subset \mathrm{Cl}^+(1,3)$
#% form the Fano plane ($o_i \star o_j = o_k$), extracted live from \texttt{STAC}:

#% @hide
`fano_rows = map({ :
  (`i, `j, `k) = $;
  `ok = (octMul(staOctBasis.at(i), staOctBasis.at(j)) == staOctBasis.at(k));
  (i, j, k, ok)
}, octFanoTriples);
`all_fano_ok = allTrue(map({ : (`i, `j, `k, `ok) = $; ok }, fano_rows));
#% @show

#% @table $i$ | $j$ | $k$ | $o_i \star o_j = o_k$ : fano_rows
#% @verify \text{All 7 Fano-plane multiplication triples hold in } \mathrm{Cl}^+(1,3) : all_fano_ok

#% \section{Exceptional Automorphisms $G_2 = \mathrm{Aut}(\mathbb{O})$ and Color $\mathrm{SU}(3)_c = \mathrm{Stab}_{G_2}(I)$}
#% Solving the exact linear derivation system $D(o_i \star o_j) = D(o_i)\star o_j + o_i \star D(o_j)$
#% over $\mathbb{Q}$ on the 7 imaginary STA units $\{o_1, \dots, o_7\}$ yields the 14-dimensional
#% exceptional Lie algebra $\mathfrak{g}_2 = \mathrm{Der}(\mathbb{O})$. Imposing the single geometric
#% condition $D(I) = 0$---fixing the 4D spacetime pseudoscalar $I = o_4$---cuts $\mathfrak{g}_2$ down
#% to the exact 8-dimensional color Lie algebra $\mathfrak{su}(3)_c$, acting directly on the 6D space
#% of STA electromagnetic bivectors $\{I\sigma_1, I\sigma_2, I\sigma_3, -\sigma_1, -\sigma_2, -\sigma_3\}$!

`dim_g2  = octG2Derivations.length;
`dim_su3 = octSU3Derivations.length;
`g2_ok   = allTrue([dim_g2 == 14, octG2Closed]);
`su3_ok  = allTrue([dim_su3 == 8, octSU3Closed]);

# STA bivector norm check: B = E + I*B_mag (6 real bivector components)
`F_em = 3 * o5 - 4 * o6 + 12 * o7 + o1 + 2 * o2 - 2 * o3;
`biv_norm_sq = diracJ0(F_em);
`biv_norm_ok = (biv_norm_sq == 3^2 + 4^2 + 12^2 + 1^2 + 2^2 + 2^2);

#% @eval \dim \mathfrak{g}_2 = \dim \mathrm{Der}(\mathbb{O}) = dim_g2
#% @eval \dim \mathfrak{su}(3)_c = \dim \mathrm{Stab}_{\mathfrak{g}_2}(I) = dim_su3
#% @verify \mathfrak{g}_2 = \mathrm{Der}(\mathbb{O}) \text{ is 14-dimensional and Lie-closed} : g2_ok
#% @verify \mathfrak{su}(3)_c = \{D \in \mathfrak{g}_2 : D(I) = 0\} \text{ is 8-dimensional and Lie-closed} : su3_ok
#% @verify \langle F \gamma_0 \tilde{F} \gamma_0 \rangle_0 = |\mathbf{E}|^2 + |\mathbf{B}|^2 = 178 : biv_norm_ok

#% @hide
allTrue([g2_ok, su3_ok, biv_norm_ok])
#% @show
