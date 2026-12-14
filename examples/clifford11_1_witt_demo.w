#% @title Exact $\mathbb{C} \otimes \mathrm{Cl}(11,1)$ Witt Spinors and $\mathfrak{su}(3)_c \oplus \mathfrak{spin}(3,1)$ Commutation
#% @author Verified live by Wombat4 (\texttt{sciw.wh} + \texttt{wlit.py})
#% @hide
%/include ../wlib/sciw.wh
#% @show

#% \section{The 12-Dimensional Complexified Clifford Algebra $\mathbb{C} \otimes \mathrm{Cl}(11,1)$}
#% Following Hamilton \& McMaken (\emph{Clifford(11,1) String Theory I: Geometry}, 2026), we work in the
#% exact Gaussian-rational complexified Clifford algebra $\mathbb{C} \otimes \mathrm{Cl}(11,1)$ over $\mathbb{Q}[i]$
#% with 11 spacelike generators $e_1, \dots, e_{11}$ ($e_k^2 = +1$) and 1 timelike generator $e_{12}$ ($e_{12}^2 = -1$).
#% Every expression below is evaluated with \emph{exact} $\mathbb{Q}[i]$ arithmetic (zero floating-point drift).

`g1 = Cl11_1.e1;   `g2 = Cl11_1.e2;
`g3 = Cl11_1.e3;   `g12 = Cl11_1.e12;
`g4 = Cl11_1.e4;   `g5 = Cl11_1.e5;
`g6 = Cl11_1.e6;   `g7 = Cl11_1.e7;
`g8 = Cl11_1.e8;   `g9 = Cl11_1.e9;
`g10 = Cl11_1.e10; `g11 = Cl11_1.e11;

`g1_sq  = g1 * g1;
`g12_sq = g12 * g12;

#% @eval e_1^2 = g1_sq
#% @eval e_{12}^2 = g12_sq

#% \section{Six Witt Raising/Lowering Pairs $(z, t, y, r, g, b)$}
#% Pairing the 12 basis vectors into 2 spacetime pairs $\{e_1, e_2\} \mapsto z$ (spin), $\{e_3, e_{12}\} \mapsto t$ (boost)
#% and 4 internal pairs $\{e_4, e_5\} \mapsto y$, $\{e_6, e_7\} \mapsto r$, $\{e_8, e_9\} \mapsto g$, $\{e_{10}, e_{11}\} \mapsto b$
#% constructs six commuting Cartan bivectors $H_k$ and six fermionic raising/lowering operators $\gamma_k^\pm$.

`pz = wittPair(g1, g2);
`pt = wittPair(g3, g12);
`py = wittPair(g4, g5);
`pr = wittPair(g6, g7);
`pg = wittPair(g8, g9);
`pb = wittPair(g10, g11);

`gp_z = pz.plus;
`H_z  = pz.H;
`H_t  = pt.H;
`car_z = anticomm(pz.plus, pz.minus);
`nil_z = pz.plus * pz.plus;
`car_t = anticomm(pt.plus, pt.minus);
`comm_zt = comm(H_z, H_t);

#% @eval \gamma_z^+ = gp_z
#% @eval H_z = H_z
#% @eval H_t = H_t
#% @eval \{\gamma_z^+, \gamma_z^-\} = car_z
#% @eval (\gamma_z^+)^2 = nil_z
#% @eval \{\gamma_t^+, \gamma_t^-\} = car_t
#% @eval [H_z, H_t] = comm_zt

#% \section{64-Dimensional Minimal Left Ideal Spinor Basis}
#% Taking the product of all six primitive idempotents $v_0 = v_{0,z} v_{0,t} v_{0,y} v_{0,r} v_{0,g} v_{0,b}$
#% and acting with all subsets of $\{\gamma_z^+, \gamma_t^+, \gamma_y^+, \gamma_r^+, \gamma_g^+, \gamma_b^+\}$
#% generates the full 64-component $\mathrm{Spin}(11,1)$ spinor space.

`basis = spinorBasis([pz, pt, py, pr, pg, pb]);
`dim_spinor = basis.length;
`vac = basis.at(0);
`vac_idem = (vac * vac == vac);

#% We verify live that $\dim S = @{dim_spinor}$ and that the vacuum state is an exact primitive idempotent:

#% @verify v_0^2 = v_0 : vac_idem

#% \section{Color $\mathfrak{su}(3)_c$ Ladder Operators and Spacetime Commutation}
#% From the color Witt pairs $(r, g, b)$ we form the color ladder generators
#% $T_{rg} = \gamma_r^+ \gamma_g^-$, $T_{gr} = \gamma_g^+ \gamma_r^-$, $T_{gb} = \gamma_g^+ \gamma_b^-$,
#% and $T_{rb} = \gamma_r^+ \gamma_b^-$. Exact Clifford multiplication verifies the $\mathfrak{su}(3)_c$
#% Chevalley relations and exact commutation with Lorentz spacetime $\mathfrak{spin}(3,1)$:

`T_rg = pr.plus * pg.minus;
`T_gr = pg.plus * pr.minus;
`T_gb = pg.plus * pb.minus;
`T_rb = pr.plus * pb.minus;

`su3_cartan_ok = (comm(T_rg, T_gr) == pr.H - pg.H);
`su3_ladder_ok = (comm(T_rg, T_gb) == T_rb);
`lorentz_color_comm = comm(g3 * g12, T_rg);

#% @verify [T_{rg}, T_{gr}] = H_r - H_g : su3_cartan_ok
#% @verify [T_{rg}, T_{gb}] = T_{rb} : su3_ladder_ok
#% @eval [e_3 e_{12}, T_{rg}] = lorentz_color_comm

#% \section{Exact Cartan Eigenvalues of Selected 6-Bit Spinors}
#% Every basis state $\psi_k \in S$ is a simultaneous eigenstate of all six Cartan operators
#% $(H_z, H_t, H_y, H_r, H_g, H_b)$ with exact eigenvalues $\pm \tfrac{1}{2}$.

#% @hide
`s_vac = basis.at(0);
`s_z   = basis.at(1);
`s_t   = basis.at(2);
`s_r   = basis.at(8);
`s_g   = basis.at(16);
`s_b   = basis.at(32);
`s_all = basis.at(63);

`eigen_table = [
  ("Vacuum (000000)", eigenval(pz.H, s_vac), eigenval(pt.H, s_vac), eigenval(py.H, s_vac), eigenval(pr.H, s_vac), eigenval(pg.H, s_vac), eigenval(pb.H, s_vac)),
  ("Spin-up z",       eigenval(pz.H, s_z),   eigenval(pt.H, s_z),   eigenval(py.H, s_z),   eigenval(pr.H, s_z),   eigenval(pg.H, s_z),   eigenval(pb.H, s_z)),
  ("Boost-up t",      eigenval(pz.H, s_t),   eigenval(pt.H, s_t),   eigenval(py.H, s_t),   eigenval(pr.H, s_t),   eigenval(pg.H, s_t),   eigenval(pb.H, s_t)),
  ("Red bit r",       eigenval(pz.H, s_r),   eigenval(pt.H, s_r),   eigenval(py.H, s_r),   eigenval(pr.H, s_r),   eigenval(pg.H, s_r),   eigenval(pb.H, s_r)),
  ("Green bit g",     eigenval(pz.H, s_g),   eigenval(pt.H, s_g),   eigenval(py.H, s_g),   eigenval(pr.H, s_g),   eigenval(pg.H, s_g),   eigenval(pb.H, s_g)),
  ("Blue bit b",      eigenval(pz.H, s_b),   eigenval(pt.H, s_b),   eigenval(py.H, s_b),   eigenval(pr.H, s_b),   eigenval(pg.H, s_b),   eigenval(pb.H, s_b)),
  ("Top (111111)",    eigenval(pz.H, s_all), eigenval(pt.H, s_all), eigenval(py.H, s_all), eigenval(pr.H, s_all), eigenval(pg.H, s_all), eigenval(pb.H, s_all))
];
#% @show

#% @table State | $H_z$ | $H_t$ | $H_y$ | $H_r$ | $H_g$ | $H_b$ : eigen_table

#% @hide
dim_spinor
#% @show
