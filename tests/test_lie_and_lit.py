import os
import sys
import tempfile
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "src")))

import wga as GA
import wlit as WLit
import wops as O
import wtype as T


SCIW_WH = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "wlib", "sciw.wh"))
DEMO_W = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "clifford11_1_witt_demo.w"))


def run_sciw(code: str) -> O.RunResult:
    full = f"%/include {SCIW_WH}\n" + code
    return O.compile_and_run_source(full, include_wombat_wh=False)


class TestExactComplexAndLie(unittest.TestCase):
    def test_exact_complex_gaussian_rationals(self):
        r = run_sciw("""
            `z1 = 3 + 4 * im;
            `z2 = 1 - 2 * im;
            `prod = z1 * z2;
            `quot = z1 / z2;
            `i_sq = im * im;
            `i_pow3 = im ^ 3;
            `c1 = conj(z1);
            (prod, quot, i_sq, i_pow3, c1)
        """)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("prod"), T.ExactComplexValueType(GA.CFrac(Fraction(11), Fraction(-2))))
        # (3+4i)/(1-2i) = (3+4i)(1+2i)/5 = (-5 + 10i)/5 = -1 + 2i
        self.assertEqual(r.get("quot"), T.ExactComplexValueType(GA.CFrac(Fraction(-1), Fraction(2))))
        self.assertEqual(r.get("i_sq"), T.make_number_singleton(-1))
        self.assertEqual(r.get("i_pow3"), T.ExactComplexValueType(GA.CFrac(Fraction(0), Fraction(-1))))
        self.assertEqual(r.get("c1"), T.ExactComplexValueType(GA.CFrac(Fraction(3), Fraction(-4))))

    def test_cl11_1_signature_and_multi_digit_blades(self):
        r = run_sciw("""
            `g1  = Cl11_1.e1;
            `g10 = Cl11_1.e10;
            `g11 = Cl11_1.vec(11);
            `g12 = Cl11_1.e12;
            `b12 = Cl11_1.blade([1, 12]);
            `ok_sq = (g1 * g1 == 1);
            `ok_time = (g12 * g12 == -1);
            `ok_anti = isZero(anticomm(g1, g12));
            `ok_blade = (g1 * g12 == b12);
            (ok_sq, ok_time, ok_anti, ok_blade)
        """)
        self.assertFalse(r.failed, r.scope.fail_reason)
        for k in ("ok_sq", "ok_time", "ok_anti", "ok_blade"):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_witt_pairs_car_and_jacobi_identity(self):
        r = run_sciw("""
            `g1 = Cl11_1.e1; `g2 = Cl11_1.e2; `g3 = Cl11_1.e3; `g12 = Cl11_1.e12;
            `pz = wittPair(g1, g2);
            `pt = wittPair(g3, g12);
            `nil_z = isZero(pz.plus * pz.plus);
            `nil_t = isZero(pt.minus * pt.minus);
            `car_z = (anticomm(pz.plus, pz.minus) == 1);
            `car_t = (anticomm(pt.plus, pt.minus) == 1);
            `cross_car = isZero(anticomm(pz.plus, pt.minus));
            `v0_idem = (pz.v0 * pz.v0 == pz.v0);
            `vt_idem = (pt.v0 * pt.v0 == pt.v0);
            `cartan_comm = isZero(comm(pz.H, pt.H));
            # Exact Jacobi identity on spin(3,1) bivectors
            `A = g1 * g2; `B = g2 * g3; `C = g3 * g12;
            `jacobi = isZero(comm(A, comm(B, C)) + comm(B, comm(C, A)) + comm(C, comm(A, B)));
            (nil_z, nil_t, car_z, car_t, cross_car, v0_idem, vt_idem, cartan_comm, jacobi)
        """)
        self.assertFalse(r.failed, r.scope.fail_reason)
        for k in ("nil_z", "nil_t", "car_z", "car_t", "cross_car", "v0_idem", "vt_idem", "cartan_comm", "jacobi"):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_cl11_1_64_spinors_eigenvalues_su3_and_brauer_weyl(self):
        r = run_sciw("""
            `pz = wittPair(Cl11_1.e1, Cl11_1.e2);
            `pt = wittPair(Cl11_1.e3, Cl11_1.e12);
            `py = wittPair(Cl11_1.e4, Cl11_1.e5);
            `pr = wittPair(Cl11_1.e6, Cl11_1.e7);
            `pg = wittPair(Cl11_1.e8, Cl11_1.e9);
            `pb = wittPair(Cl11_1.e10, Cl11_1.e11);
            `basis = spinorBasis([pz, pt, py, pr, pg, pb]);
            `n = basis.length;
            `s0  = basis.at(0);
            `s63 = basis.at(63);
            `ev_vac_z = eigenval(pz.H, s0);
            `ev_vac_t = eigenval(pt.H, s0);
            `ev_top_z = eigenval(pz.H, s63);
            `ev_top_b = eigenval(pb.H, s63);
            # su(3)_c color Chevalley relations
            `T_rg = pr.plus * pg.minus;
            `T_gr = pg.plus * pr.minus;
            `T_gb = pg.plus * pb.minus;
            `T_rb = pr.plus * pb.minus;
            `su3_h = (comm(T_rg, T_gr) == pr.H - pg.H);
            `su3_e = (comm(T_rg, T_gb) == T_rb);
            `lorentz_comm = isZero(comm(Cl11_1.e3 * Cl11_1.e12, T_rg));
            # Brauer-Weyl matrix units: |s0><s0| = s0, |s63><s0| * s0 = s63, and Hermitian adjoint on Lorentz pair!
            `bw00 = brauerWeylOuter(s0, s0);
            `bw_proj = (bw00 == s0);
            `bw_trans = (brauerWeylOuter(s63, s0) * s0 == s63);
            `herm_pt = (conj(pt.plus) == pt.minus);
            `herm_ht = (conj(pt.H) == pt.H);
            (n, ev_vac_z, ev_vac_t, ev_top_z, ev_top_b, su3_h, su3_e, lorentz_comm, bw_proj, bw_trans, herm_pt, herm_ht)
        """)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("n"), T.make_number_singleton(64, T.NAT))
        self.assertEqual(r.get("ev_vac_z"), T.make_number_singleton(Fraction(-1, 2)))
        self.assertEqual(r.get("ev_vac_t"), T.make_number_singleton(Fraction(-1, 2)))
        self.assertEqual(r.get("ev_top_z"), T.make_number_singleton(Fraction(1, 2)))
        self.assertEqual(r.get("ev_top_b"), T.make_number_singleton(Fraction(1, 2)))
        for k in ("su3_h", "su3_e", "lorentz_comm", "bw_proj", "bw_trans", "herm_pt", "herm_ht"):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

        # Check all 64 spinors in Python are distinct & nonzero
        basis_w = r.get("basis")
        self.assertIsInstance(basis_w, T.SingletonType)
        assert isinstance(basis_w, T.SingletonType)
        self.assertEqual(len(basis_w.value), 64)
        unique_terms = {st.terms for st in basis_w.value}
        self.assertEqual(len(unique_terms), 64)
        self.assertTrue(all(len(st.terms) > 0 for st in basis_w.value))

    def test_high_dimension_cl25_1_bosonic_string(self):
        """Sparse bitmask ClC(25, 1) (26D bosonic string) works instantaneously!"""
        r = run_sciw("""
            `Cl25_1 = ClC(25, 1, 0);
            `x1 = Cl25_1.vec(1);
            `x26 = Cl25_1.vec(26);
            `p = wittPair(x1, x26);
            `ok = (anticomm(p.plus, p.minus) == 1);
            ok
        """)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("ok"), T.SingletonType(T.BOOL, True))

    def test_eigenval_fails_on_non_eigenstate(self):
        r = run_sciw("""
            `pz = wittPair(Cl11_1.e1, Cl11_1.e2);
            `bad = eigenval(pz.H, Cl11_1.e1);
            bad
        """)
        self.assertTrue(r.failed)


class TestLiterateWombat(unittest.TestCase):
    def test_literate_demo_emits_tex_and_compiles_pdf(self):
        with tempfile.TemporaryDirectory(prefix="wlit_test_") as tmpd:
            tex_p = os.path.join(tmpd, "out.tex")
            pdf_p = os.path.join(tmpd, "out.pdf")
            res = WLit.render_literate(DEMO_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 10)
            self.assertEqual(res.table_count, 1)
            self.assertTrue(os.path.isfile(tex_p))
            self.assertTrue(os.path.isfile(pdf_p))
            self.assertGreater(os.path.getsize(pdf_p), 5000)
            with open(tex_p, "r", encoding="utf-8") as f:
                tex = f.read()
            self.assertIn(r"\dim S = 64", tex)
            self.assertIn(r"(\mathrm{verified}\;\checkmark)", tex)
            self.assertIn(r"Vacuum (000000)", tex)
            self.assertIn(r"-\frac{1}{2}", tex)

    def test_literate_verify_rejects_false_claim(self):
        src = f"""#% @title False Claim Test
#% @hide
%/include {SCIW_WH}
#% @show
`bad_check = (1 + 1 == 3);
#% @verify 1 + 1 = 3 : bad_check
bad_check
"""
        with tempfile.TemporaryDirectory(prefix="wlit_bad_") as tmpd:
            src_p = os.path.join(tmpd, "bad.w")
            with open(src_p, "w", encoding="utf-8") as f:
                f.write(src)
            with self.assertRaises(WLit.LiterateError):
                WLit.render_literate(src_p)


if __name__ == "__main__":
    unittest.main()
