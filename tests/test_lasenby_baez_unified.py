import os
import sys
import tempfile
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "src")))

import wlit as WLit
import wops as O
import wtype as T


LASENBY_W = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "lasenby_sta_octonions.w"))
BAEZ_W    = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "baez_e7_three_generations.w"))
UNIFIED_W = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "unified_sta_e7_clifford11_1.w"))


class TestLasenbySTAOctonions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = O.compile_and_run_file(LASENBY_W)

    def test_sta_octonions_dirac_norm_fano_g2_su3(self):
        r = self.r
        self.assertFalse(r.failed, r.scope.fail_reason)
        for k in (
            "all_imag_sq_neg1",
            "dirac_equals_oct_norm",
            "hurwitz_norm_law",
            "left_alt_ok",
            "right_alt_ok",
            "is_non_assoc",
            "anti_assoc_triple",
            "all_fano_ok",
            "g2_ok",
            "su3_ok",
            "biv_norm_ok",
        ):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)
        self.assertEqual(r.get("dim_g2"), T.make_number_singleton(14, T.NAT))
        self.assertEqual(r.get("dim_su3"), T.make_number_singleton(8, T.NAT))
        self.assertEqual(r.get("biv_norm_sq"), T.make_number_singleton(178, T.NAT))

    def test_lasenby_literate_pdf(self):
        with tempfile.TemporaryDirectory(prefix="wlit_las_") as tmpd:
            pdf_p = os.path.join(tmpd, "lasenby.pdf")
            tex_p = os.path.join(tmpd, "lasenby.tex")
            res = WLit.render_literate(LASENBY_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 5)
            self.assertEqual(res.table_count, 1)
            self.assertGreater(os.path.getsize(pdf_p), 30000)


class TestBaezE7ThreeGenerations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = O.compile_and_run_file(BAEZ_W)

    def test_e7_roots_branchings_and_21_anomalies(self):
        r = self.r
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("n_roots"), T.make_number_singleton(126, T.NAT))
        self.assertEqual(r.get("dim_e7"), T.make_number_singleton(133, T.NAT))
        det_w = r.get("det_E7")
        self.assertIsInstance(det_w, T.SingletonType)
        assert isinstance(det_w, T.SingletonType)
        self.assertAlmostEqual(float(det_w.value), 2.0, places=9)
        for k in (
            "all_roots_norm2",
            "e7_basic_ok",
            "su8_branch_ok",
            "gen3_branch_ok",
            "gen1_ok",
            "gen2_ok",
            "gen3_ok",
            "all_3_gens_ok",
        ):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_baez_literate_pdf(self):
        with tempfile.TemporaryDirectory(prefix="wlit_baez_") as tmpd:
            pdf_p = os.path.join(tmpd, "baez.pdf")
            tex_p = os.path.join(tmpd, "baez.tex")
            res = WLit.render_literate(BAEZ_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 3)
            self.assertEqual(res.table_count, 2)
            self.assertGreater(os.path.getsize(pdf_p), 30000)


class TestUnifiedSynthesis(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.r = O.compile_and_run_file(UNIFIED_W)

    def test_all_three_unified_bridges_verified(self):
        r = self.r
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("ham_trY2"), T.make_number_singleton(Fraction(10, 3)))
        self.assertEqual(r.get("ham_trQ2"), T.make_number_singleton(Fraction(16, 3)))
        self.assertEqual(r.get("ham_trT32"), T.make_number_singleton(2, T.NAT))
        self.assertEqual(r.get("gut_sin2_thetaW"), T.make_number_singleton(Fraction(3, 8)))
        self.assertEqual(r.get("total_3gen_spinors"), T.make_number_singleton(192, T.NAT))
        self.assertEqual(r.get("dim_f4"), T.make_number_singleton(52, T.NAT))
        self.assertEqual(r.get("dim_e6"), T.make_number_singleton(78, T.NAT))
        self.assertEqual(r.get("dim_e7"), T.make_number_singleton(133, T.NAT))
        self.assertEqual(r.get("dim_e8"), T.make_number_singleton(248, T.NAT))
        for k in ("rank_bridge_ok", "spectra_match_ok", "lorentz_spin10_ok", "magic_and_sta_ok"):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_unified_literate_pdf(self):
        with tempfile.TemporaryDirectory(prefix="wlit_uni_") as tmpd:
            pdf_p = os.path.join(tmpd, "unified.pdf")
            tex_p = os.path.join(tmpd, "unified.tex")
            res = WLit.render_literate(UNIFIED_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 5)
            self.assertEqual(res.table_count, 1)
            self.assertGreater(os.path.getsize(pdf_p), 40000)


if __name__ == "__main__":
    unittest.main()
