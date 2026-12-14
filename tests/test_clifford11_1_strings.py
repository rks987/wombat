import os
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "src")))

import wlit as WLit
import wops as O
import wtype as T


STRINGS_W = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "clifford11_1_strings.w"))


class TestClifford11_1Strings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.run_res = O.compile_and_run_file(STRINGS_W)

    def test_program_succeeds_without_errors(self):
        self.assertFalse(self.run_res.failed, self.run_res.scope.fail_reason)

    def test_26d_bosonic_oscillators_and_emergent_central_charge(self):
        r = self.run_res
        self.assertEqual(r.get("vir_ladder_ok"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("c_m1"), T.make_number_singleton(0, T.NAT))
        self.assertEqual(r.get("c_m2"), T.make_number_singleton(13, T.NAT))
        self.assertEqual(r.get("c_m3"), T.make_number_singleton(52, T.NAT))
        self.assertEqual(r.get("c_m4"), T.make_number_singleton(130, T.NAT))
        self.assertEqual(r.get("central_26_ok"), T.SingletonType(T.BOOL, True))

    def test_verma_module_intercept_and_critical_dimension_26(self):
        r = self.run_res
        self.assertEqual(r.get("chi1_check"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("crit_26_ok"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("noncrit_12_ok"), T.SingletonType(T.BOOL, True))

    def test_14d_su8_compactification_cartan_and_roots(self):
        r = self.run_res
        det_w = r.get("det_A7")
        self.assertIsInstance(det_w, T.SingletonType)
        assert isinstance(det_w, T.SingletonType)
        self.assertAlmostEqual(float(det_w.value), 8.0, places=9)
        self.assertEqual(r.get("n_roots_A7"), T.make_number_singleton(56, T.NAT))
        self.assertEqual(r.get("dim_su8"), T.make_number_singleton(63, T.NAT))
        self.assertEqual(r.get("dim_total"), T.make_number_singleton(26, T.NAT))
        self.assertEqual(r.get("all_roots_len2"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("all_roots_massless"), T.SingletonType(T.BOOL, True))

    def test_chan_paton_g2_10_u16_all_256_generators(self):
        r = self.run_res
        self.assertEqual(r.get("n_b2"), T.make_number_singleton(45, T.NAT))
        self.assertEqual(r.get("n_b6"), T.make_number_singleton(210, T.NAT))
        self.assertEqual(r.get("n_b10"), T.make_number_singleton(1, T.NAT))
        self.assertEqual(r.get("dim_G2_10"), T.make_number_singleton(256, T.NAT))
        for k in ("G2_dim_ok", "G2_antiHerm", "G2_preserves_chiral", "G2_commutes_lorentz"):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_literate_pdf_and_latex_build(self):
        with tempfile.TemporaryDirectory(prefix="wlit_str_") as tmpd:
            tex_p = os.path.join(tmpd, "strings.tex")
            pdf_p = os.path.join(tmpd, "strings.pdf")
            res = WLit.render_literate(STRINGS_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 10)
            self.assertEqual(res.table_count, 1)
            self.assertTrue(os.path.isfile(pdf_p))
            self.assertGreater(os.path.getsize(pdf_p), 40000)
            with open(tex_p, "r", encoding="utf-8") as f:
                tex = f.read()
            self.assertIn("256", tex)
            self.assertIn("130", tex)
            self.assertIn("-7", tex)


if __name__ == "__main__":
    unittest.main()
