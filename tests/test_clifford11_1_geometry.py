import os
import sys
import tempfile
import unittest
from fractions import Fraction

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "src")))

import wlit as WLit
import wops as O
import wtype as T


GEOM_W = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "examples", "clifford11_1_geometry.w"))


class TestClifford11_1Geometry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.run_res = O.compile_and_run_file(GEOM_W)

    def test_program_succeeds_without_errors(self):
        self.assertFalse(self.run_res.failed, self.run_res.scope.fail_reason)

    def test_spinor_space_and_brauer_weyl_completeness(self):
        r = self.run_res
        self.assertEqual(r.get("dim_S"), T.make_number_singleton(64, T.NAT))
        self.assertEqual(r.get("n_16L"), T.make_number_singleton(16, T.NAT))
        self.assertEqual(r.get("n_16R"), T.make_number_singleton(16, T.NAT))
        self.assertEqual(r.get("vac_idem"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("bw_identity"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("gamma10_sq"), T.SingletonType(T.BOOL, True))

    def test_commuting_lorentz_and_spin10_all_270_brackets(self):
        r = self.run_res
        self.assertEqual(r.get("n_spin10"), T.make_number_singleton(45, T.NAT))
        for k in (
            "lorentz_JJ",
            "lorentz_JK",
            "lorentz_KK",
            "lorentz_spin10_comm",
            "chirality_lock_L",
            "chirality_lock_R",
        ):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)

    def test_standard_model_gauge_algebra_closure(self):
        r = self.run_res
        for k in (
            "su3_closed",
            "su3_herm",
            "su2L_closed",
            "su2R_closed",
            "gauge_direct_sum",
            "singlets_annihilated",
        ):
            self.assertEqual(r.get(k), T.SingletonType(T.BOOL, True), k)
        self.assertEqual(r.get("n_singlets"), T.make_number_singleton(8, T.NAT))
        self.assertEqual(r.get("n_doublets"), T.make_number_singleton(8, T.NAT))

    def test_standard_model_16_fermion_multiplet_counts(self):
        rows_w = self.run_res.get("sm_rows")
        self.assertIsInstance(rows_w, T.SingletonType)
        assert isinstance(rows_w, T.SingletonType)
        self.assertEqual(len(rows_w.value), 16)
        counts = {}
        for row in rows_w.value:
            self.assertIsInstance(row, T.TupleType)
            lbl_w = row.members[0]
            if isinstance(lbl_w, T.ConstantType):
                lbl = lbl_w.raw.strip('"')
            else:
                self.assertIsInstance(lbl_w, T.SingletonType)
                lbl = str(lbl_w.value)
            counts[lbl] = counts.get(lbl, 0) + 1
        self.assertEqual(
            counts,
            {
                "nu_L": 1,
                "e_L": 1,
                "u_L": 3,
                "d_L": 3,
                "nu_R^c": 1,
                "e_R^c": 1,
                "u_R^c": 3,
                "d_R^c": 3,
            },
        )

    def test_all_seven_chiral_anomalies_cancel_exactly(self):
        r = self.run_res
        self.assertEqual(r.get("n_colored"), T.make_number_singleton(12, T.NAT))
        for k in ("anom_grav_Y", "anom_Y3", "anom_SU2_Y", "anom_SU3_Y", "anom_Q", "anom_BL", "anom_BL3"):
            self.assertEqual(r.get(k), T.make_number_singleton(0, T.NAT), k)
        self.assertEqual(r.get("all_anomalies_zero"), T.SingletonType(T.BOOL, True))

    def test_electroweak_higgs_doublet_and_yukawa_transitions(self):
        r = self.run_res
        self.assertEqual(r.get("higgs_doublet_ok"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("yukawa_ok"), T.SingletonType(T.BOOL, True))

    def test_literate_pdf_and_latex_build(self):
        with tempfile.TemporaryDirectory(prefix="wlit_geom_") as tmpd:
            tex_p = os.path.join(tmpd, "geom.tex")
            pdf_p = os.path.join(tmpd, "geom.pdf")
            res = WLit.render_literate(GEOM_W, pdf_path=pdf_p, tex_path=tex_p)
            self.assertEqual(res.eval_count, 7)
            self.assertEqual(res.table_count, 1)
            self.assertTrue(os.path.isfile(pdf_p))
            self.assertGreater(os.path.getsize(pdf_p), 50000)
            with open(tex_p, "r", encoding="utf-8") as f:
                tex = f.read()
            self.assertIn("nu\\_L", tex)
            self.assertIn("u\\_L", tex)
            self.assertIn(r"270", tex)


if __name__ == "__main__":
    unittest.main()
