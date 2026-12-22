# test_selfhost_sciw_lit.py -- End-to-End Tests for Pure-Native Scientific Engines (`wlib/sciw/`)
#                              and Native Literate Wombat PDF Generator (`build/wombat_c literate`)
#
# Uses ZERO imports from `src/` — drives the compiled native binary `build/wombat_c` directly!

import os
import subprocess
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WLIB = os.path.join(ROOT, "wlib")
RUNTIME = os.path.join(ROOT, "runtime")
WOMBAT_C = os.path.join(ROOT, "build", "wombat_c")


def _ensure_wombat_c() -> str:
    if not os.path.exists(WOMBAT_C):
        res = subprocess.run(["make", "bootstrap"], cwd=ROOT, capture_output=True, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"make bootstrap failed:\n{res.stdout}\n{res.stderr}")
    return WOMBAT_C


class TestSelfHostedSciwAndLiterate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bin = _ensure_wombat_c()

    def test_native_sciw_ga_tensor_units_builds_and_runs(self) -> None:
        with tempfile.TemporaryDirectory(prefix="wsciw_test_") as tmpd:
            out_bin = os.path.join(tmpd, "sciw_demo")
            src = os.path.join(ROOT, "examples", "sciw_ga_tensor_units.w")
            res = subprocess.run(
                [self.bin, "build-c", WLIB, RUNTIME, src, out_bin],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            run = subprocess.run([out_bin], capture_output=True, text=True, timeout=30)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertEqual(run.stdout.strip(), "6")

    def test_native_literate_physics_papers_and_pdf(self) -> None:
        cases = [
            ("clifford11_1_witt_demo.w", [r"\dim S = 64", r"\mathrm{verified}\;\checkmark", r"Top (111111)"]),
            ("clifford11_1_strings.w", [r"c = D = 26", r"1{,}536", r"\mathrm{verified}\;\checkmark"]),
            ("lasenby_sta_octonions.w", [r"\dim \mathfrak{g}_2", r"= 14", r"= 8", r"\mathrm{verified}\;\checkmark"]),
            ("baez_e7_three_generations.w", [r"= 126", r"= 133", r"Generation 3", r"\mathrm{verified}\;\checkmark"]),
        ]
        with tempfile.TemporaryDirectory(prefix="wlit_test_") as tmpd:
            for fname, expected_snippets in cases:
                src = os.path.join(ROOT, "examples", fname)
                stem = os.path.splitext(fname)[0]
                out_pdf = os.path.join(tmpd, f"{stem}.pdf")
                out_tex = os.path.join(tmpd, f"{stem}.tex")
                res = subprocess.run(
                    [self.bin, "literate", WLIB, RUNTIME, src, out_pdf, out_tex],
                    cwd=ROOT,
                    capture_output=True,
                    text=True,
                    timeout=90,
                )
                self.assertEqual(res.returncode, 0, f"{fname} failed:\n{res.stdout}\n{res.stderr}")
                self.assertTrue(os.path.isfile(out_tex))
                self.assertTrue(os.path.isfile(out_pdf))
                with open(out_tex, "r", encoding="utf-8") as f:
                    tex = f.read()
                for snip in expected_snippets:
                    self.assertIn(snip, tex, f"Missing snippet {snip!r} in {fname}")
                with open(out_pdf, "rb") as f:
                    magic = f.read(5)
                self.assertEqual(magic, b"%PDF-", f"Invalid PDF output for {fname}")

    def test_native_literate_aborts_on_false_verify(self) -> None:
        with tempfile.TemporaryDirectory(prefix="wlit_neg_") as tmpd:
            bad_w = os.path.join(tmpd, "bad_lit.w")
            out_tex = os.path.join(tmpd, "bad_lit.tex")
            sciw_abs = os.path.join(WLIB, "sciw.wh")
            with open(bad_w, "w", encoding="utf-8") as f:
                f.write(
                    f"%/include {sciw_abs}\n"
                    "`badCheck = (2 + 2 == 5);\n"
                    "#% @verify 2 + 2 = 5 : badCheck\n"
                    "badCheck\n"
                )
            res = subprocess.run(
                [self.bin, "tex", WLIB, RUNTIME, bad_w, out_tex],
                cwd=ROOT,
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertNotEqual(res.returncode, 0)
            self.assertIn("@verify 'badCheck'", res.stderr)
            self.assertFalse(os.path.exists(out_tex))


if __name__ == "__main__":
    unittest.main()
