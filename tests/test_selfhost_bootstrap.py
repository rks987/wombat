"""tests/test_selfhost_bootstrap.py -- Full Self-Hosting Bootstrap Fixed-Point Test.

Verifies the complete Stage 0 -> Stage 1 -> Stage 2 -> Stage 3 bootstrap chain:
  1. Stage 0 (Python `src/wcodegen.py`) compiles `compiler_w/wombat_c.w` into
     `stage1.c` and native binary `stage1` with zero `-Wall -Wextra` warnings.
  2. Stage 1 (native Wombat4 binary) compiles `compiler_w/wombat_c.w` into
     `stage2.c` and native binary `stage2` with `-Wall -Wextra -Werror`.
  3. Stage 0 vs Stage 1 exact C parity: `stage1.c` and `stage2.c` match line-for-line
     on every line after the 1-line generator header comment.
  4. Stage 2 (pure self-hosted binary, zero Python) compiles `compiler_w/wombat_c.w`
     into `stage3.c`, proving `stage2.c == stage3.c` bit-for-bit (fixed point!).
  5. Stage 2 compiles a standalone Wombat4 program (recursion, streams, regions,
     `DisjointUnion`, `Structure`, `Map`) to a native binary and verifies its output.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import wcodegen  # noqa: E402


class TestSelfHostBootstrap(unittest.TestCase):
    def test_stage0_to_stage3_bit_identical_fixed_point(self) -> None:
        wombat_c = os.path.join(ROOT, "compiler_w", "wombat_c.w")
        wlib_dir = os.path.join(ROOT, "wlib")
        rt_dir = os.path.join(ROOT, "runtime")

        with tempfile.TemporaryDirectory(prefix="wombat_bootstrap_") as tmp:
            stage1_bin = os.path.join(tmp, "stage1")
            stage2_bin = os.path.join(tmp, "stage2")
            stage2_c = stage2_bin + ".c"
            stage3_c = os.path.join(tmp, "stage3.c")

            # Stage 0 (Python) -> Stage 1 (native C99 binary, zero warnings)
            stage1_c_src = wcodegen.emit_c_from_file(wombat_c)
            rc, _, cc_err = wcodegen.build_c_binary(stage1_c_src, stage1_bin, strict_warnings=True)
            self.assertEqual(rc, 0, f"Stage 0 -> Stage 1 C build failed:\n{cc_err}")
            self.assertEqual(cc_err.strip(), "", f"Stage 1 compiler warnings:\n{cc_err}")

            # Stage 1 (native) -> Stage 2 (native, with -Wall -Wextra -Werror)
            r12 = subprocess.run(
                [stage1_bin, "build-c", wlib_dir, rt_dir, wombat_c, stage2_bin],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r12.returncode, 0, f"Stage 1 -> Stage 2 failed:\n{r12.stderr}")
            self.assertIn("[wombat-c] OK ->", r12.stdout)

            with open(stage2_c, "r", encoding="utf-8") as f:
                stage2_c_src = f.read()

            # Stage 0 (Python) and Stage 1 (Wombat4) produce identical C99 code after line 1!
            self.assertEqual(
                stage1_c_src.splitlines()[1:],
                stage2_c_src.splitlines()[1:],
                "Stage 0 (Python) and Stage 1 (Self-Hosted Wombat4) emitted divergent C99!",
            )

            # Stage 2 (pure self-hosted, ZERO Python) -> Stage 3 C99
            r23 = subprocess.run(
                [stage2_bin, "emit-c", wlib_dir, wombat_c, stage3_c],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r23.returncode, 0, f"Stage 2 -> Stage 3 failed:\n{r23.stderr}")

            with open(stage3_c, "r", encoding="utf-8") as f:
                stage3_c_src = f.read()

            # Fixed-point proof: Stage 2 and Stage 3 are bit-for-bit identical!
            self.assertEqual(
                stage2_c_src,
                stage3_c_src,
                "Bootstrap fixed-point violation: stage2.c != stage3.c!",
            )
            self.assertGreater(len(stage2_c_src), 1_000_000)

            # Stage 2 compiles & runs a real Wombat4 user program completely without Python!
            wombat_wh = os.path.join(wlib_dir, "wombat.wh")
            demo_w = os.path.join(tmp, "demo.w")
            demo_bin = os.path.join(tmp, "demo")
            demo_src = (
                f"%/include {wombat_wh}\n"
                "%^import wombat.std.list\n"
                "%^import wombat.std.map\n\n"
                "`Expr = DisjointUnion(.num -> Nat, .add -> (Any * Any));\n"
                "`eval = { Expr`e =>> Nat :\n"
                "  e | (\n"
                "    { : $ = Expr.num `n; n } ~\n"
                "    { : $ = Expr.add (`a, `b); eval(a) + eval(b) }\n"
                "  )\n"
                "};\n"
                "`sqStream = {' Nat :\n"
                "  for `k in listRange(5) do yield(k × k) od\n"
                "};\n"
                "`regTotal = withRegion { Region`r :\n"
                "  `acc = regionNew(r, Nat, 0);\n"
                "  for `v in take(5, sqStream) do acc +:= v od;\n"
                "  acc.get\n"
                "};\n"
                "`tree = Expr.add(Expr.num(12), Expr.add(Expr.num(10), Expr.num(20)));\n"
                "(eval(tree), regTotal)\n"
            )
            with open(demo_w, "w", encoding="utf-8") as f:
                f.write(demo_src)

            rd = subprocess.run(
                [stage2_bin, "build-c", wlib_dir, rt_dir, demo_w, demo_bin],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(rd.returncode, 0, f"Stage 2 compiling demo.w failed:\n{rd.stderr}")
            run_demo = subprocess.run([demo_bin], capture_output=True, text=True, check=True)
            # 12 + 10 + 20 = 42, and 0^2 + 1^2 + 2^2 + 3^2 + 4^2 = 30
            self.assertEqual(run_demo.stdout.strip(), "(42, 30)")

    def test_c99_seed_zero_python_bootstrap(self) -> None:
        """Pure C99 seed (`bootstrap/wombat_c.c`) bootstraps Stage 1 -> Stage 2 -> Stage 3 with ZERO Python."""
        seed_c = os.path.join(ROOT, "bootstrap", "wombat_c.c")
        self.assertTrue(os.path.isfile(seed_c), f"Missing C99 bootstrap seed: {seed_c}")
        wombat_c = os.path.join(ROOT, "compiler_w", "wombat_c.w")
        wlib_dir = os.path.join(ROOT, "wlib")
        rt_dir = os.path.join(ROOT, "runtime")
        rt_c = os.path.join(rt_dir, "wombat_rt.c")

        with tempfile.TemporaryDirectory(prefix="wombat_seed_bootstrap_") as tmp:
            seed_bin = os.path.join(tmp, "wombat_seed")
            stage2_bin = os.path.join(tmp, "stage2")
            stage2_c = stage2_bin + ".c"
            stage3_c = os.path.join(tmp, "stage3.c")

            # Compile bootstrap/wombat_c.c directly with cc (zero Python!)
            r_cc = subprocess.run(
                [
                    "cc", "-std=c99", "-O2", "-Wall", "-Wextra", "-Werror",
                    f"-I{rt_dir}", seed_c, rt_c, "-lm", "-o", seed_bin,
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r_cc.returncode, 0, f"Seed C99 compilation failed:\n{r_cc.stderr}")

            # Seed (Stage 1) -> Stage 2 native binary
            r12 = subprocess.run(
                [seed_bin, "build-c", wlib_dir, rt_dir, wombat_c, stage2_bin],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r12.returncode, 0, f"Seed -> Stage 2 failed:\n{r12.stderr}")
            self.assertIn("[wombat-c] OK ->", r12.stdout)

            # Stage 2 -> Stage 3 C99 fixed point
            r23 = subprocess.run(
                [stage2_bin, "emit-c", wlib_dir, wombat_c, stage3_c],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(r23.returncode, 0, f"Stage 2 -> Stage 3 failed:\n{r23.stderr}")

            with open(stage2_c, "r", encoding="utf-8") as f2, open(stage3_c, "r", encoding="utf-8") as f3:
                self.assertEqual(
                    f2.read(),
                    f3.read(),
                    "C99 seed bootstrap fixed-point violation: stage2.c != stage3.c!",
                )


if __name__ == "__main__":
    unittest.main()
