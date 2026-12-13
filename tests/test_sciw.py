# tests/test_sciw.py -- Tests for Scientific Wombat (`wlib/sciw.wh`)
#
# Chunk 1: Scoped operator override (`%^overrideOperator`), `sciw.wh` repeating
#          `+`/`-` & `*`/`/` chains, Type*Type preservation, unary `-`, `^`,
#          elementary math functions, and isolation from strict `wombat.wh`.

import math
import os
import sys
import tempfile
import unittest
from fractions import Fraction

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wlint as LINT
import wops as O
import wtype as T
import wuniverse as W


def run_sciw(code: str) -> O.RunResult:
    sciw_wh = os.path.abspath(os.path.join(ROOT, "wlib", "sciw.wh"))
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(f"%/include {sciw_wh}\n" + code)
        tmp_path = tf.name
    try:
        return O.compile_and_run_file(tmp_path)
    finally:
        os.unlink(tmp_path)


class TestSciwCoreEnvironment(unittest.TestCase):
    def test_sciw_arithmetic_chains_promotion_and_type_signatures(self) -> None:
        code = """
        # 1. Exact integers stay exact; mixing with float promotes cleanly (Julia-style)
        `exactAdd = 2 + 3;
        `exactSub = 10 - 3 - 2;
        `exactMul = 6 * 7;
        `exactDiv = 1 / 2;
        `promoAdd = 2 + 1.5;
        `promoMul = 3 * 0.5;

        # 2. Repeating `+`/`-` & `*`/`/` single rounding vs explicit nesting
        `big = 10000000000000000.0;
        `flatSum   = big + 1.0 + 1.0;
        `nestedSum = (big + 1.0) + 1.0;
        `cancelSum = big + 1.0 - big + 1.0;
        `cancelMul = 10.0 / 3.0 * 3.0;

        # 3. Prefix unary `-` and power `^` precedence (`-x^2` = `-(x^2)`, `-0.5 * 4.0` = `-2.0`)
        `negInt = -5;
        `negFloat = -0.5 * 4.0;
        `negPow = -3^2;
        `floatPow = 4.0 ^ 0.5;
        `intPow = 2 ^ 10;

        # 4. Wombat `Type * Type` signatures STILL work verbatim inside sciw.wh!
        `hyp = { Float64`x * Float64`y =>> Float64 : sqrt(x^2 + y^2) };
        `h34 = hyp(3.0, 4.0);

        # 5. Core Wombat proc combine, string concat, and outward-rounded Interval still work!
        `strCat = "sci" + "w";
        `f = { Nat//[0] => Nat : 10 } + { Nat//[1] => Nat : 20 };
        `f1 = f(1);
        `iv = Interval.of(1, 2) + Interval.of(3, 5) - Interval.of(1, 2);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("exactAdd"), T.make_number_singleton(5))
        self.assertEqual(r.get("exactSub"), T.make_number_singleton(5))
        self.assertEqual(r.get("exactMul"), T.make_number_singleton(42))
        self.assertEqual(r.get("exactDiv"), T.make_number_singleton(Fraction(1, 2)))
        self.assertEqual(r.get("promoAdd"), T.make_float64_singleton(3.5))
        self.assertEqual(r.get("promoMul"), T.make_float64_singleton(1.5))

        self.assertEqual(r.get("flatSum"), T.make_float64_singleton(10000000000000002.0))
        self.assertEqual(r.get("nestedSum"), T.make_float64_singleton(10000000000000000.0))
        self.assertEqual(r.get("cancelSum"), T.make_float64_singleton(2.0))
        self.assertEqual(r.get("cancelMul"), T.make_float64_singleton(10.0))

        self.assertEqual(r.get("negInt"), T.make_number_singleton(-5))
        self.assertEqual(r.get("negFloat"), T.make_float64_singleton(-2.0))
        self.assertEqual(r.get("negPow"), T.make_number_singleton(-9))
        self.assertEqual(r.get("floatPow"), T.make_float64_singleton(2.0))
        self.assertEqual(r.get("intPow"), T.make_number_singleton(1024))

        self.assertEqual(r.get("h34"), T.make_float64_singleton(5.0))
        self.assertEqual(r.get("strCat"), T.SingletonType(T.STRING, "sciw"))
        self.assertEqual(r.get("f1"), T.make_number_singleton(20))
        self.assertEqual(r.get("iv"), T.IntervalValueType(2.0, 6.0))

    def test_sciw_elementary_math_functions_and_dist_honesty(self) -> None:
        code = """
        `s0 = sin(0.0);
        `c0 = cos(0.0);
        `sHalfPi = sin(pi / 2.0);
        `tQuarterPi = tan(pi / 4.0);
        `e1 = log(e);
        `exp0 = exp(0.0);
        `aInt = abs(-7);
        `aFlt = abs(-3.5);
        `ang = atan2(1.0, 1.0);
        `badSqrt = sqrt(-1.0);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("s0"), T.make_float64_singleton(0.0))
        self.assertEqual(r.get("c0"), T.make_float64_singleton(1.0))
        self.assertAlmostEqual(r.get("sHalfPi").value, 1.0, places=15)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("tQuarterPi").value, 1.0, places=15)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("e1").value, 1.0, places=15)  # type: ignore[union-attr]
        self.assertEqual(r.get("exp0"), T.make_float64_singleton(1.0))
        self.assertEqual(r.get("aInt"), T.make_number_singleton(7))
        self.assertEqual(r.get("aFlt"), T.make_float64_singleton(3.5))
        self.assertAlmostEqual(r.get("ang").value, math.pi / 4.0, places=15)  # type: ignore[union-attr]
        self.assertEqual(r.get("badSqrt"), T.make_float64_singleton("nan"))

        # Bare Dist STILL rejects `+` and `*` honestly even in sciw.wh!
        self.assertTrue(run_sciw("`d = Dist.uniform([0, 1]); `bad = d + d;").failed)
        self.assertTrue(run_sciw("`d = Dist.uniform([0, 1]); `bad = d * d;").failed)

    def test_wombat_wh_stays_strict_after_sciw_and_sciw_lints_cleanly(self) -> None:
        # Run a sciw program first...
        r_sci = run_sciw("`x = 1.0 + 2.0;")
        self.assertFalse(r_sci.failed, r_sci.scope.fail_reason)
        self.assertEqual(r_sci.get("x"), T.make_float64_singleton(3.0))

        # ...then verify core wombat.wh is completely unaffected and still rejects Float64 `+`!
        r_core = O.compile_and_run_source("`a : Float64 = 1.0; `b : Float64 = 2.0; `c = a + b;")
        self.assertTrue(r_core.failed)
        self.assertIn("Float64", r_core.scope.fail_reason)

        # Verify wlib/sciw.wh itself parses, size-checks, and lints with 0 warnings
        sciw_path = os.path.join(ROOT, "wlib", "sciw.wh")
        with open(sciw_path, "r", encoding="utf-8") as f:
            text = f.read()
        ast = compiler.parse_file(sciw_path)
        W.check_ast_universes(ast)
        self.assertEqual(LINT.lint_ast(ast, sciw_path, text), [])


if __name__ == "__main__":
    unittest.main()
