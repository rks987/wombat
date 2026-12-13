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

    def test_matrices_vectors_solve_det_inv_and_errors(self) -> None:
        code = """
        `A = mat([[3.0, 1.0], [1.0, 2.0]]);
        `b = vec([9.0, 8.0]);
        `x = A \\ b;
        `check = norm(A * x - b);
        `dA = det(A);
        `trA = trace(A);
        `Ainv = inv(A);
        `idErr = norm(A * Ainv - eye(2));
        `A2 = A ^ 2;
        `A0 = A ^ 0;
        `Aneg1 = A ^ (-1);
        `invDiff = norm(Aneg1 - Ainv);
        `AT = Aᵀ;
        `a01 = A.at(0, 1);
        `rowsA = A.rows;
        `colsA = A.cols;
        `u = vec([3.0, 4.0]);
        `v = vec([1.0, 2.0]);
        `uvDot = u · v;
        `uNorm = norm(u);
        `scaled = (2.0 * u - v) / 2.0;
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        x = r.get("x")
        self.assertIsInstance(x, T.TensorValueType)
        assert isinstance(x, T.TensorValueType)
        self.assertEqual(x.shape, (2,))
        self.assertAlmostEqual(x.data[0], 2.0, places=12)
        self.assertAlmostEqual(x.data[1], 3.0, places=12)

        self.assertLess(r.get("check").value, 1e-12)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("dA").value, 5.0, places=12)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("trA").value, 5.0, places=12)  # type: ignore[union-attr]
        self.assertLess(r.get("idErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("invDiff").value, 1e-12)  # type: ignore[union-attr]
        self.assertEqual(r.get("A2"), T.TensorValueType((2, 2), ("up", "down"), (10.0, 5.0, 5.0, 5.0)))
        self.assertEqual(r.get("A0"), T.TensorValueType((2, 2), ("up", "down"), (1.0, 0.0, 0.0, 1.0)))
        self.assertEqual(r.get("AT"), T.TensorValueType((2, 2), ("up", "down"), (3.0, 1.0, 1.0, 2.0)))
        self.assertEqual(r.get("a01"), T.make_float64_singleton(1.0))
        self.assertEqual(r.get("rowsA"), T.make_number_singleton(2))
        self.assertEqual(r.get("colsA"), T.make_number_singleton(2))
        self.assertEqual(r.get("uvDot"), T.make_float64_singleton(11.0))
        self.assertEqual(r.get("uNorm"), T.make_float64_singleton(5.0))
        self.assertEqual(r.get("scaled"), T.TensorValueType((2,), ("up",), (2.5, 3.0)))

        # Shape mismatches and singular matrices fail cleanly
        self.assertTrue(run_sciw("`bad = vec([1.0, 2.0]) + vec([1.0, 2.0, 3.0]);").failed)
        self.assertTrue(run_sciw("`bad = mat([[1.0, 2.0]]) * mat([[1.0, 2.0]]);").failed)
        self.assertTrue(run_sciw("`bad = inv(mat([[1.0, 2.0], [2.0, 4.0]]));").failed)
        self.assertTrue(run_sciw("`bad = mat([[1.0, 2.0], [2.0, 4.0]]) \\ vec([3.0, 6.0]);").failed)

    def test_rank_pq_tensors_variance_contraction_metric_and_einsum(self) -> None:
        code = """
        `u = vec([1.0, 2.0]);
        `w = covec([3.0, 4.0]);
        `paired = w * u;
        `T = u ⊗ w;
        `trT = contract(T, 0, 1);

        # Minkowski 2D metric g = diag(1, -1): lower u -> covector, pair with u -> 1^2 - 2^2 = -3
        `g = tensor([2, 2], ["down", "down"], [1.0, 0.0, 0.0, -1.0]);
        `gInv = tensor([2, 2], ["up", "up"], [1.0, 0.0, 0.0, -1.0]);
        `uLow = lowerIdx(g, u, 0);
        `minkSq = uLow * u;
        `uBack = raiseIdx(gInv, uLow, 0);

        # Einstein summation
        `A = mat([[1.0, 2.0], [3.0, 4.0]]);
        `B = mat([[5.0, 6.0], [7.0, 8.0]]);
        `einMul = einsum("ij,jk->ik", A, B);
        `einTr = einsum("ii->", A);
        `einOut = einsum("i,j->ij", u, w);

        # Symmetry subtypes
        `skew = tensor([2, 2], ["down", "down"], [0.0, 1.0, -1.0, 0.0]);
        `symG : SymTensor = g;
        `altS : AltTensor = skew;
        `isSymA = isSymmetric(A);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("paired"), T.make_float64_singleton(11.0))
        self.assertEqual(r.get("trT"), T.make_float64_singleton(11.0))
        self.assertEqual(r.get("uLow"), T.TensorValueType((2,), ("down",), (1.0, -2.0)))
        self.assertEqual(r.get("minkSq"), T.make_float64_singleton(-3.0))
        self.assertEqual(r.get("uBack"), T.TensorValueType((2,), ("up",), (1.0, 2.0)))
        self.assertEqual(r.get("einMul"), T.TensorValueType((2, 2), ("up", "down"), (19.0, 22.0, 43.0, 50.0)))
        self.assertEqual(r.get("einTr"), T.make_float64_singleton(5.0))
        self.assertEqual(r.get("einOut"), r.get("T"))
        self.assertEqual(r.get("isSymA"), T.SingletonType(T.BOOL, False))

        # Variance discipline: cannot add vec + covec, cannot multiply vec * vec,
        # and cannot contract two 'up' indices without a metric!
        self.assertTrue(run_sciw("`bad = vec([1.0, 2.0]) + covec([1.0, 2.0]);").failed)
        self.assertTrue(run_sciw("`bad = vec([1.0, 2.0]) * vec([1.0, 2.0]);").failed)
        self.assertTrue(run_sciw("`T = vec([1.0, 2.0]) ⊗ vec([3.0, 4.0]); `bad = contract(T, 0, 1);").failed)
        self.assertTrue(run_sciw('`bad : AltTensor = tensor([2, 2], ["down", "down"], [1.0, 0.0, 0.0, 1.0]);').failed)


if __name__ == "__main__":
    unittest.main()
