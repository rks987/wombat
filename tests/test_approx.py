# test_approx.py -- Tests for Approximate Numbers (Float64, FiniteFloat64, Interval, Dist & RV)

import os
import sys
import unittest
from fractions import Fraction

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wuniverse as W
import wtype as T
import wops as O
import wlint as LINT


class TestApproximateNumbers(unittest.TestCase):
    def test_float64_lattice_and_pullback(self) -> None:
        # FiniteFloat64 isa Rational AND isa Float64; Float64 is NOT isa Real!
        self.assertTrue(T.is_subtype(T.FINITE_FLOAT64, T.RATIONAL))
        self.assertTrue(T.is_subtype(T.FINITE_FLOAT64, T.REAL))
        self.assertTrue(T.is_subtype(T.FINITE_FLOAT64, T.FLOAT64))
        self.assertFalse(T.is_subtype(T.FLOAT64, T.REAL))
        self.assertFalse(T.is_subtype(T.FLOAT64, T.RATIONAL))
        # Adhesive pullback: Intersection(Float64, Real) == FiniteFloat64!
        self.assertEqual(T.meet(T.FLOAT64, T.REAL), T.FINITE_FLOAT64)
        self.assertEqual(T.meet(T.FLOAT64, T.RATIONAL), T.FINITE_FLOAT64)

    def test_float64_rejects_exact_plus_and_times(self) -> None:
        r_add = O.compile_and_run_source("`a : Float64 = 1.0; `b : Float64 = 2.0; `c = a + b;")
        self.assertTrue(r_add.failed)
        self.assertIn("not associative", r_add.scope.fail_reason)

        r_mul = O.compile_and_run_source("`a : Float64 = 1.0; `b : Float64 = 2.0; `c = a × b;")
        self.assertTrue(r_mul.failed)
        self.assertIn("not associative", r_mul.scope.fail_reason)

    def test_repeating_approx_add_shewchuk_vs_explicit_nesting(self) -> None:
        code = """
        `big : Float64 = 10000000000000000.0;
        `one : Float64 = 1.0;
        `flatSum   = big +' one +' one;
        `permSum   = one +' big +' one;
        `nestedSum = (big +' one) +' one;
        `prod      = Float64.fromReal(2) ×' Float64.fromReal(3) ×' Float64.fromReal(4);
        `divInf    = one /' Float64.fromReal(0);
        `divNan    = Float64.fromReal(0) /' Float64.fromReal(0);
        `infNan    = Float64.posInf +' Float64.negInf;
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        # Shewchuk exact single-rounding sum gets 1e16 + 2.0 and is permutation-invariant!
        self.assertEqual(r.get("flatSum"), T.make_float64_singleton(10000000000000002.0))
        self.assertEqual(r.get("permSum"), T.make_float64_singleton(10000000000000002.0))
        # Explicitly nested `(big +' one) +' one` rounds at the inner parens -> 1e16!
        self.assertEqual(r.get("nestedSum"), T.make_float64_singleton(10000000000000000.0))
        self.assertEqual(r.get("prod"), T.make_float64_singleton(24.0))
        self.assertEqual(r.get("divInf"), T.SingletonType(T.FLOAT64, "posInf"))
        self.assertEqual(r.get("divNan"), T.SingletonType(T.FLOAT64, "nan"))
        self.assertEqual(r.get("infNan"), T.SingletonType(T.FLOAT64, "nan"))

    def test_outward_rounded_interval_enclosure_and_reject_exact_plus(self) -> None:
        code = """
        `third = Interval.of(1 / 3, 1 / 3);
        `threeThirds = third +' third +' third;
        `hasOne = Interval.contains(threeThirds, 1);
        `diff = third -' third;
        `hasZero = Interval.contains(diff, 0);
        `prod = Interval.of(2, 3) ×' Interval.of(4, 5);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("hasOne"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("hasZero"), T.SingletonType(T.BOOL, True))
        iv3 = r.get("threeThirds")
        self.assertIsInstance(iv3, T.IntervalValueType)
        assert isinstance(iv3, T.IntervalValueType)
        self.assertLessEqual(Fraction(iv3.lo), 1)
        self.assertGreaterEqual(Fraction(iv3.hi), 1)
        self.assertEqual(r.get("prod"), T.IntervalValueType(8.0, 15.0))

        # Exact `+` on Interval is rejected
        r_bad = O.compile_and_run_source("`a = Interval.of(1, 2); `b = a + a;")
        self.assertTrue(r_bad.failed)

        # Division by interval containing 0 fails cleanly
        r_div0 = O.compile_and_run_source("`a = Interval.of(1, 2); `z = Interval.of(0 - 1, 1); `q = a /' z;")
        self.assertTrue(r_div0.failed)

    def test_dist_rejects_naive_plus_and_rv_preserves_correlation(self) -> None:
        # Bare Dist rejects BOTH `+` and `+'`!
        r_bad1 = O.compile_and_run_source("`d = Dist.uniform([0, 1]); `bad = d + d;")
        self.assertTrue(r_bad1.failed)
        self.assertIn("correlation", r_bad1.scope.fail_reason)

        r_bad2 = O.compile_and_run_source("`d = Dist.uniform([0, 1]); `bad = d +' d;")
        self.assertTrue(r_bad2.failed)
        self.assertIn("correlation", r_bad2.scope.fail_reason)

        # Correlated RV vs independent convolution
        code = """
        `coin = Dist.uniform([0, 1]);
        `corrZero   = Dist.pushforward(coin, { Real`x =>> Real : x - x });
        `corrDouble = Dist.pushforward(coin, { Real`x =>> Real : x + x });
        `indepSum   = Dist.convolveAdd(coin, coin);
        `vZero      = Dist.variance(corrZero);
        `vDouble    = Dist.variance(corrDouble);
        `vIndep     = Dist.variance(indepSum);
        `biased     = Dist.categorical([(0, 1 / 4), (4, 3 / 4)]);
        `biasedMean = Dist.expectation(biased);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("corrZero"), T.DistValueType(T.REAL, ((0, Fraction(1)),)))
        self.assertEqual(r.get("vZero"), T.make_number_singleton(0))
        self.assertEqual(r.get("vDouble"), T.make_number_singleton(1))
        self.assertEqual(r.get("vIndep"), T.make_number_singleton(Fraction(1, 2)))
        self.assertEqual(r.get("biasedMean"), T.make_number_singleton(3))

        # Invalid categorical probabilities (don't sum to 1) fail!
        r_inv = O.compile_and_run_source("`bad = Dist.categorical([(0, 1 / 2), (1, 1 / 3)]);")
        self.assertTrue(r_inv.failed)

    def test_example_approx_numbers_parses_size_checks_lints_and_runs(self) -> None:
        path = os.path.join(ROOT, "examples", "approx_numbers.w")
        with open(path, "r", encoding="utf-8") as f:
            text = f.read()
        ast = compiler.parse_file(path)
        W.check_ast_universes(ast)
        self.assertEqual(LINT.lint_ast(ast, path, text), [])
        r = O.compile_and_run_ast(ast)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("flatSum"), T.make_float64_singleton(10000000000000002.0))
        self.assertEqual(r.get("nestedSum"), T.make_float64_singleton(10000000000000000.0))
        self.assertEqual(r.get("mixedAddSub"), T.make_float64_singleton(2.0))
        self.assertEqual(r.get("mixedMulDiv"), T.make_float64_singleton(10.0))
        self.assertEqual(r.get("halfExact"), T.make_number_singleton(Fraction(1, 2)))
        self.assertEqual(r.get("enclosesOne"), T.SingletonType(T.BOOL, True))
        self.assertEqual(r.get("corrZeroVar"), T.make_number_singleton(0))
        self.assertEqual(r.get("corrDoubleVar"), T.make_number_singleton(1))
        self.assertEqual(r.get("indepSumVar"), T.make_number_singleton(Fraction(1, 2)))

    def test_mixed_approx_addsub_and_muldiv_choice_chains(self) -> None:
        code = """
        `big : Float64 = 10000000000000000.0;
        `one : Float64 = 1.0;
        `flatCancel   = big +' one -' big +' one;
        `nestedCancel = (big +' one) -' big +' one;
        `mulDivExact  = (10.0 : Float64) /' (3.0 : Float64) ×' (3.0 : Float64);
        `ivA = Interval.of(1, 2);
        `ivB = Interval.of(3, 5);
        `ivChain = ivA +' ivB -' ivA;
        `ivMD = Interval.of(10, 10) /' Interval.of(3, 3) ×' Interval.of(3, 3);
        `ivMDHasTen = Interval.contains(ivMD, 10);
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("flatCancel"), T.make_float64_singleton(2.0))
        self.assertEqual(r.get("nestedCancel"), T.make_float64_singleton(1.0))
        self.assertEqual(r.get("mulDivExact"), T.make_float64_singleton(10.0))
        # [1,2] +' [3,5] -' [1,2] = [1+3-2, 2+5-1] = [2, 6]
        self.assertEqual(r.get("ivChain"), T.IntervalValueType(2.0, 6.0))
        self.assertEqual(r.get("ivMDHasTen"), T.SingletonType(T.BOOL, True))

    def test_empty_properties_and_structural_monoid_combine(self) -> None:
        code = """
        `comb = Nat.addMonoid + String.addMonoid;
        `combT = comb.T;
        `cNat = comb.op(2, 3);
        `cStr = comb.op("hi ", "wombat");

        `eT = Empty.addMonoid.T;
        `eNat = Empty.addMonoid.op(10, 32);
        `eInt = Empty.addMonoid.op(0 - 5, 12);
        `eStr = Empty.addMonoid.op("cat", "egory");
        `eUnitNat : Nat = Empty.addMonoid.unit;
        `eUnitStr : String = Empty.addMonoid.unit;

        `uM = (Nat ∪ String).addMonoid;
        `uNat = uM.op(7, 8);
        `uStr = uM.op("a", "b");
        """
        r = O.compile_and_run_source(code)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertEqual(r.get("combT"), T.TypeValueType(T.join(T.NAT, T.STRING)))
        self.assertEqual(r.get("cNat"), T.make_number_singleton(5))
        self.assertEqual(r.get("cStr"), T.SingletonType(T.STRING, "hi wombat"))
        self.assertEqual(r.get("eT"), T.TypeValueType(T.join(T.REAL, T.STRING)))
        self.assertEqual(r.get("eNat"), T.make_number_singleton(42))
        self.assertEqual(r.get("eInt"), T.make_number_singleton(7))
        self.assertEqual(r.get("eStr"), T.SingletonType(T.STRING, "category"))
        self.assertEqual(r.get("eUnitNat"), T.make_number_singleton(0))
        self.assertEqual(r.get("eUnitStr"), T.SingletonType(T.STRING, ""))
        self.assertEqual(r.get("uNat"), T.make_number_singleton(15))
        self.assertEqual(r.get("uStr"), T.SingletonType(T.STRING, "ab"))

        # Float64 has no .addMonoid; Union(Nat, Float64) therefore also has no .addMonoid!
        self.assertTrue(O.compile_and_run_source("`x = Float64.addMonoid;").failed)
        self.assertTrue(O.compile_and_run_source("`x = (Nat ∪ Float64).addMonoid;").failed)


if __name__ == "__main__":
    unittest.main()
