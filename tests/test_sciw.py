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
        `logE = log(e);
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
        self.assertAlmostEqual(r.get("logE").value, 1.0, places=15)  # type: ignore[union-attr]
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

    def test_ga_vga3_rotors_products_involutions_and_sta(self) -> None:
        code = """
        `u = 2.0 * e1 + 3.0 * e2;
        `v = 4.0 * e1 - e2 + 5.0 * e3;
        `gpDiff = norm((u * v) - ((u · v) + (u ∧ v)));
        `lc = e1 ⌋ (e1 ∧ e2);
        `rc = (e1 ∧ e2) ⌊ e2;

        # 90-degree rotation rotor in e1∧e2 plane via exp(B)
        `R : Rotor = exp(-0.5 * (pi / 2.0) * (e1 ∧ e2));
        `unitErr = norm(R * R† - 1.0);
        `rotE1Err = norm((R >>> e1) - e2);
        `rotE2Err = norm((R >>> e2) - (-e1));
        `invErr = norm(v * inv(v) - 1.0);
        `dualE1Err = norm(dual(e1) - (e2 ∧ e3));
        `undualErr = norm(undual(dual(u + (u ∧ v))) - (u + (u ∧ v)));
        `gr2 = grade(1.0 + e1 + 3.0 * (e1 ∧ e2), 2);

        # Spacetime Algebra STA = Cl(1, 3, 0): e1^2 = +1, e2^2 = -1, Lorentz boost
        `staE1Sq = scalar(STA.e1 * STA.e1);
        `staE2Sq = scalar(STA.e2 * STA.e2);
        `boost = exp(0.5 * 0.8 * (STA.e1 ∧ STA.e2));
        `boostUnit = scalar(boost * boost†);

        # Custom Clifford algebra Cl(2, 1, 0)
        `MyAlg = Cl(2, 1, 0);
        `c3Sq = scalar(MyAlg.e3 * MyAlg.e3);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertLess(r.get("gpDiff").value, 1e-12)  # type: ignore[union-attr]
        self.assertEqual(r.get("lc"), T.MultivectorValueType(r.get("lc").sig, ((2, 1.0),)))  # type: ignore[union-attr]
        self.assertEqual(r.get("rc"), T.MultivectorValueType(r.get("rc").sig, ((1, 1.0),)))  # type: ignore[union-attr]
        self.assertLess(r.get("unitErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("rotE1Err").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("rotE2Err").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("invErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("dualE1Err").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("undualErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertEqual(r.get("gr2").terms, ((3, 3.0),))  # type: ignore[union-attr]
        self.assertEqual(r.get("staE1Sq"), T.make_float64_singleton(1.0))
        self.assertEqual(r.get("staE2Sq"), T.make_float64_singleton(-1.0))
        self.assertAlmostEqual(r.get("boostUnit").value, 1.0, places=12)  # type: ignore[union-attr]
        self.assertEqual(r.get("c3Sq"), T.make_float64_singleton(-1.0))

        # Non-rotor fails Rotor subset check; cross-algebra ops fail cleanly
        self.assertTrue(run_sciw("`bad : Rotor = e1;").failed)
        self.assertTrue(run_sciw("`bad = e1 * PGA3.e1;").failed)

    def test_ga_pga3_points_planes_motors_and_degenerate_duality(self) -> None:
        code = """
        # Null generator e0^2 = 0 & degenerate-safe Poincaré duality
        `e0Sq = norm(PGA3.e0 * PGA3.e0);
        `dualE0Err = norm(dual(PGA3.e0) - PGA3.e123);
        `undualE0Err = norm(undual(dual(PGA3.e0)) - PGA3.e0);

        # Rigid-body Motor = translate(0, 0, 5) * rotate(pi/2 around z)
        `P = PGA3.point(1.0, 0.0, 0.0);
        `M : Rotor = PGA3.translator(0.0, 0.0, 5.0) * PGA3.rotor(pi / 2.0, PGA3.e12);
        `Pmoved = M >>> P;
        `Pexpected = PGA3.point(0.0, 1.0, 5.0);
        `moveErr = norm(Pmoved - Pexpected);

        # SE(3) 4x4 homogeneous matrix extraction matches PGA3 motor action!
        `H = toMatrix(M);
        `hPt = H * vec([1.0, 0.0, 0.0, 1.0]);
        `hErr = norm(hPt - vec([0.0, 1.0, 5.0, 1.0]));

        # Point join (`∨`) & plane meet (`∧`): join of two points lies on x=1 plane
        `Q = PGA3.point(1.0, 2.0, 0.0);
        `linePQ = P ∨ Q;
        `planeX1 = PGA3.plane(1.0, 0.0, 0.0, -1.0);
        `pOnPlane = norm(planeX1 ∧ P);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("e0Sq"), T.make_float64_singleton(0.0))
        self.assertLess(r.get("dualE0Err").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("undualE0Err").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("moveErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("hErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertGreater(len(r.get("linePQ").terms), 0)  # type: ignore[union-attr]
        # Note: in plane-based PGA, point P lies on plane p iff `p ∧ P == 0`!
        self.assertLess(r.get("pOnPlane").value, 1e-12)  # type: ignore[union-attr]

    def test_ga_matrix_and_tensor_bridge(self) -> None:
        code = """
        # 1. Matrix Outermorphism: A(I3) == det(A) * I3 and A(e1) == col 0 of A!
        `A = mat([[2.0, 1.0, 0.0], [0.0, 3.0, 1.0], [1.0, 0.0, 2.0]]);
        `vol = outermorphism(A, e1 ∧ e2 ∧ e3);
        `detErr = norm(vol - det(A) * I3);
        `vecErr = norm(toVec(outermorphism(A, e1)) - A * toVec(e1));

        # 2. Rotor <-> SO(3) Matrix round-trip (arbitrary 3D axis rotation!)
        `B = (e1 ∧ e2) + 2.0 * (e2 ∧ e3) - (e1 ∧ e3);
        `R = VGA3.rotor(1.1, B);
        `Q = toMatrix(R);
        `R2 = fromMatrix(Q);
        `roundTripErr = norm(toMatrix(R2) - Q);

        # 3. Left-multiplication 2^n x 2^n matrix representation is an algebra homomorphism!
        `M1 = 1.0 + 2.0 * e1 - (e2 ∧ e3);
        `M2 = 3.0 * e2 + 4.0 * (e1 ∧ e3);
        `homErr = norm(toLeftMatrix(M1 * M2) - toLeftMatrix(M1) * toLeftMatrix(M2));

        # 4. Tensor <-> Multivector round-trip (AltTensor <-> grade-k, general T -> Cl quotient!)
        `biv = 2.0 * (e1 ∧ e2) - 3.0 * (e2 ∧ e3) + 5.0 * (e1 ∧ e3);
        `bivT : AltTensor = multivectorToTensor(biv, 2);
        `bivRoundErr = norm(tensorToMultivector(bivT, VGA3) - biv);
        `quotientA = tensorToMultivector(A, VGA3);
        `trMatch = abs(scalar(quotientA) - trace(A));
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertLess(r.get("detErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("vecErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("roundTripErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("homErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("bivRoundErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertLess(r.get("trMatch").value, 1e-12)  # type: ignore[union-attr]

        # Non-SO(3) matrix must be rejected by fromMatrix!
        self.assertTrue(run_sciw("`bad = fromMatrix(mat([[2.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]));").failed)

    def test_torsor_affine_points_pga3_motors_and_scalar_torsors(self) -> None:
        code = """
        `P = Point([1.0, 0.0, 0.0]);
        `Q = Point([1.0, 2.0, 0.0]);
        `d = Q - P;
        `P2 = P + d;
        `mid = lerp(P, Q, 0.5);
        `bary = affineComb([(0.25, P), (0.75, Q)]);

        # PGA3 Motor acts directly on affine Point -> Point!
        `M = PGA3.translator(0.0, 0.0, 5.0) * PGA3.rotor(pi / 2.0, PGA3.e12);
        `Pmoved = M >>> P;
        `pgaBack = fromPGA(toPGA(Pmoved));
        `dirBack = fromPGA(toPGA(d));

        # Additive scalar torsors: TempC (Kelvin-torsor) & Epoch (Second-torsor)
        `t1 = TempC(20.0);
        `t2 = TempC(25.0);
        `dT = t2 - t1;
        `t3 = t1 + dT;
        `tK = toKelvin(t1);

        `ep1 = Epoch(100.0);
        `ep2 = Epoch(112.5);
        `dur = ep2 - ep1;
        `ep3 = ep1 + dur;
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("d"), T.TensorValueType((3,), ("up",), (0.0, 2.0, 0.0)))
        self.assertEqual(r.get("P2"), T.PointValueType((1.0, 2.0, 0.0)))
        self.assertEqual(r.get("mid"), T.PointValueType((1.0, 1.0, 0.0)))
        self.assertEqual(r.get("bary"), T.PointValueType((1.0, 1.5, 0.0)))

        pm = r.get("Pmoved")
        self.assertIsInstance(pm, T.PointValueType)
        assert isinstance(pm, T.PointValueType)
        self.assertAlmostEqual(pm.coords[0], 0.0, places=12)
        self.assertAlmostEqual(pm.coords[1], 1.0, places=12)
        self.assertAlmostEqual(pm.coords[2], 5.0, places=12)

        self.assertEqual(r.get("pgaBack"), pm)
        self.assertEqual(r.get("dirBack"), r.get("d"))

        self.assertEqual(r.get("dT"), T.QuantityValueType(T.DIM_TEMP, 5.0))
        self.assertEqual(r.get("t3"), T.AffineScalarValueType("TempC", 25.0, T.DIM_TEMP))
        self.assertEqual(r.get("tK"), T.QuantityValueType(T.DIM_TEMP, 293.15))
        self.assertEqual(r.get("dur"), T.QuantityValueType(T.DIM_TIME, 12.5))
        self.assertEqual(r.get("ep3"), T.AffineScalarValueType("Epoch", 112.5, T.DIM_TIME))

        # Torsor violations MUST fail cleanly!
        for bad_src in (
            "`bad = Point([1.0, 0.0, 0.0]) + Point([0.0, 1.0, 0.0]);",
            "`bad = -Point([1.0, 0.0, 0.0]);",
            "`bad = eye(3) * Point([1.0, 0.0, 0.0]);",
            "`bad = affineComb([(0.5, Point([0.0, 0.0])), (0.7, Point([1.0, 1.0]))]);",
            "`bad = TempC(20.0) + TempC(20.0);",
            "`bad = TempC(20.0) + 5.0 * m;",
            "`bad = Epoch(10.0) + Epoch(20.0);",
        ):
            with self.subTest(bad_src=bad_src):
                self.assertTrue(run_sciw(bad_src).failed)

    def test_dimensional_units_scalars_vectors_tensors_and_ga(self) -> None:
        code = """
        `d = 2.5 * km;
        `inM = valueIn(d, m);
        `ratio = (10.0 * m) / (2.0 * m);
        `sinRatio = sin(ratio);
        `area = 9.0 * (m ^ 2);
        `side = sqrt(area);
        `sideM = valueIn(side, m);

        # Dimensional Vec & norm
        `vel = vec([3.0, 4.0]) * (m / s);
        `spd = norm(vel);
        `spdVal = valueIn(spd, m / s);

        # Dimensional GA torque bivector + Rotor preserving units
        `tau = ((2.0 * e1) * m) ∧ ((3.0 * e2) * SI.N);
        `tauJ = valueIn(norm(tau), SI.J);
        `R = VGA3.rotor(pi / 2.0, e1 ∧ e2);
        `v3 = (e1) * (m / s);
        `v3Rot = R >>> v3;
        `v3RotNorm = valueIn(norm(v3Rot), m / s);
        """
        r = run_sciw(code)
        self.assertFalse(r.failed, r.scope.fail_reason)

        self.assertEqual(r.get("inM"), T.make_float64_singleton(2500.0))
        self.assertEqual(r.get("ratio"), T.make_float64_singleton(5.0))
        self.assertAlmostEqual(r.get("sinRatio").value, math.sin(5.0), places=15)  # type: ignore[union-attr]
        self.assertEqual(r.get("sideM"), T.make_float64_singleton(3.0))
        self.assertEqual(r.get("spdVal"), T.make_float64_singleton(5.0))
        self.assertEqual(r.get("tauJ"), T.make_float64_singleton(6.0))
        self.assertAlmostEqual(r.get("v3RotNorm").value, 1.0, places=12)  # type: ignore[union-attr]

        # Dimensional violations MUST fail cleanly!
        for bad_src in (
            "`bad = 10.0 * m + 5.0 * s;",
            "`bad = 10.0 * m + 5.0;",
            "`bad = sin(1.0 * m);",
            "`bad = exp(2.0 * s);",
            "`bad = sqrt(9.0 * m);",
            "`bad = valueIn(10.0 * m, s);",
        ):
            with self.subTest(bad_src=bad_src):
                self.assertTrue(run_sciw(bad_src).failed)

    def test_example_sciw_ga_tensor_units_parses_size_checks_lints_and_runs(self) -> None:
        path = os.path.join(ROOT, "examples", "sciw_ga_tensor_units.w")
        with open(path, "r", encoding="utf-8") as f:
            text = f.read()
        ast = compiler.parse_file(path)
        W.check_ast_universes(ast)
        self.assertEqual(LINT.lint_ast(ast, path, text), [])
        r = O.compile_and_run_ast(ast)
        self.assertFalse(r.failed, r.scope.fail_reason)
        self.assertLess(r.get("solveErr").value, 1e-12)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("speedVal").value, 100.0 / 9.58, places=10)  # type: ignore[union-attr]
        self.assertAlmostEqual(r.get("torqueNm").value, 6.0, places=12)  # type: ignore[union-attr]
        self.assertEqual(r.get("tBack"), T.AffineScalarValueType("TempC", 25.0, T.DIM_TEMP))
        self.assertEqual(r.get("tAbsK"), T.QuantityValueType(T.DIM_TEMP, 293.15))


if __name__ == "__main__":
    unittest.main()
