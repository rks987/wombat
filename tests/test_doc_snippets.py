# test_doc_snippets.py -- Automated verification of Wombat4 snippets in docs/techSpec.typ
#
# Extracts every fenced Wombat code block from `docs/techSpec.typ` and verifies:
#   1. Parsing (compiler.parse_file)
#   2. Topos & Class size stratification (wuniverse.check_ast_universes)
#   3. Execution on the outer-inwards actor/propagator engine (wops.compile_and_run_ast),
#      plus behavioral assertions on runnable snippets (factorial, isZero, Complex).

import os
import sys
import tempfile
import unittest
from typing import List, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wuniverse as W
import wtype as T
import wops as O


def extract_techspec_blocks() -> List[Tuple[int, str]]:
    """Return `(start_line, dedented_code)` for every fenced code block in docs/techSpec.typ."""
    spec_path = os.path.join(ROOT, "docs", "techSpec.typ")
    with open(spec_path, "r", encoding="utf-8") as f:
        lines = f.readlines()

    blocks: List[Tuple[int, str]] = []
    in_block = False
    start_line = 0
    buf: List[str] = []
    for idx, line in enumerate(lines, 1):
        if line.strip().startswith("```"):
            if not in_block:
                in_block = True
                start_line = idx + 1
                buf = []
            else:
                min_ind = min((len(l) - len(l.lstrip()) for l in buf if l.strip()), default=0)
                code = "\n".join(l[min_ind:].rstrip("\n") for l in buf) + "\n"
                blocks.append((start_line, code))
                in_block = False
        elif in_block:
            buf.append(line)
    return blocks


def _run_snippet(code: str, preamble: str = "") -> O.RunResult:
    wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(f"%/include {wombat_wh}\n{preamble}{code}")
        tmp_path = tf.name
    try:
        ast = compiler.parse_file(tmp_path)
        W.check_ast_universes(ast)
        return O.compile_and_run_ast(ast)
    finally:
        os.unlink(tmp_path)


class TestTechSpecSnippets(unittest.TestCase):
    def test_all_non_schematic_blocks_parse_and_size_check(self) -> None:
        blocks = extract_techspec_blocks()
        self.assertGreaterEqual(len(blocks), 10)
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        for idx, (ln, code) in enumerate(blocks, 1):
            # Block #1 is the syntax schematic `{ InputType arrow OutputType : body }`.
            if "InputType arrow OutputType" in code:
                continue
            with self.subTest(block=idx, line=ln):
                with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
                    tf.write(f"%/include {wombat_wh}\n{code}")
                    tmp_path = tf.name
                try:
                    ast = compiler.parse_file(tmp_path)
                    W.check_ast_universes(ast)
                finally:
                    os.unlink(tmp_path)

    def test_run_factorial_snippet_verbatim(self) -> None:
        blocks = extract_techspec_blocks()
        fact_blocks = [code for _, code in blocks if "`factorial =" in code]
        self.assertEqual(len(fact_blocks), 1)
        r = _run_snippet(fact_blocks[0])
        self.assertFalse(r.failed, r.scope.fail_reason)

        # Forward and backward execution directly on the techSpec.typ snippet!
        _, out5, f5, _ = O.invoke_proc(r, "factorial", in_type=T.make_number_singleton(5))
        self.assertFalse(f5)
        self.assertEqual(out5, T.make_number_singleton(120))

        in120, _, f120, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.make_number_singleton(120))
        self.assertFalse(f120)
        self.assertEqual(in120, T.make_number_singleton(5))

        in1, _, f1, _ = O.invoke_proc(r, "factorial", in_type=T.NAT, out_type=T.make_number_singleton(1))
        self.assertFalse(f1)
        self.assertEqual(in1, T.make_finite_set(T.NAT, (0, 1)))

    def test_run_iszero_and_complex_snippets_verbatim(self) -> None:
        blocks = extract_techspec_blocks()

        iszero_blocks = [code for _, code in blocks if "`isZero =" in code]
        self.assertEqual(len(iszero_blocks), 1)
        rz = _run_snippet(iszero_blocks[0])
        self.assertFalse(rz.failed, rz.scope.fail_reason)
        _, b0, f0, _ = O.invoke_proc(rz, "isZero", in_type=T.make_number_singleton(0))
        _, b3, f3, _ = O.invoke_proc(rz, "isZero", in_type=T.make_number_singleton(3))
        self.assertFalse(f0)
        self.assertFalse(f3)
        self.assertEqual(b0, T.SingletonType(T.BOOL, True))
        self.assertEqual(b3, T.SingletonType(T.BOOL, False))

        complex_blocks = [code for _, code in blocks if "`Complex = < :" in code]
        self.assertEqual(len(complex_blocks), 1)
        rc = _run_snippet(complex_blocks[0])
        self.assertFalse(rc.failed, rc.scope.fail_reason)
        i_val = rc.get("i")
        self.assertIsInstance(i_val, T.StructureValueType)
        assert isinstance(i_val, T.StructureValueType)
        self.assertEqual(i_val.get_field("re"), T.make_number_singleton(0))
        self.assertEqual(i_val.get_field("im"), T.make_number_singleton(1))

    def test_run_tla_counter_snippet_verbatim(self) -> None:
        blocks = extract_techspec_blocks()
        tla_blocks = [code for _, code in blocks if "`CounterSpec :" in code]
        self.assertEqual(len(tla_blocks), 1)
        r = _run_snippet(tla_blocks[0])
        self.assertFalse(r.failed, r.scope.fail_reason)
        _, out, failed, _ = O.invoke_proc(r, "runCounter", in_type=T.UNIT)
        self.assertFalse(failed)
        self.assertEqual(out, T.make_number_singleton(1))

    def test_run_remaining_techspec_snippets(self) -> None:
        blocks = extract_techspec_blocks()
        for idx, (ln, code) in enumerate(blocks, 1):
            if "InputType arrow OutputType" in code:
                continue
            # Snippets illustrating builtin.wh's own Magma / NewTypeData re-declare
            # already-bound nominal StructureTypes; wrap in a fresh local closure scope.
            if "`Magma =" in code or "`NewTypeData =" in code:
                run_code = "{ :\n" + code + "\n}()\n"
                preamble = ""
            elif "`NatSpec =" in code:
                run_code = code
                preamble = "`natSpecUniqueIso = $TBS;\n"
            else:
                run_code = code
                preamble = ""
            with self.subTest(block=idx, line=ln):
                r = _run_snippet(run_code, preamble=preamble)
                self.assertFalse(r.failed, f"Block #{idx} (L{ln}) failed: {r.scope.fail_reason}")

    def test_run_approx_numbers_snippet_verbatim(self) -> None:
        """Section 9 verbatim snippet: repeating `+'` Shewchuk vs nested, correlated RV vs Dist.convolveAdd."""
        from fractions import Fraction
        blocks = extract_techspec_blocks()
        approx_block = next(c for _, c in blocks if "`flatSum" in c and "`corrZero" in c)
        r = _run_snippet(approx_block)
        self.assertFalse(r.failed, f"Section 9 snippet failed: {r.scope.fail_reason}")
        flat_s = r.get("flatSum")
        nest_s = r.get("nestedSum")
        self.assertIsInstance(flat_s, T.SingletonType)
        self.assertEqual(flat_s.value, 1e16 + 2.0)
        self.assertIsInstance(nest_s, T.SingletonType)
        self.assertEqual(nest_s.value, 1e16)
        self.assertEqual(r.get("cancelSum"), T.make_float64_singleton(2.0))
        self.assertEqual(r.get("cancelMul"), T.make_float64_singleton(10.0))
        corr_zero = r.get("corrZero")
        self.assertIsInstance(corr_zero, T.DistValueType)
        self.assertEqual(corr_zero.entries, ((0, Fraction(1)),))
        indep_sum = r.get("indepSum")
        self.assertIsInstance(indep_sum, T.DistValueType)
        self.assertEqual(
            indep_sum.entries,
            ((0, Fraction(1, 4)), (1, Fraction(1, 2)), (2, Fraction(1, 4))),
        )

    def test_run_appendix_d_custom_env_snippet_verbatim(self) -> None:
        """Appendix D verbatim snippet: custom operator + prefix helper in user environment."""
        blocks = extract_techspec_blocks()
        env_block = next(c for _, c in blocks if "`demoEnv" in c)
        r = _run_snippet(env_block)
        self.assertFalse(r.failed, f"Appendix D snippet failed: {r.scope.fail_reason}")
        self.assertEqual(r.get("demoEnv"), T.make_number_singleton(28))


if __name__ == "__main__":
    unittest.main()
