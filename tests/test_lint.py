# test_lint.py -- LSP-1 & LSP-2 Tests: Span Fidelity, parse_text, WombatSyntaxError,
#                 and Precedence/Bracketing Linter (wlint.py: W001..W006 + QuickFixes)

import glob
import io
import os
import sys
import unittest
from contextlib import redirect_stdout

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import utility as U
import wast as A
import wlint as LINT
import wombat as CLI


def _parse_and_lint(body: str) -> tuple[A.AstClosure, list[LINT.LintDiagnostic], str]:
    wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    src = f"%/include {wombat_wh}\n{body}\n"
    fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
    ast = compiler.parse_text(src, fake_path)
    diags = LINT.lint_ast(ast, fake_path, src)
    return ast, diags, src


class TestLsp1SpanAndParseText(unittest.TestCase):
    def test_parse_text_in_memory_and_explicit_parens_tracking(self) -> None:
        ast, _, _ = _parse_and_lint("`a = 1 + 2 × 3;\n`b = (1 + 2) × 3;")
        stmts = [s for s in ast.expr.stmts if isinstance(s, A.AstEqual) and isinstance(s.lhs, A.AstNewIdentifier)]
        by_name = {s.lhs.identifier: s.rhs for s in stmts}
        self.assertIn("a", by_name)
        self.assertIn("b", by_name)

        # In `1 + 2 × 3`, the right child `2 × 3` is NOT explicitly parenthesized
        rhs_a = by_name["a"]
        self.assertIsInstance(rhs_a, A.AstCall)
        assert isinstance(rhs_a, A.AstCall) and isinstance(rhs_a.param(), A.AstTuple)
        self.assertFalse(rhs_a.param().members[1].explicit_parens)

        # In `(1 + 2) × 3`, the left child `(1 + 2)` IS explicitly parenthesized!
        rhs_b = by_name["b"]
        self.assertIsInstance(rhs_b, A.AstCall)
        assert isinstance(rhs_b, A.AstCall) and isinstance(rhs_b.param(), A.AstTuple)
        self.assertTrue(rhs_b.param().members[0].explicit_parens)

        # Fully-parenthesized hover preview reflects exact parse!
        self.assertEqual(LINT.format_parenthesized(rhs_a), "(1 + (2 × 3))")
        self.assertEqual(LINT.format_parenthesized(rhs_b), "((1 + 2) × 3)")

    def test_structured_syntax_error_reports_line_and_col(self) -> None:
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        src = f"%/include {wombat_wh}\n`x = 1;\n`y = §§§;\n"
        fake_path = os.path.join(ROOT, "tests", "_mem_err.w")
        with self.assertRaises(U.WombatSyntaxError) as ctx:
            compiler.parse_text(src, fake_path)
        self.assertEqual(ctx.exception.line, 3)
        self.assertGreaterEqual(ctx.exception.col, 5)
        self.assertEqual(ctx.exception.filename, fake_path)


class TestLsp2PrecedenceAndBracketingLinter(unittest.TestCase):
    def test_w001_missing_semicolon_newline_fusion_and_quickfix(self) -> None:
        _, diags, src = _parse_and_lint("`x = 1\n`y = 2;")
        codes = [d.code for d in diags]
        self.assertIn("W001", codes)
        w1 = [d for d in diags if d.code == "W001"][0]
        self.assertEqual(len(w1.fixes), 1)

        # Applying QuickFix inserts `;` and eliminates the warning cleanly!
        fixed_src = LINT.apply_quick_fix(src, w1.fixes[0])
        self.assertIn("`x = 1;\n`y = 2;", fixed_src)
        fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
        ast2 = compiler.parse_text(fixed_src, fake_path)
        diags2 = LINT.lint_ast(ast2, fake_path, fixed_src)
        self.assertEqual([d for d in diags2 if d.code == "W001"], [])

    def test_w002_whitespace_vs_precedence_contradiction_and_quickfixes(self) -> None:
        # `1+2 × 3` visually groups `1+2` tighter than `×`, contradicting `1 + (2 × 3)`!
        _, diags, src = _parse_and_lint("`x = 1+2 × 3;")
        w2s = [d for d in diags if d.code == "W002"]
        self.assertEqual(len(w2s), 1)
        self.assertEqual(w2s[0].parsed_as, "(1 + (2 × 3))")
        self.assertEqual(len(w2s[0].fixes), 2)

        # Fix 0: parenthesize as parsed -> `1+(2 × 3)`
        fixed_parsed = LINT.apply_quick_fix(src, w2s[0].fixes[0])
        self.assertIn("1+(2 × 3)", fixed_parsed)
        fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
        diags_p = LINT.lint_ast(compiler.parse_text(fixed_parsed, fake_path), fake_path, fixed_parsed)
        self.assertEqual([d for d in diags_p if d.code == "W002"], [])

        # Fix 1: parenthesize as visually spaced -> `(1+2) × 3`
        fixed_vis = LINT.apply_quick_fix(src, w2s[0].fixes[1])
        self.assertIn("(1+2) × 3", fixed_vis)
        diags_v = LINT.lint_ast(compiler.parse_text(fixed_vis, fake_path), fake_path, fixed_vis)
        self.assertEqual([d for d in diags_v if d.code == "W002"], [])

        # Consistent spacing (`1 + 2×3` and `1 + 2 × 3`) MUST NOT trigger W002!
        _, ok1, _ = _parse_and_lint("`x = 1 + 2×3;")
        _, ok2, _ = _parse_and_lint("`x = 1 + 2 × 3;")
        self.assertEqual([d for d in ok1 if d.code == "W002"], [])
        self.assertEqual([d for d in ok2 if d.code == "W002"], [])

    def test_w003_tight_call_on_tla_stutter_subscript_and_quickfix(self) -> None:
        _, diags, src = _parse_and_lint("`step = [Next]_vars(s, s');")
        w3s = [d for d in diags if d.code == "W003"]
        self.assertEqual(len(w3s), 1)
        self.assertEqual(w3s[0].parsed_as, "([Next]_vars(s, s'))")
        self.assertEqual(len(w3s[0].fixes), 1)

        fixed = LINT.apply_quick_fix(src, w3s[0].fixes[0])
        self.assertIn("([Next]_vars)(s, s')", fixed)
        fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
        diags2 = LINT.lint_ast(compiler.parse_text(fixed, fake_path), fake_path, fixed)
        self.assertEqual([d for d in diags2 if d.code == "W003"], [])

    def test_w004_mixed_logical_temporal_connectives_without_parens(self) -> None:
        _, diags, src = _parse_and_lint("`p = A And% B Or% C;")
        w4s = [d for d in diags if d.code == "W004"]
        self.assertEqual(len(w4s), 1)
        self.assertEqual(w4s[0].parsed_as, "((A And% B) Or% C)")
        fixed = LINT.apply_quick_fix(src, w4s[0].fixes[0])
        self.assertIn("(A And% B) Or% C", fixed)
        fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
        diags2 = LINT.lint_ast(compiler.parse_text(fixed, fake_path), fake_path, fixed)
        self.assertEqual([d for d in diags2 if d.code == "W004"], [])

        # Repeated identical connective (`A And% B And% C`) MUST NOT warn!
        _, ok_same, _ = _parse_and_lint("`p = A And% B And% C;")
        self.assertEqual([d for d in ok_same if d.code == "W004"], [])

    def test_w005_modal_and_not_prefix_before_connective(self) -> None:
        _, diags1, src1 = _parse_and_lint("`p = □% A Implies% B;")
        w5_1 = [d for d in diags1 if d.code == "W005"]
        self.assertEqual(len(w5_1), 1)
        self.assertEqual(w5_1[0].parsed_as, "((□%A) Implies% B)")
        self.assertEqual(len(w5_1[0].fixes), 2)
        # Wide-scope fix produces `□% (A Implies% B)`
        wide = LINT.apply_quick_fix(src1, w5_1[0].fixes[1])
        self.assertIn("□% (A Implies% B)", wide)

        _, diags2, _ = _parse_and_lint("`q = Not% A And% B;")
        w5_2 = [d for d in diags2 if d.code == "W005"]
        self.assertEqual(len(w5_2), 1)

        # Idiomatic `Init And% □%[Next]_vars And% WF%(vars, Next)` MUST NOT warn!
        _, ok_tla, _ = _parse_and_lint("`Spec = Init And% □%[Next]_vars And% WF%(vars, Next);")
        self.assertEqual([d for d in ok_tla if d.code == "W005"], [])

    def test_w006_infix_pipe_vs_arithmetic_trap(self) -> None:
        _, diags, src = _parse_and_lint("`y = x | f + 1;")
        w6s = [d for d in diags if d.code == "W006"]
        self.assertEqual(len(w6s), 1)
        self.assertEqual(w6s[0].parsed_as, "(x | (f + 1))")
        fixed = LINT.apply_quick_fix(src, w6s[0].fixes[0])
        self.assertIn("(x | f) + 1", fixed)
        fake_path = os.path.join(ROOT, "tests", "_mem_lint_test.w")
        diags2 = LINT.lint_ast(compiler.parse_text(fixed, fake_path), fake_path, fixed)
        self.assertEqual([d for d in diags2 if d.code == "W006"], [])

        # Idiomatic procedure combine `n | ({ Nat 0 : 1 } + { Nat 1 : 1 })` MUST NOT warn!
        _, ok_comb, _ = _parse_and_lint("`y = n | ({ Nat 0 : 1 } + { Nat 1 : 1 });")
        self.assertEqual([d for d in ok_comb if d.code == "W006"], [])

    def test_zero_false_positives_on_all_repo_examples(self) -> None:
        """All 8 clean examples in examples/*.w should have zero W001..W006 warnings."""
        example_files = sorted(glob.glob(os.path.join(ROOT, "examples", "*.w")))
        self.assertGreaterEqual(len(example_files), 8)
        for path in example_files:
            with self.subTest(example=os.path.basename(path)):
                with open(path, "r", encoding="utf-8") as f:
                    text = f.read()
                ast = compiler.parse_file(path)
                diags = LINT.lint_ast(ast, path, text)
                self.assertEqual(diags, [], [d.display() for d in diags])

    def test_cli_lint_flag(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = CLI.main(["--lint", os.path.join(ROOT, "examples", "tla_counter_and_mutex.w")])
        self.assertEqual(rc, 0)
        self.assertIn("[lint] OK (0 precedence/bracketing warnings)", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
