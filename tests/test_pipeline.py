import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wast as A
import wbuiltin as B


class TestWombatParserAndBuiltins(unittest.TestCase):
    def test_parse_wombat_wh(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "wlib", "wombat.wh"))
        self.assertIsInstance(ast, A.AstClosure)
        self.assertIsInstance(ast.expr, A.AstSemicolon)
        self.assertGreater(len(ast.expr.stmts), 50)

    def test_parse_minimal_tests(self) -> None:
        for name in ("t1.w", "t2_closures.w", "t3_structures.w"):
            path = os.path.join(ROOT, "tests", "a", name)
            ast = compiler.parse_file(path)
            self.assertIsInstance(ast, A.AstClosure, f"Failed on {name}")

    def test_parse_nat_unique_iso_proof(self) -> None:
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        proof_path = os.path.join(ROOT, "tests", "big", "natUniqueIso.w")
        with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False) as tmp:
            tmp.write(f"%/include {wombat_wh}\n")
            with open(proof_path, "r", encoding="utf-8") as src:
                tmp.write(src.read())
            tmp_path = tmp.name
        try:
            ast = compiler.parse_file(tmp_path)
            self.assertIsInstance(ast, A.AstClosure)
        finally:
            os.unlink(tmp_path)

    def test_string_from_constant(self) -> None:
        string_type = B.BUILTIN(B.WAtom(wtype=B.BUILTIN_ATOM, name=".String"))
        self.assertIs(string_type, B.BUILTIN_STRING)

        from_const = string_type(B.WAtom(wtype=B.BUILTIN_ATOM, name=".fromConstant"))
        self.assertIsNot(from_const, B.FAIL)

        # Valid string constants
        res1 = from_const(B.WConstant('"hello"'))
        self.assertEqual(res1, B.WString(wtype=B.BUILTIN_STRING, value="hello"))

        res2 = from_const(B.WConstant(r'"line1\n\"quoted\"\\"'))
        self.assertEqual(res2, B.WString(wtype=B.BUILTIN_STRING, value='line1\n"quoted"\\'))

        # Non-string constants must fail String.fromConstant
        self.assertIs(from_const(B.WConstant("42")), B.FAIL)
        self.assertIs(from_const(B.WConstant("3.14")), B.FAIL)
        self.assertIs(from_const(B.WConstant(".fromConstant")), B.FAIL)

        # Lumped constant classification checks each type's .fromConstant
        str_matches = B.classify_constant(B.WConstant('"abc"'))
        self.assertEqual(str_matches, [B.WString(wtype=B.BUILTIN_STRING, value="abc")])

        num_matches = B.classify_constant(B.WConstant("7"))
        self.assertEqual(
            num_matches,
            [
                B.WNat(wtype=B.BUILTIN_NAT, value=7),
                B.WInt(wtype=B.BUILTIN_INT, value=7),
            ],
        )

    def test_eval_t1_string_pipeline(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "tests", "a", "t1.w"))
        result = B.eval_ast(ast)
        self.assertEqual(result, B.WString(wtype=B.BUILTIN_STRING, value="hello world"))

    def test_eval_t2_closures_and_combine(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "tests", "a", "t2_closures.w"))
        env = B.make_initial_env()
        result = B.eval_ast(ast, env)
        self.assertEqual(result, B.WString(wtype=B.BUILTIN_STRING, value="beta"))

        # Check fallback branch (~) too
        label_fn = env["label"]
        self.assertEqual(
            B.apply_proc(label_fn, B.WConstant('"a"')),
            B.WString(wtype=B.BUILTIN_STRING, value="alpha"),
        )
        self.assertEqual(
            B.apply_proc(label_fn, B.WConstant('"zzz"')),
            B.WString(wtype=B.BUILTIN_STRING, value="other"),
        )

    def test_string_type_rejects_number_constant(self) -> None:
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False) as tmp:
            tmp.write(f"%/include {wombat_wh}\n`bad : String = 42;\nbad\n")
            tmp_path = tmp.name
        try:
            ast = compiler.parse_file(tmp_path)
            self.assertIs(B.eval_ast(ast), B.FAIL)
        finally:
            os.unlink(tmp_path)

    def test_parse_wlib_specs_and_examples(self) -> None:
        spec_dir = os.path.join(ROOT, "wlib", "spec")
        for name in sorted(os.listdir(spec_dir)):
            if name.endswith(".wh"):
                ast = compiler.parse_file(os.path.join(spec_dir, name))
                self.assertIsInstance(ast, A.AstClosure, f"Failed on wlib/spec/{name}")

        examples_dir = os.path.join(ROOT, "examples")
        for name in sorted(os.listdir(examples_dir)):
            if name.endswith(".w"):
                ast = compiler.parse_file(os.path.join(examples_dir, name))
                self.assertIsInstance(ast, A.AstClosure, f"Failed on examples/{name}")

    def test_universe_suffix_lexer_annotations(self) -> None:
        import lexer as L

        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        sample = (
            f"%/include {wombat_wh}\n"
            "`a : Type↑1 = Type↑0;\n"
            "`b : Type^^1 = Type^^0;\n"
            "`c : Type¹ = Type⁰;\n"
            "`d = Category↑+1;\n"
            "`e = Category↑(1, 0);\n"
            "`f : (Type↑0 =>>↑1 Type↑0) = { Type↑0`T =>>↑1 Type↑0 : T };\n"
            "`S = <↑1 : `x : Type↑0; >;\n"
        )
        with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tmp:
            tmp.write(sample)
            tmp_path = tmp.name
        try:
            # First parse to register all operators, then inspect tokens of the sample lines
            ast = compiler.parse_file(tmp_path)
            self.assertIsInstance(ast, A.AstClosure)

            annots = [
                (tok.tT.text, tok.level_annot)
                for tok in L.lexer(tmp_path)
                if tok.level_annot is not None and tok.location[0] == tmp_path
            ]
            self.assertIn(("Type", "↑1"), annots)
            self.assertIn(("Type", "↑0"), annots)
            self.assertIn(("Type", "^^1"), annots)
            self.assertIn(("Type", "^^0"), annots)
            self.assertIn(("Type", "¹"), annots)
            self.assertIn(("Type", "⁰"), annots)
            self.assertIn(("Category", "↑+1"), annots)
            self.assertIn(("Category", "↑(1, 0)"), annots)
            self.assertIn(("=>>", "↑1"), annots)
            self.assertIn(("<", "↑1"), annots)
        finally:
            os.unlink(tmp_path)

    def test_unified_space_juxtaposition_and_custom_space_subop(self) -> None:
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        # 1. `2+3` and `2 + 3` produce identical ASTs (no space subop inserted around infix `+`)
        a1 = compiler.parse_text(f"%/include {wombat_wh}\n`x = 2+3;\n", "t_no_ws.w")
        a2 = compiler.parse_text(f"%/include {wombat_wh}\n`x = 2 + 3;\n", "t_ws.w")
        self.assertEqual(str(a1.expr.stmts[-2]), str(a2.expr.stmts[-2]))

        # 2. `f(x)` and `f x` use the single unified `[" "]` procedure call operator
        f1 = compiler.parse_text(f"%/include {wombat_wh}\n`y = f(x);\n", "f_tight.w")
        f2 = compiler.parse_text(f"%/include {wombat_wh}\n`y = f x;\n", "f_space.w")
        self.assertEqual(str(f1.expr.stmts[-2]), str(f2.expr.stmts[-2]))
        c1 = f1.expr.stmts[-2].rhs
        c2 = f2.expr.stmts[-2].rhs
        self.assertIsInstance(c1, A.AstCall)
        self.assertIsInstance(c2, A.AstCall)
        self.assertEqual(c1.call_kind, "call")
        self.assertEqual(c2.call_kind, "call")

        # 3. `[" "]` is usable as a suboperator in user-defined operators (parenthesizing calls inside)
        custom = compiler.parse_text(
            f'%/include {wombat_wh}\n'
            '`{["pair"] () [" "] () ["end"]} = $builtin.nTuple;\n'
            '`p1 = pair 1 2 end;\n'
            '`p2 = pair (f x) (g y) end;\n',
            "custom_space_subop.w",
        )
        self.assertIn('CALL({["pair"] () [" "] () ["end"]}, (1, 2))', str(custom.expr.stmts[-3]))
        self.assertIn('CALL({["pair"] () [" "] () ["end"]}, (CALL(f, x), CALL(g, y)))', str(custom.expr.stmts[-2]))


if __name__ == "__main__":
    unittest.main()
