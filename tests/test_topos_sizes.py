import os
import sys
import tempfile
import unittest
from typing import List

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wast as A
import wuniverse as W


def _walk_ast(node: A.AstNode) -> List[A.AstNode]:
    out: List[A.AstNode] = [node]
    if isinstance(node, A.AstTuple):
        for m in node.members:
            out.extend(_walk_ast(m))
    elif isinstance(node, A.AstSemicolon):
        for s in node.stmts:
            out.extend(_walk_ast(s))
    elif isinstance(node, A.AstEqual):
        out.extend(_walk_ast(node.lhs))
        out.extend(_walk_ast(node.rhs))
    elif isinstance(node, A.AstSuccessTarget):
        out.extend(_walk_ast(node.expr))
    elif isinstance(node, A.AstClosure):
        for sub in (node.domain, node.arrow, node.codomain, node.expr):
            if sub is not None:
                out.extend(_walk_ast(sub))
    elif isinstance(node, A.AstStructureType):
        if node.parent_expr is not None:
            out.extend(_walk_ast(node.parent_expr))
        out.extend(_walk_ast(node.body))
    elif isinstance(node, A.AstForeach):
        for b in node.bindings:
            out.extend(_walk_ast(b))
        out.extend(_walk_ast(node.body))
    elif isinstance(node, A.AstIdListType):
        for i in node.ids:
            out.extend(_walk_ast(i))
        out.extend(_walk_ast(node.type_expr))
    elif isinstance(node, A.AstCall):
        out.extend(_walk_ast(node.procParam))
    return out


def _parse_snippet(code: str) -> A.AstClosure:
    wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tmp:
        tmp.write(f"%/include {wombat_wh}\n")
        tmp.write(code)
        tmp_path = tmp.name
    try:
        return compiler.parse_file(tmp_path)
    finally:
        os.unlink(tmp_path)


class TestLevelParsing(unittest.TestCase):
    def test_parse_all_syntax_forms(self) -> None:
        self.assertEqual(W.parse_level_annot("↑0"), W.LevelConst(0))
        self.assertEqual(W.parse_level_annot("^^1"), W.LevelConst(1))
        self.assertEqual(W.parse_level_annot("²"), W.LevelConst(2))
        self.assertEqual(W.parse_level_annot("↑+1"), W.LevelShift(None, 1))
        self.assertEqual(W.parse_level_annot("^^+2"), W.LevelShift(None, 2))
        self.assertEqual(W.parse_level_annot("↑+d"), W.LevelShift(None, "d"))
        self.assertEqual(W.parse_level_annot("↑u"), W.LevelVar("u", "ref"))
        self.assertEqual(W.parse_level_annot("↑`u"), W.LevelVar("u", "new"))
        self.assertEqual(W.parse_level_annot("↑``u"), W.LevelVar("u", "free"))
        self.assertEqual(W.parse_level_annot("↑(u+1)"), W.LevelShift(W.LevelVar("u", "ref"), 1))
        self.assertEqual(W.parse_level_annot("↑(u ⊔ v)"), W.LevelJoin((W.LevelVar("u", "ref"), W.LevelVar("v", "ref"))))
        self.assertEqual(W.parse_level_annot("↑(1, 0)"), W.LevelTuple((W.LevelConst(1), W.LevelConst(0))))

    def test_parse_invalid_level_annot(self) -> None:
        for bad in ("", "↑", "^^", "↑(u+1", "↑+", "x"):
            with self.assertRaises(W.LevelParseError):
                W.parse_level_annot(bad)


class TestToposAndClassStratification(unittest.TestCase):
    def test_small_topos_and_classes_example(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "examples", "topos_and_classes.w"))
        res = W.check_ast_universes(ast)

        # Small topos objects & small Structures live at size 0 (`Type`)
        self.assertEqual(res.binding_levels["Complex"], 0)
        self.assertEqual(res.binding_levels["i"], 0)
        self.assertEqual(res.binding_levels["alwaysTrue"], 0)
        self.assertEqual(res.binding_levels["alwaysFalse"], 0)
        self.assertEqual(res.binding_levels["n0"], 0)

        # `Type` lives in `Class` (size 1)
        self.assertEqual(res.binding_levels["smallTypes"], 1)
        self.assertEqual(res.binding_levels["ExplicitLargeStruct"], 1)

        # Locally small `Category` and `Class` live in `Class↑+1` (size 2)
        self.assertEqual(res.binding_levels["TypeCat"], 2)
        self.assertEqual(res.binding_levels["CAT_Ob"], 2)
        self.assertEqual(res.binding_levels["c1_unicode"], 2)
        self.assertEqual(res.binding_levels["c1_ascii"], 2)
        self.assertEqual(res.binding_levels["c1_super"], 2)
        self.assertEqual(res.binding_levels["ExplicitTypeCat"], 2)

    def test_emily_riehl_dedekind_nat_unique_iso_passes_in_topos(self) -> None:
        """Because Prop = Ω is small (size 0), Dedekind's full impredicative
        proof in tests/big/natUniqueIso.w passes size-checking directly!"""
        wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
        proof_path = os.path.join(ROOT, "tests", "big", "natUniqueIso.w")
        with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tmp:
            tmp.write(f"%/include {wombat_wh}\n")
            with open(proof_path, "r", encoding="utf-8") as src:
                tmp.write(src.read())
            tmp_path = tmp.name
        try:
            ast = compiler.parse_file(tmp_path)
            res = W.check_ast_universes(ast)
            self.assertEqual(res.binding_levels["NatSpec"], 1)  # large Structure in Class
        finally:
            os.unlink(tmp_path)

    def test_all_specs_and_examples_pass_size_check(self) -> None:
        for folder in (os.path.join("wlib", "spec"), "examples", os.path.join("tests", "a")):
            full_dir = os.path.join(ROOT, folder)
            for name in sorted(os.listdir(full_dir)):
                if name.endswith((".w", ".wh")):
                    ast = compiler.parse_file(os.path.join(full_dir, name))
                    res = W.check_ast_universes(ast)
                    self.assertIsNotNone(res.solution, f"Failed on {folder}/{name}")

    def test_reject_type_in_type(self) -> None:
        ast = _parse_snippet("`bad : Type = Type;\nbad\n")
        with self.assertRaises(W.UniverseCycleError):
            W.check_ast_universes(ast)

    def test_reject_class_in_class(self) -> None:
        ast = _parse_snippet("`bad : Class = Class;\nbad\n")
        with self.assertRaises(W.UniverseCycleError):
            W.check_ast_universes(ast)

    def test_reject_russells_paradox(self) -> None:
        ast = _parse_snippet("`Russell = Type // { Type`T =>> Prop : Not%(T :% T) };\nRussell\n")
        with self.assertRaises(W.UniverseCycleError) as ctx:
            W.check_ast_universes(ast)
        self.assertIn("self-membership", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
