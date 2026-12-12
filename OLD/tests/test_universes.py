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
    """Collect every AstNode in preorder."""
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
        self.assertEqual(W.parse_level_annot("¹⁰"), W.LevelConst(10))

        self.assertEqual(W.parse_level_annot("↑+1"), W.LevelShift(None, 1))
        self.assertEqual(W.parse_level_annot("^^+2"), W.LevelShift(None, 2))
        self.assertEqual(W.parse_level_annot("↑+d"), W.LevelShift(None, "d"))

        self.assertEqual(W.parse_level_annot("↑u"), W.LevelVar("u", "ref"))
        self.assertEqual(W.parse_level_annot("↑`u"), W.LevelVar("u", "new"))
        self.assertEqual(W.parse_level_annot("↑``u"), W.LevelVar("u", "free"))

        self.assertEqual(
            W.parse_level_annot("↑(u+1)"),
            W.LevelShift(W.LevelVar("u", "ref"), 1),
        )
        self.assertEqual(
            W.parse_level_annot("↑(u ⊔ v)"),
            W.LevelJoin((W.LevelVar("u", "ref"), W.LevelVar("v", "ref"))),
        )
        self.assertEqual(
            W.parse_level_annot("↑(1, 0)"),
            W.LevelTuple((W.LevelConst(1), W.LevelConst(0))),
        )

    def test_parse_invalid_level_annot(self) -> None:
        for bad in ("", "↑", "^^", "↑(u+1", "↑+", "x"):
            with self.assertRaises(W.LevelParseError, msg=f"Should reject {bad!r}"):
                W.parse_level_annot(bad)


class TestAstLevelPropagation(unittest.TestCase):
    def test_ast_attaches_levels_on_identifiers_and_operators(self) -> None:
        ast = _parse_snippet(
            "`a : Type↑1 = Type↑0;\n"
            "`b : Type^^1 = Type^^0;\n"
            "`c : Type¹ = Type⁰;\n"
            "`d = Category↑+1;\n"
            "`e = Category↑(1, 0);\n"
            "`f : (Type↑0 =>>↑1 Type↑0) = { Type↑0`T =>>↑1 Type↑0 : T };\n"
            "`g = ∀%↑1 { Type↑0`T =>>↑1 Prop↑0 : T =% T };\n"
            "`S = <↑1 : `x : Type↑0; >;\n"
            "foreach↑0 x : Nat do x =% x od\n"
        )
        nodes = _walk_ast(ast)

        id_annots = {
            (n.identifier, n.level_annot)
            for n in nodes
            if isinstance(n, A.AstIdentifier) and n.level_annot is not None
        }
        self.assertIn(("Type", W.LevelConst(0)), id_annots)
        self.assertIn(("Type", W.LevelConst(1)), id_annots)
        self.assertIn(("Category", W.LevelShift(None, 1)), id_annots)
        self.assertIn(("Category", W.LevelTuple((W.LevelConst(1), W.LevelConst(0)))), id_annots)

        # Operator nodes: <↑1 : ... >, foreach↑0, closure arrow `=>>↑1`, operator calls `=>>↑1` and `∀%↑1`
        struct_annots = [n.level_annot for n in nodes if isinstance(n, A.AstStructureType) and n.level_annot]
        self.assertIn(W.LevelConst(1), struct_annots)

        foreach_annots = [n.level_annot for n in nodes if isinstance(n, A.AstForeach) and n.level_annot]
        self.assertIn(W.LevelConst(0), foreach_annots)

        arrow_annots = [
            n.arrow.level_annot
            for n in nodes
            if isinstance(n, A.AstClosure) and n.arrow is not None and n.arrow.level_annot is not None
        ]
        self.assertIn(W.LevelConst(1), arrow_annots)

        call_annots = [
            (n.funct().identifier, n.level_annot)
            for n in nodes
            if isinstance(n, A.AstCall)
            and isinstance(n.funct(), A.AstIdentifier)
            and n.level_annot is not None
        ]
        self.assertTrue(any('"=>>"' in op and lvl == W.LevelConst(1) for op, lvl in call_annots))
        self.assertTrue(any('"∀%"' in op and lvl == W.LevelConst(1) for op, lvl in call_annots))


class TestMugenSolver(unittest.TestCase):
    def test_minimal_ground_defaulting(self) -> None:
        s = W.MugenSolver()
        u0 = s.fresh("u0")
        u1 = s.fresh("u1")
        u2 = s.fresh("u2")
        s.add_lt(u0, u1, "Type↑u0 : Type↑u1")
        s.add_lt(u1, u2, "Type↑u1 : Type↑u2")
        sol = s.solve_minimal()
        self.assertEqual(sol[u0], 0)
        self.assertEqual(sol[u1], 1)
        self.assertEqual(sol[u2], 2)

    def test_generalize_and_instantiate_shift_and_tuple(self) -> None:
        s = W.MugenSolver()
        ob = s.fresh("ob")
        hom = s.fresh("hom")
        s.add_leq(hom, ob, 0, "hom <= ob")
        cat_sig = s.generalize([ob, hom])

        # Default instantiation -> minimal (0, 0)
        c_def = s.instantiate(cat_sig, label_prefix="def.")
        # Shifted instantiation Category↑+1 -> minimal (1, 1)
        c_shift = s.instantiate(cat_sig, annot=W.LevelShift(None, 1), label_prefix="shift.")
        # Locally small Category↑(1, 0) -> (1, 0)
        c_loc = s.instantiate(
            cat_sig,
            annot=W.LevelTuple((W.LevelConst(1), W.LevelConst(0))),
            label_prefix="loc.",
        )

        sol = s.solve_minimal()
        self.assertEqual((sol[c_def[0]], sol[c_def[1]]), (0, 0))
        self.assertEqual((sol[c_shift[0]], sol[c_shift[1]]), (1, 1))
        self.assertEqual((sol[c_loc[0]], sol[c_loc[1]]), (1, 0))

    def test_positive_cycle_paradox_detection(self) -> None:
        s = W.MugenSolver()
        a = s.fresh("A")
        b = s.fresh("B")
        c = s.fresh("C")
        s.add_lt(a, b, "A : B")
        s.add_lt(b, c, "B : C")
        s.add_leq(c, a, 0, "C isa A")
        with self.assertRaises(W.UniverseCycleError) as ctx:
            s.solve_minimal()
        self.assertIn("paradox", str(ctx.exception).lower())
        self.assertGreaterEqual(len(ctx.exception.cycle_edges), 2)

    def test_invalid_constant_bound_rejected(self) -> None:
        s = W.MugenSolver()
        t1 = s.make_const(1, "Type↑1")
        t0 = s.make_const(0, "Type↑0")
        s.add_lt(t1, t0, "Type↑1 : Type↑0")
        with self.assertRaises(W.UniverseCycleError):
            s.solve_minimal()


class TestAstUniverseChecker(unittest.TestCase):
    def test_check_examples_universes_solves_cleanly(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "examples", "universes.w"))
        res = W.check_ast_universes(ast)
        # Ground values default to 0, explicit Type↑0 : Type↑1 lifts to 1, BigProp : Type↑2 lifts to 2
        self.assertEqual(res.binding_levels["n0"], 0)
        self.assertEqual(res.binding_levels["u0_unicode"], 1)
        self.assertEqual(res.binding_levels["u0_ascii"], 1)
        self.assertEqual(res.binding_levels["u0_super"], 1)
        self.assertEqual(res.binding_levels["BigProp"], 2)
        self.assertEqual(res.binding_levels["LargeCategory"], 2)
        self.assertEqual(res.binding_levels["LocallySmallTypeCat"], 2)

    def test_check_standard_specs_and_minimal_tests(self) -> None:
        for rel in (
            os.path.join("tests", "a", "t1.w"),
            os.path.join("tests", "a", "t2_closures.w"),
            os.path.join("tests", "a", "t3_structures.w"),
            os.path.join("wlib", "spec", "rigidity.wh"),
            os.path.join("wlib", "spec", "nat.wh"),
            os.path.join("wlib", "spec", "list.wh"),
        ):
            ast = compiler.parse_file(os.path.join(ROOT, rel))
            res = W.check_ast_universes(ast)
            self.assertIsNotNone(res.solution, f"Failed universe check on {rel}")

    def test_reject_type_in_same_type(self) -> None:
        ast = _parse_snippet("`bad : Type↑0 = Type↑0;\nbad\n")
        with self.assertRaises(W.UniverseCycleError):
            W.check_ast_universes(ast)

    def test_reject_type1_in_type0(self) -> None:
        ast = _parse_snippet("`bad : Type↑0 = Type↑1;\nbad\n")
        with self.assertRaises(W.UniverseCycleError):
            W.check_ast_universes(ast)

    def test_reject_russells_paradox(self) -> None:
        ast = _parse_snippet("`Russell = Type // { Type`T =>> Prop : Not%(T :% T) };\nRussell\n")
        with self.assertRaises(W.UniverseCycleError) as ctx:
            W.check_ast_universes(ast)
        self.assertIn("self-membership", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
