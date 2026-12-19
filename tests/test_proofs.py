import contextlib
import io
import os
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src"))

import compiler
import wproof as P
import wombat as CLI


def _check_source(code: str) -> P.ProofReport:
    wombat_wh = os.path.abspath(os.path.join(ROOT, "wlib", "wombat.wh"))
    with tempfile.NamedTemporaryFile("w", suffix=".w", delete=False, encoding="utf-8") as tf:
        tf.write(f"%/include {wombat_wh}\n{code}")
        tmp = tf.name
    try:
        ast = compiler.parse_file(tmp)
        return P.check_ast_proofs(ast)
    finally:
        os.unlink(tmp)


class TestProofCheckerPositive(unittest.TestCase):
    def test_verify_rigidity_theorems_complete(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "wlib", "spec", "rigidity.wh"))
        rep = P.check_ast_proofs(ast)
        self.assertTrue(rep.ok, f"Unexpected errors: {rep.errors}")
        self.assertTrue(rep.complete, f"Unexpected holes: {rep.holes}")
        names = {t.name for t in rep.theorems}
        self.assertEqual(names, {"initialUniqueIso", "initialAlgebraUniqueIso", "fastConverterAgrees"})

    def test_verify_dedekind_nat_unique_iso_complete(self) -> None:
        """Full 246-line Dedekind / Emily Riehl uniqueness theorem for Nat verifies with 0 errors and 0 holes."""
        with open(os.path.join(ROOT, "tests", "big", "natUniqueIso.w"), "r", encoding="utf-8") as f:
            src = f.read()
        rep = _check_source(src)
        self.assertTrue(rep.ok, f"Unexpected errors: {rep.errors}")
        self.assertTrue(rep.complete, f"Unexpected holes: {rep.holes}")
        names = {t.name for t in rep.theorems}
        self.assertEqual(names, {"buildNatHom", "natHomUnique", "natSpecUniqueIso"})

    def test_verify_nat_monoid_clean_all_local_theorems_complete(self) -> None:
        ast = compiler.parse_file(os.path.join(ROOT, "examples", "nat_monoid_clean.w"))
        rep = P.check_ast_proofs(ast)
        self.assertTrue(rep.ok, f"Unexpected errors: {rep.errors}")
        by_name = {t.name: t for t in rep.theorems}
        for thm in ("addZeroLeft", "addSuccLeft", "addZeroRight", "addTwoSidedUnit", "addHasUnit%", "addAssoc", "NatAddMonoid"):
            self.assertIn(thm, by_name)
            self.assertTrue(by_name[thm].complete, f"{thm} should have 0 $TBS holes")
        # The single hole comes from imported `wlib/spec/nat.wh`'s `natSpecUniqueIso = $TBS`
        self.assertEqual(len(rep.holes), 1)
        self.assertEqual(rep.holes[0].theorem, "natSpecUniqueIso")

    def test_cli_check_proofs_and_strict_proofs(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = CLI.main([os.path.join(ROOT, "wlib", "spec", "rigidity.wh"), "--check-sizes", "--strict-proofs"])
        self.assertEqual(rc, 0)
        self.assertIn("[proofs] OK (3/3 theorems complete, 0 $TBS hole(s))", buf.getvalue())

        # On nat_monoid_clean.w: --check-proofs passes (1 imported $TBS hole), --strict-proofs fails
        buf2 = io.StringIO()
        with contextlib.redirect_stdout(buf2):
            rc2 = CLI.main([os.path.join(ROOT, "examples", "nat_monoid_clean.w"), "--check-proofs"])
        self.assertEqual(rc2, 0)
        self.assertIn("1 $TBS hole(s)", buf2.getvalue())

        buf3 = io.StringIO()
        err3 = io.StringIO()
        with contextlib.redirect_stdout(buf3), contextlib.redirect_stderr(err3):
            rc3 = CLI.main([os.path.join(ROOT, "examples", "nat_monoid_clean.w"), "--strict-proofs"])
        self.assertEqual(rc3, 1)
        self.assertIn("HOLE in natSpecUniqueIso", err3.getvalue())


class TestProofCheckerSoundnessNegative(unittest.TestCase):
    """Ensure the proof checker strictly rejects genuinely invalid proof steps."""

    def test_reject_bogus_reflexivity(self) -> None:
        rep = _check_source(
            '%^import wombat.spec.nat\n'
            '`bogus : ∀%{ Nat`n =>> Prop : Nat.addNat(n, Nat.zero) =% Nat.zero } =\n'
            '  toForAll% { Nat`n =>> (Nat.addNat(n, Nat.zero) =% Nat.zero) :\n'
            '    @(Nat.addNat(n, Nat.zero) =% Nat.zero)\n'
            '  };\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any("Reflexivity" in str(e) for e in rep.errors))

    def test_reject_mismatched_transitivity_chain(self) -> None:
        rep = _check_source(
            '`badTrans = { Nat`a * Nat`b * Nat`c * Nat`d =>>\n'
            '    (((a =% b) And% (c =% d)) Implies% (a =% d)) :\n'
            '  toImplies% { ((a =% b) And% (c =% d))`h =>> (a =% d) :\n'
            '    h.left.trans(h.right)\n'
            '  }\n'
            '};\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any(".trans middle terms do not match" in str(e) for e in rep.errors))

    def test_reject_flipped_equality_missing_sym(self) -> None:
        rep = _check_source(
            '`badFlip = { Nat`a * Nat`b =>> ((a =% b) Implies% (b =% a)) :\n'
            '  toImplies% { (a =% b)`h =>> (b =% a) : h }\n'
            '};\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any("Proof mismatch" in str(e) for e in rep.errors))

    def test_reject_wrong_premise_to_given(self) -> None:
        rep = _check_source(
            '`badGiven = { Nat`a * Nat`b =>>\n'
            '    ((((a =% b) Implies% (b =% a)) And% (a =% a)) Implies% (b =% a)) :\n'
            '  toImplies% { (((a =% b) Implies% (b =% a)) And% (a =% a))`h =>> (b =% a) :\n'
            '    h.left.given(h.right)\n'
            '  }\n'
            '};\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any("Proof mismatch" in str(e) for e in rep.errors))

    def test_reject_invalid_contradict(self) -> None:
        rep = _check_source(
            '`badContra = { Nat`a * Nat`b =>>\n'
            '    (((a =% b) And% Not%(a =% a)) Implies% ⊥) :\n'
            '  toImplies% { ((a =% b) And% Not%(a =% a))`h =>> ⊥ :\n'
            '    contradict(h.left, h.right)\n'
            '  }\n'
            '};\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any("contradict mismatch" in str(e) for e in rep.errors))

    def test_reject_invalid_toOr(self) -> None:
        rep = _check_source(
            '`badOr = { Nat`a * Nat`b =>> ((a =% a) Implies% ((a =% b) Or% (b =% a))) :\n'
            '  toImplies% { (a =% a)`h =>> ((a =% b) Or% (b =% a)) :\n'
            '    toOr(h)\n'
            '  }\n'
            '};\n'
        )
        self.assertFalse(rep.ok)
        self.assertTrue(any("toOr failed both disjuncts" in str(e) for e in rep.errors))

    def test_tbs_hole_is_tracked_not_silently_complete(self) -> None:
        rep = _check_source(
            '`todoThm : ∀%{ Nat`n =>> Prop : n =% n } = $TBS;\n'
        )
        self.assertTrue(rep.ok)
        self.assertFalse(rep.complete)
        self.assertEqual(len(rep.holes), 1)
        self.assertEqual(rep.holes[0].theorem, "todoThm")


if __name__ == "__main__":
    unittest.main()
