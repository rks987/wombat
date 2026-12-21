"""tests/test_selfhost_typecheck.py -- Tests for Self-Hosted Static Checker (`compiler_w/typecheck.wh`).

Builds the native `wombat_c` compiler once and verifies both positive acceptance
and negative static rejection across all static passes:
  1. Mugen Universe / Size Consistency (accepts `Class : Class↑+1`, `Class² = Class¹`,
     `Category↑(1, 0)`; rejects Russell's paradox `Type : Type`, `Class : Class`, `T :% T`).
  2. Memory safety: statically rejects `Assignable(Assignable(X))`.
  3. Local effect encapsulation: promotes `~>>` with only `local`/`withRegion` state
     to pure `=>>`, and refuses to promote closures with `new`/`static`/`print`.
  4. Stream purity (`{'`) and non-failing totality (`{'` and `{~'}`).
  5. `DisjointUnion` variant tag checking.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import wcodegen  # noqa: E402


class TestSelfHostedTypechecker(unittest.TestCase):
    _tmpdir: tempfile.TemporaryDirectory[str]
    _wombat_bin: str
    _wlib_dir: str

    @classmethod
    def setUpClass(cls) -> None:
        cls._tmpdir = tempfile.TemporaryDirectory(prefix="wombat_tc_")
        cls._wlib_dir = os.path.join(ROOT, "wlib")
        cls._wombat_bin = os.path.join(cls._tmpdir.name, "wombat_c")
        wombat_c = os.path.join(ROOT, "compiler_w", "wombat_c.w")
        c_src = wcodegen.emit_c_from_file(wombat_c)
        rc, _, cc_err = wcodegen.build_c_binary(c_src, cls._wombat_bin, strict_warnings=True)
        if rc != 0 or cc_err.strip():
            raise RuntimeError(f"Failed to build wombat_c (rc={rc}):\n{cc_err}")

    @classmethod
    def tearDownClass(cls) -> None:
        cls._tmpdir.cleanup()

    def _run_check_source(self, body: str) -> subprocess.CompletedProcess[str]:
        wombat_wh = os.path.join(self._wlib_dir, "wombat.wh")
        path = os.path.join(self._tmpdir.name, "case.w")
        with open(path, "w", encoding="utf-8") as f:
            f.write(f"%/include {wombat_wh}\n{body}\n")
        return subprocess.run(
            [self._wombat_bin, "check", self._wlib_dir, path],
            capture_output=True,
            text=True,
            check=False,
        )

    def test_accepts_topos_and_classes_and_encapsulated_sum(self) -> None:
        r_topos = subprocess.run(
            [self._wombat_bin, "check", self._wlib_dir, os.path.join(ROOT, "examples", "topos_and_classes.w")],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(r_topos.returncode, 0, r_topos.stderr)
        self.assertIn("[wombat-c] check OK", r_topos.stdout)

        r_enc = self._run_check_source(
            "%^import wombat.std.io\n"
            "`sum = { List(Nat)`l ~>> Nat : `s = local Nat 0; for `i in l do s +:= i od; s };\n"
            "`noisy = { Nat`x ~>> Nat : print(toString(x)); x };\n"
            "`heapAlloc = { Nat`x ~>> Nat : `p = new Nat x; p.get };\n"
            "sum([1, 2, 3])\n"
        )
        self.assertEqual(r_enc.returncode, 0, r_enc.stderr)
        self.assertIn("promoted-pure: sum", r_enc.stdout)
        self.assertNotIn("noisy", r_enc.stdout)
        self.assertNotIn("heapAlloc", r_enc.stdout)

    def test_rejects_russell_paradox_universe_cycles(self) -> None:
        for snippet in (
            "`bad : Type = Type; unit",
            "`bad : Class = Class; unit",
            "`T = Nat; T :% T",
        ):
            r = self._run_check_source(snippet)
            self.assertNotEqual(r.returncode, 0, f"Expected universe error for: {snippet}")
            self.assertIn("universe/size inconsistency", r.stderr)

    def test_rejects_nested_assignable(self) -> None:
        r = self._run_check_source("`BadRef = Assignable(Assignable(Nat)); unit")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("Assignable(Assignable(X)) is forbidden", r.stderr)

    def test_stream_purity_and_totality(self) -> None:
        # Valid pure & action streams pass
        r_ok = self._run_check_source(
            "%^import wombat.std.list\n"
            "`s1 = {' Nat : for `k in listRange(5) do yield(k) od };\n"
            "`s2 = {~' Nat : `c = local Nat 0; for `k in listRange(3) do c +:= k; yield(c.get) od };\n"
            "unit\n"
        )
        self.assertEqual(r_ok.returncode, 0, r_ok.stderr)

        # Pure stream with IO action -> rejected
        r_impure_io = self._run_check_source(
            "%^import wombat.std.io\n"
            "`bad = {' Nat : print(\"hi\"); yield(1) }; unit\n"
        )
        self.assertNotEqual(r_impure_io.returncode, 0)
        self.assertIn("pure stream {' ... } cannot", r_impure_io.stderr)

        # Pure stream with `local` mutation -> rejected
        r_impure_loc = self._run_check_source(
            "`bad = {' Nat : `c = local Nat 0; yield(c.get) }; unit\n"
        )
        self.assertNotEqual(r_impure_loc.returncode, 0)
        self.assertIn("pure stream {' ... } cannot", r_impure_loc.stderr)

        # Stream body with `@⊥` -> rejected (non-total)
        r_bot = self._run_check_source("`bad = {' Nat : @⊥; yield(1) }; unit")
        self.assertNotEqual(r_bot.returncode, 0)
        self.assertIn("stream generator body must be total", r_bot.stderr)

        # Stream body with unguarded comparison `<` -> rejected (non-total)
        r_cmp = self._run_check_source("`bad = {' Nat : 1 < 2; yield(1) }; unit")
        self.assertNotEqual(r_cmp.returncode, 0)
        self.assertIn("stream generator body must be total", r_cmp.stderr)

        # Stream body with unguarded equality check `x = 2` -> rejected (non-total)
        r_eq = self._run_check_source("`bad = {' Nat : `x = 1; x = 2; yield(x) }; unit")
        self.assertNotEqual(r_eq.returncode, 0)
        self.assertIn("stream generator body must be total", r_eq.stderr)

    def test_rejects_unknown_disjoint_union_tag(self) -> None:
        r = self._run_check_source(
            "`Color = DisjointUnion(.red -> Unit, .blue -> Unit);\n"
            "`c = Color.purple(unit); unit\n"
        )
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("unknown DisjointUnion variant 'Color.purple'", r.stderr)


if __name__ == "__main__":
    unittest.main()
