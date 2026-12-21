"""Tests for Phase 2 Part 1: Self-Hosted Wombat4 Frontend (AST & Lexer).

Verifies that:
1. `compiler_w/ast.wh` compiles to native C99 with zero `-Wall -Wextra` warnings
   and accurately constructs and formats algebraic Wombat4 AST trees.
2. `compiler_w/lex_cli.w` (which imports `compiler_w/lexer.wh` and the Phase 0
   stdlib) compiles to a standalone native C99 executable via `--build-c` with
   zero compiler warnings.
3. The native self-hosted Wombat4 lexer achieves 100% token-for-token parity
   with Python's `src/lexer.py` across real Wombat4 programs, including
   self-lexing `compiler_w/lex_cli.w` itself.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, "src")
if SRC not in sys.path:
    sys.path.insert(0, SRC)

import compiler as C  # noqa: E402
import wcodegen  # noqa: E402


def _python_lex_tokens(path: str) -> list[tuple[str, str]]:
    """Return `(tType, text)` tokens from Python's lexer for `path`.

    Excludes `Comment` tokens and parser-synthesized `" "` / `"!!defaultOperand"`
    tokens that `src/parser.py` injects after lexing.
    """
    _, raw = C.parse_file_with_tokens(path)
    out: list[tuple[str, str]] = []
    for t in raw:
        tt = t.tT.tType
        txt = t.tT.text
        if tt == "Comment" or txt in (" ", "!!defaultOperand"):
            continue
        if tt == "MCTcmd":
            txt = txt.strip()
        out.append((tt, txt))
    return out


class TestSelfHostedFrontend(unittest.TestCase):
    def test_ast_wh_pretty_printing_in_native_c(self) -> None:
        ast_wh = os.path.join(ROOT, "compiler_w", "ast.wh")
        src = (
            f"%/include {ast_wh}\n"
            "%^import wombat.compiler.ast\n"
            "%^import wombat.std.io\n\n"
            "`n1 = AstNode.call(@<AstPair: left = AstNode.ident(\"add\"); right = AstNode.tuple([AstNode.ident(\"x\"), AstNode.literal(\"1\")])>);\n"
            "`n2 = AstNode.closure(@<AstClosureData: hasDomain = Bool.true; domain = AstNode.ident(\"Nat\"); hasArrow = Bool.true; arrow = \"=>>\"; hasCodomain = AstNode.ident(\"Nat\"); codomain = AstNode.ident(\"Nat\"); body = n1>);\n"
            "`n3 = AstNode.streamGen(@<AstStreamData: isAction = Bool.false; hasElem = Bool.true; elem = AstNode.ident(\"Nat\"); body = AstNode.ident(\"yield\")>);\n"
            "`n4 = AstNode.forLoop(@<AstForData: pattern = AstNode.newIdent(\"x\"); streamExpr = AstNode.ident(\"xs\"); body = AstNode.ident(\"x\")>);\n"
            "`n5 = AstNode.structType(@<AstStructData: hasParent = Bool.false; parent = unit; body = AstNode.equal(@<AstPair: left = AstNode.newIdent(\"a\"); right = AstNode.ident(\"Nat\")>)>);\n"
            "print(astToString(n1));\n"
            "print(astToString(n2));\n"
            "print(astToString(n3));\n"
            "print(astToString(n4));\n"
            "print(astToString(n5));\n"
            "unit\n"
        )
        with tempfile.TemporaryDirectory(prefix="wombat_selfhost_ast_") as tmp:
            bin_path = os.path.join(tmp, "ast_test")
            c_src = wcodegen.emit_c_from_source(src)
            rc, _, cc_err = wcodegen.build_c_binary(c_src, bin_path, strict_warnings=True)
            self.assertEqual(rc, 0, f"C compile failed:\n{cc_err}")
            self.assertEqual(cc_err.strip(), "", f"unexpected compiler warnings:\n{cc_err}")
            res = subprocess.run([bin_path], capture_output=True, text=True, check=True)
            lines = res.stdout.splitlines()
            self.assertEqual(
                lines,
                [
                    "CALL(add, (x, 1))",
                    "{Nat =>> Nat : CALL(add, (x, 1))}",
                    "{'Nat : yield}",
                    "for `x in xs do x od",
                    "<: (`a = Nat)>",
                ],
            )

    def test_native_selfhost_lexer_differential_against_python(self) -> None:
        lex_cli = os.path.join(ROOT, "compiler_w", "lex_cli.w")
        wlib_dir = os.path.join(ROOT, "wlib")
        targets = [
            os.path.join(ROOT, "examples", "nat_monoid_clean.w"),
            os.path.join(ROOT, "examples", "tla_counter_and_mutex.w"),
            os.path.join(ROOT, "examples", "complex_impls.w"),
            lex_cli,  # Self-lexing the self-hosted lexer itself!
        ]
        with tempfile.TemporaryDirectory(prefix="wombat_selfhost_lex_") as tmp:
            bin_path = os.path.join(tmp, "wombat_lex")
            c_src = wcodegen.emit_c_from_file(lex_cli)
            rc, _, cc_err = wcodegen.build_c_binary(c_src, bin_path, strict_warnings=True)
            self.assertEqual(rc, 0, f"C compile failed:\n{cc_err}")
            self.assertEqual(cc_err.strip(), "", f"unexpected compiler warnings:\n{cc_err}")

            total_tokens = 0
            for target in targets:
                t0 = time.perf_counter()
                res = subprocess.run(
                    [bin_path, wlib_dir, target],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                elapsed = time.perf_counter() - t0
                c_toks = [
                    tuple(line.split("\t", 1))
                    for line in res.stdout.splitlines()
                ]
                py_toks = _python_lex_tokens(target)
                self.assertEqual(
                    c_toks,
                    py_toks,
                    f"Token mismatch between native Wombat4 lexer and Python lexer on {target}",
                )
                self.assertLess(
                    elapsed,
                    3.0,
                    f"Native lexer unexpectedly slow on {target}: {elapsed:.2f}s",
                )
                total_tokens += len(c_toks)

            self.assertGreater(total_tokens, 15000)

    def test_native_selfhost_parser_differential_against_python(self) -> None:
        parse_cli = os.path.join(ROOT, "compiler_w", "parse_cli.w")
        wlib_dir = os.path.join(ROOT, "wlib")
        targets = [
            os.path.join(ROOT, "examples", "nat_monoid_clean.w"),
            os.path.join(ROOT, "examples", "tla_counter_and_mutex.w"),
            os.path.join(ROOT, "examples", "topos_and_classes.w"),
            os.path.join(ROOT, "examples", "sciw_ga_tensor_units.w"),
            os.path.join(ROOT, "compiler_w", "lex_cli.w"),
            parse_cli,  # Self-parsing the self-hosted dynamic mixfix parser itself!
        ]
        with tempfile.TemporaryDirectory(prefix="wombat_selfhost_parse_") as tmp:
            bin_path = os.path.join(tmp, "wombat_parse")
            c_src = wcodegen.emit_c_from_file(parse_cli)
            rc, _, cc_err = wcodegen.build_c_binary(c_src, bin_path, strict_warnings=True)
            self.assertEqual(rc, 0, f"C compile failed:\n{cc_err}")
            self.assertEqual(cc_err.strip(), "", f"unexpected compiler warnings:\n{cc_err}")

            total_chars = 0
            for target in targets:
                res = subprocess.run(
                    [bin_path, wlib_dir, target],
                    capture_output=True,
                    text=True,
                    check=True,
                )
                c_ast = res.stdout.strip()
                py_ast = str(C.parse_file(target)).strip()
                self.assertEqual(
                    c_ast,
                    py_ast,
                    f"AST mismatch between native Wombat4 parser and Python parser on {target}",
                )
                total_chars += len(c_ast)

            self.assertGreater(total_chars, 400000)


if __name__ == "__main__":
    unittest.main()
