#!/usr/bin/env python3
# wombat.py -- CLI entry point for Wombat4 (parse, size-check, compile & run)
#
# Usage:
#   python3 src/wombat.py <file.w>
#   python3 src/wombat.py <file.w> --trace
#   python3 src/wombat.py <file.w> --check-sizes
#   python3 src/wombat.py <file.w> --call factorial 5
#   python3 src/wombat.py <file.w> --call factorial 120 --rev

from __future__ import annotations

import argparse
import os
import sys
from typing import List, Optional

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import compiler
import wuniverse as WUniv
import wproof as WProof
import wtla as WTla
import wlint as WLint
import wlit as WLit
import wcodegen as WCodegen
import wtype as T
import wops as O


def _parse_cli_arg(raw: str) -> T.WType:
    """Parse a simple CLI argument (`Nat`, `Real`, `5`, `"hi"`, etc.) into a WType."""
    named = {
        "Any": T.ANY,
        "Empty": T.EMPTY,
        "Nat": T.NAT,
        "Int": T.INT,
        "Rational": T.RATIONAL,
        "Real": T.REAL,
        "String": T.STRING,
        "Bool": T.BOOL,
        "Prop": T.PROP,
        "Unit": T.UNIT,
        "Bool.true": T.SingletonType(T.BOOL, True),
        "Bool.false": T.SingletonType(T.BOOL, False),
    }
    if raw in named:
        return named[raw]
    if raw.startswith("(") and raw.endswith(")"):
        inner = raw[1:-1].strip()
        if not inner:
            return T.UNIT
        parts = [p.strip() for p in inner.split(",")]
        return T.make_tuple_type(_parse_cli_arg(p) for p in parts)
    # Try numeric, then string, else raw constant
    num = T.parse_constant(T.REAL, raw)
    if num is not T.EMPTY:
        return num
    s = T.parse_constant(T.STRING, raw)
    if s is not T.EMPTY:
        return s
    return T.SingletonType(T.STRING, raw)


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="wombat",
        description="Wombat4 compiler, topos size checker, and actor-narrowing runner.",
    )
    parser.add_argument("file", help="Path to a .w or .wh Wombat4 file")
    parser.add_argument(
        "--check-sizes",
        action="store_true",
        help="Run the Topos/Class mugen size stratification checker before execution",
    )
    parser.add_argument(
        "--check-proofs",
        action="store_true",
        help="Run the Mitchell-Bénabou Prop proof checker (reports $TBS holes)",
    )
    parser.add_argument(
        "--strict-proofs",
        action="store_true",
        help="Like --check-proofs, but also fail if any $TBS proof holes remain",
    )
    parser.add_argument(
        "--check-tla",
        action="store_true",
        help="Run the Mini-TLC finite-state TLA+ model checker on Spec Implies%% properties",
    )
    parser.add_argument(
        "--lint",
        action="store_true",
        help="Run the precedence, bracketing, and layout linter (W001..W006)",
    )
    parser.add_argument(
        "--trace",
        action="store_true",
        help="Print actor/propagator cell-narrowing trace messages",
    )
    parser.add_argument(
        "--show-bindings",
        action="store_true",
        help="Display top-level user bindings after quiescence",
    )
    parser.add_argument(
        "--call",
        nargs=2,
        metavar=("PROC", "ARG"),
        help="Invoke a compiled procedure PROC with ARG (e.g. --call factorial 5)",
    )
    parser.add_argument(
        "--rev",
        action="store_true",
        help="With --call, run the procedure BACKWARDS (constrain output cell instead of input)",
    )
    parser.add_argument(
        "--literate",
        action="store_true",
        help="Run the file as Literate Wombat4 (`#%%` LaTeX comments + live `@eval`/`@table`) and render PDF/LaTeX",
    )
    parser.add_argument(
        "-o",
        "--out",
        metavar="PDF",
        help="Output PDF path for --literate (defaults to <file>.pdf)",
    )
    parser.add_argument(
        "--tex",
        metavar="TEX",
        help="Also emit standalone LaTeX (.tex) output for --literate",
    )
    parser.add_argument(
        "--emit-c",
        action="store_true",
        help="Emit standalone C99 source via Stage-0 codegen (use -o FILE.c, or stdout)",
    )
    parser.add_argument(
        "--build-c",
        action="store_true",
        help="Compile Wombat4 file via C99 backend into a native executable binary (use -o BIN)",
    )
    args = parser.parse_args(argv)

    if not os.path.isfile(args.file):
        print(f"wombat: file not found: {args.file}", file=sys.stderr)
        return 2

    if args.literate or args.tex:
        pdf_out = args.out
        if args.literate and not pdf_out and not args.tex:
            pdf_out = os.path.splitext(args.file)[0] + ".pdf"
        try:
            lres = WLit.render_literate(
                args.file,
                pdf_path=pdf_out,
                tex_path=args.tex,
                check_sizes=args.check_sizes,
                check_proofs=args.check_proofs or args.strict_proofs,
            )
        except WLit.LiterateError as exc:
            print(f"[literate] ERROR: {exc}", file=sys.stderr)
            return 1
        parts = [f"{lres.eval_count} @eval", f"{lres.table_count} @table"]
        if lres.tex_path:
            parts.append(f"tex={lres.tex_path}")
        if lres.pdf_path:
            parts.append(f"pdf={lres.pdf_path} ({lres.backend})")
        print(f"[literate] OK ({', '.join(parts)})")
        return 0

    ast = compiler.parse_file(args.file)

    if args.emit_c or args.build_c:
        c_src = WCodegen.CCodegen().emit_program(ast)
        if args.emit_c:
            if args.out:
                with open(args.out, "w", encoding="utf-8") as cf:
                    cf.write(c_src)
                print(f"[emit-c] OK -> {args.out} ({len(c_src.splitlines())} lines)")
            else:
                sys.stdout.write(c_src)
            if not args.build_c:
                return 0
        if args.build_c:
            out_bin = args.out or os.path.splitext(args.file)[0]
            rc, _out, err = WCodegen.build_c_binary(c_src, out_bin)
            if rc != 0:
                print(f"[build-c] ERROR (cc exit {rc}):\n{err}", file=sys.stderr)
                return 1
            print(f"[build-c] OK -> {out_bin}")
            return 0

    if args.lint:
        with open(args.file, "r", encoding="utf-8") as f:
            src_text = f.read()
        diags = WLint.lint_ast(ast, args.file, src_text)
        if not diags:
            print(f"[lint] OK (0 precedence/bracketing warnings)")
        else:
            for d in diags:
                print(f"[lint] {d.display()}")

    if args.check_sizes:
        try:
            res = WUniv.check_ast_universes(ast)
            print(f"[sizes] OK ({len(res.binding_levels)} bindings verified)")
        except WUniv.UniverseCycleError as exc:
            print(f"[sizes] ERROR: {exc}", file=sys.stderr)
            return 1

    if args.check_proofs or args.strict_proofs:
        prep = WProof.check_ast_proofs(ast)
        if not prep.ok:
            for err in prep.errors:
                print(f"[proofs] ERROR: {err}", file=sys.stderr)
            return 1
        complete_n = sum(1 for t in prep.theorems if t.complete)
        print(
            f"[proofs] OK ({complete_n}/{len(prep.theorems)} theorems complete, {len(prep.holes)} $TBS hole(s))"
        )
        if args.strict_proofs and prep.holes:
            for h in prep.holes:
                print(f"[proofs] HOLE in {h.theorem} ({h.location}): {h.expected}", file=sys.stderr)
            return 1

    if args.check_tla:
        trep = WTla.check_tla_ast(ast)
        for err in trep.errors:
            print(f"[tla] ERROR: {err}", file=sys.stderr)
        for res in trep.results:
            tag = "OK" if res.ok else "FAIL"
            print(f"[tla] {tag} {res.property_name} ({res.kind}): {res.message}")
            if not res.ok:
                for idx, st in enumerate(res.counterexample_stem):
                    print(f"        stem[{idx}]: {st.display()}", file=sys.stderr)
                for idx, st in enumerate(res.counterexample_cycle):
                    print(f"        cycle[{idx}]: {st.display()}", file=sys.stderr)
        if not trep.ok:
            return 1

    run = O.compile_and_run_ast(ast, trace=args.trace)
    if args.trace:
        for line in run.engine.trace:
            print(line)

    if run.failed:
        print(f"FAIL: {run.scope.fail_reason}", file=sys.stderr)
        return 1

    if args.show_bindings:
        for name, cell in run.env.items():
            if name.startswith("{") or name.startswith("$"):
                continue
            print(f"  {name} = {run.engine.read(cell, run.scope).display()}")

    if args.call:
        proc_name, arg_str = args.call
        arg_type = _parse_cli_arg(arg_str)
        if args.trace:
            run.engine.trace.clear()
        if args.rev:
            in_t, out_t, failed, sc = O.invoke_proc(run, proc_name, in_type=T.ANY, out_type=arg_type)
        else:
            in_t, out_t, failed, sc = O.invoke_proc(run, proc_name, in_type=arg_type, out_type=T.ANY)
        if args.trace:
            for line in run.engine.trace:
                print(line)
        if failed:
            print(f"CALL FAIL: {sc.fail_reason}", file=sys.stderr)
            return 1
        print(f"in  = {in_t.display()}")
        print(f"out = {out_t.display()}")
        return 0

    print(run.result_type.display())
    return 0


if __name__ == "__main__":
    sys.exit(main())
