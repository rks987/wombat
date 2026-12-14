# wlit.py -- Literate Wombat4 engine (`#%` LaTeX comments + live-verified `@eval`/`@table` -> `.tex` & `.pdf`)
#
# Every literate `.w` file is 100% valid, executable Wombat4 source code:
#   - `#% <LaTeX>` lines provide sections, prose, and display equations.
#   - `#% @title <Title>`, `#% @author <Author>`, `#% @date <Date>` set metadata.
#   - `#% @hide` / `#% @show` suppress/resume rendering of subsequent Wombat code blocks
#     (while still executing every line!).
#   - `#% @eval <var>` or `#% @eval <LaTeX label> = <var>` inserts a live-computed equation
#     from the Wombat4 execution environment.
#   - `#% @table <var>` or `#% @table Col1 | Col2 | ... : <var>` renders a live-computed
#     Wombat List of Tuples/Lists/Structures as a LaTeX table.
#   - Inline `@{var}` inside `#%` prose interpolates the live LaTeX representation of `var`.
#
# Rendering:
#   - Always produces clean standalone `.tex` (`emit_latex`).
#   - Compiles `.pdf` via `pandoc -f latex -t typst` + `typst compile` (with `pdflatex`
#     fallback if `typst` is unavailable).

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
import os
import re
import shutil
import subprocess
import tempfile
from typing import Any, Dict, List, Optional, Tuple

import compiler
import wga as GA
import wops as O
import wproof as WProof
import wtype as T
import wuniverse as WUniv


class LiterateError(RuntimeError):
    """Raised when a literate Wombat4 file fails execution, lookup, or PDF rendering."""


# ---------------------------------------------------------------------------
# Live Wombat4 Value -> LaTeX Formatter
# ---------------------------------------------------------------------------

def _latex_escape_text(s: str) -> str:
    rep = {
        "\\": r"\textbackslash{}",
        "{": r"\{",
        "}": r"\}",
        "$": r"\$",
        "&": r"\&",
        "%": r"\%",
        "#": r"\#",
        "_": r"\_",
        "^": r"\^{}",
        "~": r"\~{}",
    }
    return "".join(rep.get(ch, ch) for ch in s)


def _format_float_latex(v: Any) -> str:
    if v == "nan" or (isinstance(v, float) and math.isnan(v)):
        return r"\mathrm{NaN}"
    if v == "posInf" or (isinstance(v, float) and math.isinf(v) and v > 0):
        return r"+\infty"
    if v == "negInf" or (isinstance(v, float) and math.isinf(v) and v < 0):
        return r"-\infty"
    fv = float(v)
    if abs(fv) < 1e-15:
        return "0"
    if abs(fv - round(fv)) < 1e-12 and abs(fv) < 1e12:
        return str(int(round(fv)))
    return f"{fv:.6g}"


def _format_fraction_latex(f: Fraction) -> str:
    if f.denominator == 1:
        return str(f.numerator)
    if f.numerator < 0:
        return rf"-\frac{{{-f.numerator}}}{{{f.denominator}}}"
    return rf"\frac{{{f.numerator}}}{{{f.denominator}}}"


def _mv_float_to_latex(sig: GA.CliffordSig, terms: Tuple[Tuple[int, float], ...]) -> str:
    if not terms:
        return "0"
    parts: List[str] = []
    for m, c in terms:
        b = sig.blade_latex(m)
        if m == 0:
            parts.append(_format_float_latex(c))
        elif abs(c - 1.0) <= 1e-12:
            parts.append(b)
        elif abs(c + 1.0) <= 1e-12:
            parts.append(f"-{b}")
        else:
            parts.append(f"{_format_float_latex(c)} {b}")
    return " + ".join(parts).replace("+ -", "- ")


def wtype_to_latex(w: T.WType, *, in_table: bool = False) -> str:
    """Convert any concrete Wombat4 runtime value (`WType`) into clean math-mode LaTeX."""
    if isinstance(w, T.ExactComplexValueType):
        return w.val.to_latex()
    if isinstance(w, T.ExactMultivectorValueType):
        return GA.ega_to_latex(w.sig, w.terms)
    if isinstance(w, T.OscValueType):
        import wsym as SYM
        return SYM.osc_to_latex(w.terms)
    if isinstance(w, T.VirValueType):
        import wsym as SYM
        return SYM.vir_to_latex(w.terms)
    if isinstance(w, T.MultivectorValueType):
        return _mv_float_to_latex(w.sig, w.terms)
    if isinstance(w, T.TensorValueType):
        if w.rank == 1:
            sep = " & " if w.variance == ("down",) else r" \\ "
            entries = sep.join(_format_float_latex(x) for x in w.data)
            return rf"\begin{{pmatrix}} {entries} \end{{pmatrix}}"
        if w.rank == 2:
            rows_n, cols_n = w.shape
            rows_s = [
                " & ".join(_format_float_latex(w.data[i * cols_n + j]) for j in range(cols_n))
                for i in range(rows_n)
            ]
            return r"\begin{pmatrix} " + r" \\ ".join(rows_s) + r" \end{pmatrix}"
        return rf"\mathrm{{Tensor}}_{{{w.shape}}}"
    if isinstance(w, T.QuantityValueType):
        unit_s = _latex_escape_text(T.format_si_dim(w.dim))
        if isinstance(w.val, float):
            val_s = _format_float_latex(w.val)
        else:
            val_s = wtype_to_latex(w.val)
        return rf"{val_s}\;\mathrm{{{unit_s}}}"
    if isinstance(w, T.IntervalValueType):
        return rf"[{_format_float_latex(w.lo)},\, {_format_float_latex(w.hi)}]"
    if isinstance(w, T.PointValueType):
        coords = ", ".join(_format_float_latex(c) for c in w.coords)
        return rf"\mathrm{{Point}}({coords})"
    if isinstance(w, T.AffineScalarValueType):
        return rf"\mathrm{{{_latex_escape_text(w.kind)}}}({_format_float_latex(w.val)})"
    if isinstance(w, T.SingletonType):
        if w.base is T.BOOL:
            return r"\mathrm{true}" if w.value else r"\mathrm{false}"
        if w.base in (T.NAT, T.INT):
            return str(w.value)
        if w.base is T.RATIONAL:
            return _format_fraction_latex(Fraction(w.value))
        if w.base in (T.FLOAT64, T.FINITE_FLOAT64):
            return _format_float_latex(w.value)
        if w.base is T.STRING:
            raw = str(w.value)
            if in_table:
                return _latex_escape_text(raw)
            return rf"\text{{{_latex_escape_text(raw)}}}"
        if isinstance(w.base, T.ListType):
            items = ", ".join(wtype_to_latex(el) if isinstance(el, T.WType) else _latex_escape_text(str(el)) for el in w.value)
            return rf"[{items}]"
        return rf"\text{{{_latex_escape_text(w.display())}}}"
    if isinstance(w, T.TupleType):
        items = ", ".join(wtype_to_latex(m) for m in w.members)
        return rf"({items})"
    if isinstance(w, T.StructureValueType):
        parts = [rf"\mathrm{{{_latex_escape_text(k)}}} = {wtype_to_latex(v)}" for k, v in w.values]
        return r"\{\," + r",\ ".join(parts) + r"\,\}"
    if isinstance(w, T.TypeValueType):
        return rf"\mathrm{{{_latex_escape_text(w.target.display())}}}"
    return rf"\text{{{_latex_escape_text(w.display())}}}"


def _cell_to_latex(w: T.WType) -> str:
    """Format a single value for a LaTeX table cell (text strings stay text; math wrapped in $...$)."""
    if isinstance(w, T.ConstantType):
        if len(w.raw) >= 2 and w.raw[0] == '"' and w.raw[-1] == '"':
            return _latex_escape_text(w.raw[1:-1])
        parsed = T.parse_constant(T.REAL, w.raw)
        if parsed is not T.EMPTY:
            return f"${wtype_to_latex(parsed, in_table=True)}$"
    if isinstance(w, T.SingletonType) and w.base is T.STRING:
        return _latex_escape_text(str(w.value))
    if isinstance(w, T.SingletonType) and w.base is T.BOOL:
        return r"$\mathrm{true}\;\checkmark$" if w.value else r"$\mathrm{false}$"
    return f"${wtype_to_latex(w, in_table=True)}$"


# ---------------------------------------------------------------------------
# Literate Parser
# ---------------------------------------------------------------------------

@dataclass
class LitBlock:
    kind: str  # "prose" | "code" | "eval" | "table"
    content: str = ""
    label: str = ""
    var_name: str = ""
    headers: List[str] = field(default_factory=list)
    line_no: int = 0


@dataclass
class LitDocument:
    title: str = ""
    author: str = ""
    date: str = ""
    blocks: List[LitBlock] = field(default_factory=list)


_INLINE_VAR_RE = re.compile(r"@\{([A-Za-z_][A-Za-z0-9_]*)\}")


def parse_literate_source(src: str, default_title: str = "Literate Wombat4 Document") -> LitDocument:
    """Split a Wombat4 source file into interleaved `#%` LaTeX prose/directives and Wombat code blocks."""
    doc = LitDocument(title=default_title)
    hidden = False
    code_buf: List[str] = []
    prose_buf: List[str] = []

    def flush_code() -> None:
        nonlocal code_buf
        # Strip leading/trailing blank lines
        while code_buf and not code_buf[0].strip():
            code_buf.pop(0)
        while code_buf and not code_buf[-1].strip():
            code_buf.pop()
        if code_buf:
            doc.blocks.append(LitBlock(kind="code", content="\n".join(code_buf)))
        code_buf = []

    def flush_prose() -> None:
        nonlocal prose_buf
        if prose_buf:
            doc.blocks.append(LitBlock(kind="prose", content="\n".join(prose_buf)))
        prose_buf = []

    for lineno, raw_line in enumerate(src.splitlines(), start=1):
        stripped = raw_line.lstrip()
        if stripped.startswith("#%"):
            flush_code()
            body = stripped[2:]
            if body.startswith(" "):
                body = body[1:]
            cmd = body.strip()
            if cmd.startswith("@title "):
                flush_prose()
                doc.title = cmd[len("@title "):].strip()
                continue
            if cmd.startswith("@author "):
                flush_prose()
                doc.author = cmd[len("@author "):].strip()
                continue
            if cmd.startswith("@date "):
                flush_prose()
                doc.date = cmd[len("@date "):].strip()
                continue
            if cmd == "@hide":
                flush_prose()
                hidden = True
                continue
            if cmd == "@show":
                flush_prose()
                hidden = False
                continue
            if cmd.startswith("@eval "):
                flush_prose()
                spec = cmd[len("@eval "):].strip()
                if "=" in spec:
                    lhs, rhs = spec.rsplit("=", 1)
                    label = lhs.strip()
                    var_name = rhs.strip()
                else:
                    var_name = spec
                    label = rf"\mathrm{{{_latex_escape_text(var_name)}}}"
                doc.blocks.append(LitBlock(kind="eval", label=label, var_name=var_name, line_no=lineno))
                continue
            if cmd.startswith("@verify "):
                flush_prose()
                spec = cmd[len("@verify "):].strip()
                if ":" in spec:
                    lhs, rhs = spec.rsplit(":", 1)
                    label = lhs.strip()
                    var_name = rhs.strip()
                else:
                    var_name = spec
                    label = rf"\mathrm{{{_latex_escape_text(var_name)}}}"
                doc.blocks.append(LitBlock(kind="verify", label=label, var_name=var_name, line_no=lineno))
                continue
            if cmd.startswith("@table "):
                flush_prose()
                spec = cmd[len("@table "):].strip()
                headers: List[str] = []
                if ":" in spec:
                    hdr_part, var_part = spec.rsplit(":", 1)
                    headers = [h.strip() for h in hdr_part.split("|") if h.strip()]
                    var_name = var_part.strip()
                else:
                    var_name = spec
                doc.blocks.append(LitBlock(kind="table", var_name=var_name, headers=headers, line_no=lineno))
                continue
            prose_buf.append(body)
        else:
            flush_prose()
            if not hidden:
                code_buf.append(raw_line)

    flush_prose()
    flush_code()
    return doc


# ---------------------------------------------------------------------------
# LaTeX Emission & PDF Rendering
# ---------------------------------------------------------------------------

def _lookup_live(run: O.RunResult, var_name: str, line_no: int = 0) -> T.WType:
    try:
        val = run.get(var_name)
    except KeyError as exc:
        loc = f" (line {line_no})" if line_no else ""
        raise LiterateError(f"Literate directive references unknown Wombat4 binding '{var_name}'{loc}") from exc
    if isinstance(val, T.AssignableRefType):
        stored = run.engine.read_store(val.ref_id, run.scope)
        if isinstance(stored, T.WType):
            return stored
    return val


def _interpolate_prose(text: str, run: O.RunResult) -> str:
    def _repl(m: re.Match[str]) -> str:
        name = m.group(1)
        val = _lookup_live(run, name)
        return wtype_to_latex(val)
    return _INLINE_VAR_RE.sub(_repl, text)


def _render_table_latex(val: T.WType, headers: List[str], var_name: str, line_no: int) -> str:
    if not (isinstance(val, T.SingletonType) and isinstance(val.base, T.ListType)):
        raise LiterateError(f"@table '{var_name}' (line {line_no}) must evaluate to a List, got {val.display()}")
    rows_raw = val.value
    if not rows_raw:
        raise LiterateError(f"@table '{var_name}' (line {line_no}) evaluated to an empty List")

    parsed_rows: List[List[str]] = []
    inferred_headers: List[str] = list(headers)
    for row in rows_raw:
        if isinstance(row, T.TupleType):
            parsed_rows.append([_cell_to_latex(m) for m in row.members])
        elif isinstance(row, T.SingletonType) and isinstance(row.base, T.ListType):
            parsed_rows.append([_cell_to_latex(m) if isinstance(m, T.WType) else _latex_escape_text(str(m)) for m in row.value])
        elif isinstance(row, T.StructureValueType):
            if not inferred_headers:
                inferred_headers = [k for k, _ in row.values]
            parsed_rows.append([_cell_to_latex(v) for _, v in row.values])
        elif isinstance(row, T.WType):
            parsed_rows.append([_cell_to_latex(row)])
        else:
            parsed_rows.append([_latex_escape_text(str(row))])

    ncols = max(len(r) for r in parsed_rows)
    if inferred_headers:
        ncols = max(ncols, len(inferred_headers))
    col_spec = "l" * ncols
    lines: List[str] = [rf"\begin{{tabular}}{{{col_spec}}}", r"\hline"]
    if inferred_headers:
        hdr_cells = inferred_headers + [""] * (ncols - len(inferred_headers))
        lines.append(" & ".join(hdr_cells) + r" \\")
        lines.append(r"\hline")
    for r in parsed_rows:
        padded = r + [""] * (ncols - len(r))
        lines.append(" & ".join(padded) + r" \\")
    lines.append(r"\hline")
    lines.append(r"\end{tabular}")
    return "\n".join(lines)


def build_latex_body_and_standalone(doc: LitDocument, run: O.RunResult) -> Tuple[str, str]:
    """Return `(body_latex, standalone_latex)` from a parsed `LitDocument` and live `RunResult`."""
    body_parts: List[str] = []
    for blk in doc.blocks:
        if blk.kind == "prose":
            body_parts.append(_interpolate_prose(blk.content, run))
        elif blk.kind == "code":
            body_parts.append("\\begin{verbatim}\n" + blk.content + "\n\\end{verbatim}")
        elif blk.kind == "eval":
            val = _lookup_live(run, blk.var_name, blk.line_no)
            rhs_tex = wtype_to_latex(val)
            if isinstance(val, T.SingletonType) and val.base is T.BOOL and val.value is True:
                rhs_tex = r"\mathrm{true}\;\checkmark"
            body_parts.append(f"\\[\n{blk.label} = {rhs_tex}\n\\]")
        elif blk.kind == "verify":
            val = _lookup_live(run, blk.var_name, blk.line_no)
            if not (isinstance(val, T.SingletonType) and val.base is T.BOOL and val.value is True):
                raise LiterateError(
                    f"@verify '{blk.var_name}' (line {blk.line_no}) failed: expected true, got {val.display()}"
                )
            body_parts.append(f"\\[\n{blk.label} \\qquad (\\mathrm{{verified}}\\;\\checkmark)\n\\]")
        elif blk.kind == "table":
            val = _lookup_live(run, blk.var_name, blk.line_no)
            body_parts.append(_render_table_latex(val, blk.headers, blk.var_name, blk.line_no))

    body_latex = "\n\n".join(part for part in body_parts if part.strip()) + "\n"

    preamble = [
        r"\documentclass[11pt]{article}",
        r"\usepackage{amsmath,amssymb,booktabs}",
        r"\usepackage[margin=2.2cm]{geometry}",
        rf"\title{{{doc.title}}}",
    ]
    if doc.author:
        preamble.append(rf"\author{{{doc.author}}}")
    if doc.date:
        preamble.append(rf"\date{{{doc.date}}}")
    else:
        preamble.append(r"\date{}")
    preamble.extend([
        r"\begin{document}",
        r"\maketitle",
        "",
        body_latex,
        r"\end{document}",
        "",
    ])
    standalone_latex = "\n".join(preamble)
    return body_latex, standalone_latex


def _typst_escape_str(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def _fix_pandoc_typst_math(typ: str) -> str:
    """Normalize older pandoc Typst-writer math escapes (`\\(`, `\\)`, `\\[`, `\\]`, `\\,`) for Typst >= 0.12."""
    out: List[str] = []
    i = 0
    n = len(typ)
    in_code_block = False
    in_math = False
    while i < n:
        if not in_math and typ.startswith("```", i):
            in_code_block = not in_code_block
            out.append("```")
            i += 3
            continue
        if in_code_block:
            out.append(typ[i])
            i += 1
            continue
        if typ[i] == "\\" and i + 1 < n and typ[i + 1] == "$":
            out.append("\\$")
            i += 2
            continue
        if typ[i] == "$":
            in_math = not in_math
            out.append("$")
            i += 1
            continue
        if in_math and typ[i] == "\\" and i + 1 < n and typ[i + 1] in ("(", ")", "[", "]", ",", "|"):
            out.append(typ[i + 1])
            i += 2
            continue
        if in_math and typ.startswith("times.circle", i):
            out.append("times.o")
            i += len("times.circle")
            continue
        if in_math and typ.startswith("plus.circle", i):
            out.append("plus.o")
            i += len("plus.circle")
            continue
        if in_math and typ.startswith("angle.l", i):
            out.append("chevron.l")
            i += len("angle.l")
            continue
        if in_math and typ.startswith("angle.r", i):
            out.append("chevron.r")
            i += len("angle.r")
            continue
        out.append(typ[i])
        i += 1
    return "".join(out)


def _latex_fragment_to_typst(latex_str: str) -> str:
    proc = subprocess.run(
        ["pandoc", "-f", "latex", "-t", "typst"],
        input=latex_str,
        text=True,
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise LiterateError(f"pandoc failed ({proc.returncode}): {proc.stderr.strip()}")
    return _fix_pandoc_typst_math(proc.stdout)


def compile_latex_to_pdf(doc: LitDocument, body_latex: str, standalone_latex: str, pdf_path: str) -> str:
    """Compile the generated LaTeX to `pdf_path` via `pandoc` + `typst` (or `pdflatex` fallback).
    Returns the backend used (`"pandoc+typst"` or `"pdflatex"`).
    """
    pandoc_bin = shutil.which("pandoc")
    typst_bin = shutil.which("typst")
    out_abs = os.path.abspath(pdf_path)
    out_dir = os.path.dirname(out_abs)
    if out_dir:
        os.makedirs(out_dir, exist_ok=True)

    if pandoc_bin and typst_bin:
        typst_body = _latex_fragment_to_typst(body_latex)
        typst_title = _latex_fragment_to_typst(doc.title).strip() if doc.title else ""
        typst_author = _latex_fragment_to_typst(doc.author).strip() if doc.author else ""
        typst_date = _latex_fragment_to_typst(doc.date).strip() if doc.date else ""

        header_lines = [
            '#set page(paper: "a4", margin: 2.1cm, numbering: "1")',
            '#set text(font: ("New Computer Modern", "Symbola"), size: 10.5pt)',
            '#set par(justify: true, leading: 0.65em)',
            '#set heading(numbering: "1.1")',
            '#show raw.where(block: true): it => block(fill: luma(246), stroke: 0.5pt + luma(210), inset: 8pt, radius: 4pt, width: 100%, text(font: ("DejaVu Sans Mono", "Symbola"), size: 8.5pt, it))',
            '#show table: set text(size: 9pt)',
            '#set table(stroke: (x, y) => (bottom: 0.5pt + luma(180), top: if y == 0 { 1pt + black } else { none }))',
            "",
        ]
        if typst_title:
            header_lines.append("#align(center)[")
            header_lines.append(f"  #text(size: 16pt, weight: \"bold\")[{typst_title}]")
            if typst_author:
                header_lines.append(f"  #v(0.35em)\n  #text(size: 11pt)[{typst_author}]")
            if typst_date:
                header_lines.append(f"  #v(0.2em)\n  #text(size: 9.5pt, fill: luma(90))[{typst_date}]")
            header_lines.append('  #v(0.4em)\n  #text(size: 8.5pt, style: "italic", fill: luma(100))[Live-verified by Wombat4]')
            header_lines.append("]\n#v(0.8em)\n")

        full_typst = "\n".join(header_lines) + "\n" + typst_body
        with tempfile.TemporaryDirectory(prefix="wlit_") as tmpd:
            typ_path = os.path.join(tmpd, "document.typ")
            with open(typ_path, "w", encoding="utf-8") as f:
                f.write(full_typst)
            res = subprocess.run(
                [typst_bin, "compile", typ_path, out_abs],
                text=True,
                capture_output=True,
                check=False,
            )
            if res.returncode != 0:
                raise LiterateError(f"typst compile failed ({res.returncode}): {res.stderr.strip()}")
        return "pandoc+typst"

    pdflatex_bin = shutil.which("pdflatex")
    if pdflatex_bin:
        with tempfile.TemporaryDirectory(prefix="wlit_tex_") as tmpd:
            tex_p = os.path.join(tmpd, "document.tex")
            with open(tex_p, "w", encoding="utf-8") as f:
                f.write(standalone_latex)
            res = subprocess.run(
                [pdflatex_bin, "-interaction=nonstopmode", "-output-directory", tmpd, tex_p],
                text=True,
                capture_output=True,
                check=False,
            )
            built = os.path.join(tmpd, "document.pdf")
            if res.returncode != 0 or not os.path.isfile(built):
                raise LiterateError(f"pdflatex failed ({res.returncode}): {res.stdout[-500:]}")
            shutil.copyfile(built, out_abs)
        return "pdflatex"

    raise LiterateError("Neither pandoc+typst nor pdflatex is installed on PATH; use --tex to emit LaTeX only")


@dataclass
class LiterateResult:
    source_path: str
    run: O.RunResult
    standalone_latex: str
    tex_path: Optional[str] = None
    pdf_path: Optional[str] = None
    backend: Optional[str] = None
    eval_count: int = 0
    table_count: int = 0


def render_literate(
    source_path: str,
    *,
    pdf_path: Optional[str] = None,
    tex_path: Optional[str] = None,
    check_sizes: bool = False,
    check_proofs: bool = False,
) -> LiterateResult:
    """Execute a literate Wombat4 `.w` file and render its live-verified `.tex` and/or `.pdf`."""
    if not os.path.isfile(source_path):
        raise LiterateError(f"Source file not found: {source_path}")
    with open(source_path, "r", encoding="utf-8") as f:
        src = f.read()

    default_title = os.path.splitext(os.path.basename(source_path))[0].replace("_", " ")
    doc = parse_literate_source(src, default_title=default_title)

    ast = compiler.parse_file(source_path)
    if check_sizes:
        try:
            WUniv.check_ast_universes(ast)
        except WUniv.UniverseCycleError as exc:
            raise LiterateError(f"Topos size check failed: {exc}") from exc
    if check_proofs:
        prep = WProof.check_ast_proofs(ast)
        if not prep.ok:
            raise LiterateError("Proof check failed: " + "; ".join(prep.errors))

    run = O.compile_and_run_ast(ast)
    if run.failed:
        raise LiterateError(f"Wombat4 execution failed: {run.scope.fail_reason}")

    body_latex, standalone_latex = build_latex_body_and_standalone(doc, run)

    if tex_path:
        tex_abs = os.path.abspath(tex_path)
        tdir = os.path.dirname(tex_abs)
        if tdir:
            os.makedirs(tdir, exist_ok=True)
        with open(tex_abs, "w", encoding="utf-8") as f:
            f.write(standalone_latex)

    backend: Optional[str] = None
    if pdf_path:
        backend = compile_latex_to_pdf(doc, body_latex, standalone_latex, pdf_path)

    return LiterateResult(
        source_path=source_path,
        run=run,
        standalone_latex=standalone_latex,
        tex_path=tex_path,
        pdf_path=pdf_path,
        backend=backend,
        eval_count=sum(1 for b in doc.blocks if b.kind == "eval"),
        table_count=sum(1 for b in doc.blocks if b.kind == "table"),
    )
