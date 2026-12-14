# lexer.py -- turn file into iterator of tokens

from collections.abc import Iterable
from typing import NamedTuple, Generator, Tuple, List, Dict, Optional, Pattern, Set
import decimal
import re
import os
import utility as U


class TokTT(NamedTuple):
    text: str
    tType: str


class Token(NamedTuple):
    tT: TokTT
    indent: int
    whiteB4: bool
    location: Tuple[str, int, int]
    level_annot: Optional[str] = None


class TokenClass(NamedTuple):
    tokRE: Pattern[str]
    tType: str


class Found(NamedTuple):
    tokTT: TokTT
    length: int


white: Pattern[str] = re.compile(r"\s*")
upSlash: Pattern[str] = re.compile(r"\%\/")
importCmdRE: Pattern[str] = re.compile(r"%\^import\s+([A-Za-z0-9_.]+)(?:\s*#.*)?\s*\n?$")
_WLIB_DIR: str = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "wlib"))

# Optional tight universe-level / mugen displacement suffix on any identifier or operator:
#   ↑<spec>   (Unicode primary: ↑0, ↑+1, ↑u, ↑`u, ↑``u, ↑(u+1), ↑(1, 0))
#   ^^<spec>  (ASCII fallback; zero conflict with binary '^' exponentiation)
#   ⁰¹²...    (Unicode superscript digits shorthand for ↑0, ↑1, ↑2, ...)
UNIV_SUFFIX_RE: Pattern[str] = re.compile(
    r"(?:↑|\^\^)(?:\([^()\n]+\)|\+?[0-9]+|\+?`{0,2}[a-zA-Z\u0370-\u03ff\u1f00-\u1ffe][_a-zA-Z0-9\u0370-\u03ff\u1f00-\u1ffe]*)|[⁰¹²³⁴⁵⁶⁷⁸⁹]+"
)
LEVEL_ANNOT_TYPES = frozenset({"Identifier", "NewIdentifier", "NewFreeIdentifier", "OperatorOnly"})

tokenClassByPrio: Dict[decimal.Decimal, List[TokenClass]] = {}
tokenClassPrios: List[decimal.Decimal] = []
_included_files: Set[str] = set()


def reset_lexer_state() -> None:
    global tokenClassByPrio, tokenClassPrios, _included_files
    tokenClassByPrio = {}
    tokenClassPrios = []
    _included_files = set()


def resolve_import_package(pkg_name: str, from_file: str) -> Optional[str]:
    """Resolve a dotted `%^import` package name (e.g. `wombat.spec.nat`) to a `.wh`/`.w` file."""
    parts = pkg_name.split(".")
    candidates: List[str] = []
    if parts[0] == "wombat" and len(parts) >= 2:
        rel = os.path.join(*parts[1:])
        candidates.append(os.path.join(_WLIB_DIR, rel + ".wh"))
        candidates.append(os.path.join(_WLIB_DIR, rel + ".w"))
        if parts[1] == "core" and len(parts) == 2:
            candidates.append(os.path.join(_WLIB_DIR, "wombat.wh"))
    base_dir = os.path.dirname(os.path.abspath(from_file))
    rel_all = os.path.join(*parts)
    candidates.append(os.path.join(base_dir, rel_all + ".wh"))
    candidates.append(os.path.join(base_dir, rel_all + ".w"))
    for c in candidates:
        if os.path.isfile(c):
            return os.path.abspath(c)
    return None


def insertTokenClass(prio: decimal.Decimal, tokenClass: TokenClass) -> None:
    global tokenClassPrios
    if prio in tokenClassByPrio:
        # Avoid duplicate identical token classes on re-include
        for existing in tokenClassByPrio[prio]:
            if existing.tType == tokenClass.tType and existing.tokRE.pattern == tokenClass.tokRE.pattern:
                return
        tokenClassByPrio[prio].append(tokenClass)
    else:
        tokenClassByPrio[prio] = [tokenClass]
        tokenClassPrios = sorted(list(tokenClassByPrio.keys()), reverse=True)


def update_operator_only_pattern(
    symbols: Iterable[str], prio: decimal.Decimal = decimal.Decimal('10')
) -> None:
    global tokenClassPrios
    sorted_symbols = sorted((s for s in symbols if s), key=len, reverse=True)
    if not sorted_symbols:
        tokenClassByPrio.pop(prio, None)
        tokenClassPrios = sorted(list(tokenClassByPrio.keys()), reverse=True)
        return
    pattern_str = r"(?P<token>`*(?:" + "|".join(re.escape(s) for s in sorted_symbols) + r")'*)"
    tc = TokenClass(tType="OperatorOnly", tokRE=re.compile(pattern_str))
    tokenClassByPrio[prio] = [tc]
    tokenClassPrios = sorted(list(tokenClassByPrio.keys()), reverse=True)


def lexer(fileName: str, _top: bool = True) -> Generator[Token, None, None]:
    abs_file = os.path.abspath(fileName)
    _included_files.add(abs_file)
    with open(fileName, "r", encoding="utf-8") as f:
        lines = f.readlines()
    yield from _lex_lines(lines, fileName, _top=_top)


def lexer_text(text: str, fileName: str, _top: bool = True) -> Generator[Token, None, None]:
    """Lex an in-memory Wombat4 buffer without touching disk (for LSP & linters)."""
    abs_file = os.path.abspath(fileName)
    _included_files.add(abs_file)
    lines = text.splitlines(keepends=True)
    if not lines:
        lines = [""]
    yield from _lex_lines(lines, fileName, _top=_top)


def _lex_lines(lines: Iterable[str], fileName: str, _top: bool = True) -> Generator[Token, None, None]:
    lineNum = 0
    if _top:
        yield Token(
            tT=TokTT(text="!!SOF", tType="OperatorOnly"),
            indent=0,
            whiteB4=False,
            location=(fileName, 0, 0),
        )
    for line in lines:
            whiteB4 = True  # at a new line
            lineNum += 1
            indentM = white.match(line)
            if indentM is None:
                continue
            indent = len(indentM[0])
            pos = indent
            if line.startswith("#%", indent):
                continue
            imp_m = importCmdRE.match(line, indent)
            if imp_m:
                pkg = imp_m.group(1)
                resolved = resolve_import_package(pkg, fileName)
                if resolved is not None and resolved not in _included_files:
                    yield from lexer(resolved, _top=False)
                    # Clean statement boundary after imported module
                    yield Token(
                        tT=TokTT(text=";", tType="OperatorOnly"),
                        indent=0,
                        whiteB4=True,
                        location=(resolved, 0, 0),
                    )
                continue
            if upSlash.match(line, indent):
                # lex command: %/include or %/token
                m = re.compile(r"include\s+(\S+)\s*\n?").fullmatch(line, indent + 2)
                if m:
                    include_path = m[1]
                    if not os.path.isabs(include_path):
                        include_path = os.path.join(os.path.dirname(os.path.abspath(fileName)), include_path)
                    abs_inc = os.path.abspath(include_path)
                    if abs_inc not in _included_files:
                        yield from lexer(abs_inc, _top=False)
                else:
                    n = re.compile(
                        r'token\s+(\w+)\s+(\d+\.?\d*)\s+("(?:[^\\"]|\\.)*")?\s*([^\n]+)'
                    ).match(line, indent + 2)
                    if n:
                        tokenClass = TokenClass(tType=n[1], tokRE=re.compile(n[4]))
                        insertTokenClass(decimal.Decimal(n[2]), tokenClass)
                    else:
                        raise Exception("unknown %/ cmd: " + line)
            else:
                while pos < len(line):
                    found: Optional[Found] = None
                    for p in tokenClassPrios:
                        if found is not None:
                            break
                        for tc in tokenClassByPrio[p]:
                            tm = tc.tokRE.match(line, pos)
                            if tm and len(tm[0]) > 0:
                                tt = tm['token']
                                tokTT = TokTT(text=tt, tType=tc.tType)
                                if found is not None:
                                    if found != Found(tokTT=tokTT, length=len(tm[0])):
                                        U.die(
                                            "conflicting tokens: " + found.tokTT.text + " vs " + tm['token'],
                                            fileName,
                                            lineNum,
                                            pos,
                                        )
                                else:
                                    found = Found(tokTT=tokTT, length=len(tm[0]))
                    if found:
                        tok_len = found.length
                        level_annot: Optional[str] = None
                        if found.tokTT.tType in LEVEL_ANNOT_TYPES:
                            um = UNIV_SUFFIX_RE.match(line, pos + tok_len)
                            if um:
                                level_annot = um[0]
                                tok_len += len(level_annot)
                        wm = white.match(line, pos + tok_len)
                        wlen = len(wm[0]) if wm else 0
                        gotWhite = (pos + tok_len + wlen == len(line)) or (wlen > 0)
                        if found.tokTT.tType != 'Comment':
                            yield Token(
                                tT=found.tokTT,
                                indent=indent,
                                whiteB4=whiteB4,
                                location=(fileName, lineNum, pos),
                                level_annot=level_annot,
                            )
                        whiteB4 = gotWhite
                        indent = -1
                        pos += tok_len + wlen
                    else:
                        if pos < len(line) and not line[pos:].isspace():
                            U.die("unrecognized token: " + line[pos:].strip(), fileName, lineNum, pos)
                        pos = len(line)
    if _top:
        yield Token(
            tT=TokTT(text="!!EOF", tType="OperatorOnly"),
            indent=0,
            whiteB4=True,
            location=(fileName, lineNum + 1, 0),
        )
