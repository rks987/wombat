# lexer.py -- turn file into iterator of tokens

from collections.abc import Iterable
from typing import NamedTuple, Generator, Tuple, List, Dict, Optional, Pattern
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


def reset_lexer_state() -> None:
    global tokenClassByPrio, tokenClassPrios
    tokenClassByPrio = {}
    tokenClassPrios = []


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
    lineNum = 0
    if _top:
        yield Token(
            tT=TokTT(text="!!SOF", tType="OperatorOnly"),
            indent=0,
            whiteB4=False,
            location=(fileName, 0, 0),
        )
    with open(fileName, "r", encoding="utf-8") as f:
        for line in f:
            whiteB4 = True  # at a new line
            lineNum += 1
            indentM = white.match(line)
            if indentM is None:
                continue
            indent = len(indentM[0])
            pos = indent
            if upSlash.match(line, indent):
                # lex command: %/include or %/token
                m = re.compile(r"include\s+(\S+)\s*\n?").fullmatch(line, indent + 2)
                if m:
                    include_path = m[1]
                    if not os.path.isabs(include_path):
                        include_path = os.path.join(os.path.dirname(os.path.abspath(fileName)), include_path)
                    yield from lexer(include_path, _top=False)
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
