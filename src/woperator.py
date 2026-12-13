# woperator.py -- build operator datastructure from operator declarations

import utility as U
import wast as A
import lexer
import regex as re
import decimal

from typing import List, Dict, Tuple, Optional, Any, Union, Iterator, Iterable, cast
from dataclasses import dataclass


@dataclass
class SSparam:
    precedence: Optional[decimal.Decimal]
    pos: int
    ssParamLen: int
    subsubs: Optional[List['SSsubop']]
    keyword: Optional[str] = None


@dataclass
class SSsubop:
    subop: List[str]
    occur: str
    v: Dict[str, Any]
    prepend: bool = False
    associative: bool = False


@dataclass
class OpInfo:
    left: Optional[SSparam]
    astFun: Any
    paramLen: int
    subops: List[SSsubop]


noLeft: Dict[Any, Any] = {}
withLeft: Dict[Any, Any] = {}
declared_operator_symbols: set[str] = set()
declared_op_ids: Dict[str, int] = {}


def reset_operators() -> None:
    noLeft.clear()
    withLeft.clear()
    declared_operator_symbols.clear()
    declared_op_ids.clear()
    lexer.update_operator_only_pattern(declared_operator_symbols)


def removeOperatorsByTokens(tokens: List[str], include_no_left: bool = False) -> None:
    """Remove existing operator registrations whose entry tokens intersect `tokens`.

    Used by `%^overrideOperator` in custom syntax environments (such as `wlib/sciw.wh`)
    so domain headers can cleanly rebind operators like `+`, `-`, `*`, `/` without
    mutating already-parsed core ASTs or breaking `wlib/wombat.wh`.
    """
    tok_set = set(tokens)
    dicts = [withLeft, noLeft] if include_no_left else [withLeft]
    for d in dicts:
        keys_to_remove: set[Any] = set()
        for t in tok_set:
            entries = d.get(t)
            if isinstance(entries, list):
                for k in entries:
                    keys_to_remove.add(k)
        # Drop removed opKeys from all index lists and remove their own dict entries
        for k in list(keys_to_remove):
            d.pop(k, None)
        for k in list(d.keys()):
            v = d[k]
            if isinstance(v, list):
                new_v = [item for item in v if isinstance(item, OpInfo) or item not in keys_to_remove]
                if new_v:
                    d[k] = new_v
                else:
                    del d[k]
        for t in tok_set:
            if t in d and not d[t]:
                del d[t]


def getKeyTuple(subops: List[SSsubop]) -> Tuple[Any, ...]:
    kt0: Tuple[Any, ...] = ()
    if subops[0].occur in ["mandatory", "repeating1"]:
        if subops[0].v['param'] is not None:
            assert subops[0].v['param'].subsubs is None
        kt0 = (tuple(subops[0].subop),)
        if len(subops) > 1 and subops[0].v['param'] is None:
            kt0 = (tuple(subops[0].subop), None)
    if len(subops) == 1:
        return kt0
    return kt0 + getKeyTuple(subops[1:])


def subsubEqual(ss1: Optional[List[SSsubop]], ss2: Optional[List[SSsubop]]) -> None:
    if ss1 == ss2:
        return
    assert ss1 is not None and ss2 is not None
    assert ss1[0].subop == ss2[0].subop
    assert ss1[0].occur == ss2[0].occur
    assert ss1[0].prepend == ss2[0].prepend
    if ss1[0].v['param'] is None:
        assert ss2[0].v['param'] is None
    else:
        subsubEqual(ss1[0].v['param'].subsubs, ss2[0].v['param'].subsubs)
    subsubEqual(ss1[1:], ss2[1:])


def subOpCompat(so1: List[SSsubop], so2: List[SSsubop]) -> None:
    if len(so1) == 0 and len(so2) == 0:
        return
    assert len(so1) != 0 and len(so2) != 0
    if (so1[0].occur in ["mandatory", "repeating1"]) != (so2[0].occur in ["mandatory", "repeating1"]):
        return
    if so1[0].occur in ["mandatory", "repeating1"] and so2[0].occur in ["mandatory", "repeating1"]:
        if so1[0].subop != so2[0].subop:
            return
        if (so1[0].v['param'] is None) != (so2[0].v['param'] is None):
            return
    else:
        assert so1[0].occur == so2[0].occur
        assert so1[0].subop == so2[0].subop
        assert so1[0].prepend == so2[0].prepend
        assert so1[0].associative == so2[0].associative
        if so1[0].v['param'] is not None and so2[0].v['param'] is not None:
            subsubEqual(so1[0].v['param'].subsubs, so2[0].v['param'].subsubs)
    subOpCompat(so1[1:], so2[1:])


def checkCompat(oi1: OpInfo, oi2: OpInfo) -> None:
    if oi1.left is not None and oi2.left is not None:
        if oi1.left.keyword == oi2.left.keyword:
            assert oi1.left.precedence == oi2.left.precedence, (
                f"Incompatible left precedence: {oi1.astFun}({oi1.left.precedence}) vs {oi2.astFun}({oi2.left.precedence})"
            )
    else:
        assert (oi1.left is None) == (oi2.left is None)
    subOpCompat(oi1.subops, oi2.subops)


def _register_entry_token(whichDict: Dict[Any, Any], tok: str, opKey: Tuple[Any, ...]) -> None:
    if tok not in whichDict:
        whichDict[tok] = []
    if opKey not in whichDict[tok]:
        whichDict[tok].append(opKey)


def insertOp(whichDict: Dict[Any, Any], opInfo: OpInfo) -> None:
    opKey = getKeyTuple(opInfo.subops)
    if opKey not in whichDict:
        whichDict[opKey] = []
    whichDict[opKey].append(opInfo)

    # Register any leading optional / repeating0 suboperator tokens as valid entry points
    for ss in opInfo.subops:
        for choice in ss.subop:
            _register_entry_token(whichDict, choice, opKey)
        if ss.occur in ["mandatory", "repeating1"]:
            break

    if len(opKey) == 1:
        for choice in opKey[0]:
            _register_entry_token(whichDict, choice, opKey)
        return

    curKey = opKey[:-1]
    compatChecked = False
    while len(curKey) > 0:
        if curKey not in whichDict:
            whichDict[curKey] = [opKey]
        else:
            assert not isinstance(whichDict[curKey], OpInfo)
            if not compatChecked:
                first_opKey = whichDict[curKey][0]
                checkCompat(opInfo, whichDict[first_opKey][0])
                compatChecked = True
            if opKey not in whichDict[curKey]:
                whichDict[curKey].append(opKey)
        if len(curKey) == 1 and isinstance(curKey[0], tuple):
            for choice in curKey[0]:
                _register_entry_token(whichDict, choice, opKey)
        curKey = curKey[:-1]


def mctlEval(s: Optional[str]) -> Any:
    if s is None or s == "None":
        return None
    if s in A.AST_OPERATORS:
        return A.AST_OPERATORS[s]
    if s.isidentifier() or "." in s:
        return A.AstIdentifier(identifier=s)
    return A.AstIdentifier(identifier=s)


sopSpecRE = re.compile(r'''
    (?:
        \[
            \s*
            (?P<subops>
                (?P<alt>
                    " (?: [^\\"] | \\. )* "
                )
                (?:
                    \s* \| \s*
                    (?P<alt>
                        " (?: [^\\"] | \\. )* "
                    )
                )*
            )
            (?:\s*(?P<occur>mandatory|optional|repeating0|repeating1|repeating))?
            (?:\s*(?P<prepend>prepend))?
            (?:\s*(?P<associative>associative))?
        \s*\]
    ) |
    (?:
        \s*\(
            (?:\s*(?P<keyword>[a-zA-Z_][a-zA-Z0-9_]*))?
            (?:\s*(?P<precedence>\d+\.?\d*))?
            (?:\s*(?P<FIXME>[^\w\s()\[\]{}'"])(?P<subsubs>.+)(?P=FIXME))?
        \s*\)
    )
    ''', re.VERBOSE)


def genSopSpec(fromRE: Iterable[Any]) -> Iterator[Union[SSsubop, SSparam]]:
    pos = 0
    for mss in fromRE:
        if mss.group("subops"):
            assert mss[0][0] == '['
            occur = "mandatory"
            if mss.group("occur"):
                occur = mss.group("occur")
                if occur == "repeating":
                    occur = "repeating0"
            alt = mss.captures("alt")
            subop_list = list(map(U.unquote, alt))
            choicePos = pos if len(subop_list) > 1 else None
            if choicePos is not None:
                pos += 1
            yield SSsubop(
                subop=subop_list,
                occur=occur,
                v=dict(param=None, nextMandatory=None, nextPossibles=None, choicePos=choicePos),
                prepend=bool(mss.group("prepend")),
                associative=bool(mss.group("associative")),
            )
        else:
            assert re.match(r'\s*\(', mss[0]) is not None
            pT = mss.group("precedence")
            kW = mss.group("keyword")
            _, subsubs, ssParamLen = getSopSpec(mss.group("subsubs"))
            yield SSparam(
                precedence=None if pT is None else decimal.Decimal(pT),
                pos=pos,
                ssParamLen=ssParamLen,
                subsubs=subsubs,
                keyword=kW,
            )
            pos += 1


def ssPair(sopAndParam: Iterator[Union[SSsubop, SSparam]]) -> Iterator[SSsubop]:
    sop = next(sopAndParam, None)
    if sop is None:
        return
    assert isinstance(sop, SSsubop)
    while True:
        nxt = next(sopAndParam, None)
        if nxt is not None and isinstance(nxt, SSparam):
            sop.v['param'] = nxt
            yield sop
            sop = next(sopAndParam, None)
            if sop is None:
                return
        elif nxt is None:
            sop.v['param'] = None
            yield sop
            return
        else:
            sop.v['param'] = None
            yield sop
            sop = nxt


def getMandPoss(sopSpec: List[SSsubop], i: int, pLen: int) -> Tuple[Optional[List[str]], List[str], int]:
    if i == len(sopSpec):
        return None, [], pLen
    nextNextMan, nextPoss, pLen = getMandPoss(sopSpec, i + 1, pLen)
    p = sopSpec[i].v['param']
    if p is not None:
        pLen = max(p.pos + 1, pLen)
    choicePos = sopSpec[i].v.get('choicePos')
    if choicePos is not None:
        pLen = max(choicePos + 1, pLen)
    if p is not None and p.subsubs:
        subNextMan, subPoss, _ = getMandPoss(p.subsubs, 0, 0)
        sopSpec[i].v['nextMandatory'] = subNextMan if subNextMan is not None else nextNextMan
        sopSpec[i].v['nextPossibles'] = subPoss if subNextMan is not None else subPoss + nextPoss
    else:
        sopSpec[i].v['nextMandatory'] = nextNextMan
        sopSpec[i].v['nextPossibles'] = nextPoss
    if sopSpec[i].occur in ['mandatory', 'repeating1']:
        return sopSpec[i].subop, list(sopSpec[i].subop), pLen
    return sopSpec[i].v['nextMandatory'], sopSpec[i].subop + sopSpec[i].v['nextPossibles'], pLen


def getSopSpec(sopSpecText: Optional[str]) -> Tuple[Optional[SSparam], Optional[List[SSsubop]], int]:
    if sopSpecText is None:
        return None, None, 0
    sopSpecText = sopSpecText.strip()
    sopSpecUnpaired = list(genSopSpec(re.finditer(sopSpecRE, sopSpecText)))
    if sopSpecText[0] == '(':
        left = cast(SSparam, sopSpecUnpaired[0])
        sopSpec = list(ssPair(iter(sopSpecUnpaired[1:])))
    else:
        left = None
        sopSpec = list(ssPair(iter(sopSpecUnpaired)))

    _, _, pLen = getMandPoss(sopSpec, 0, (1 if left is not None else 0))
    for i in range(len(sopSpec)):
        if sopSpec[i].occur in ['repeating0', 'repeating1']:
            sopSpec[i].v['nextPossibles'].extend(sopSpec[i].subop)
    return left, sopSpec, pLen


def isDuplicateOp(oi1: OpInfo, oi2: OpInfo) -> bool:
    if (oi1.left is None) != (oi2.left is None):
        return False
    if oi1.left is not None and oi2.left is not None:
        if oi1.left.precedence != oi2.left.precedence or oi1.left.keyword != oi2.left.keyword:
            return False
    if oi1.paramLen != oi2.paramLen:
        return False

    f1, f2 = oi1.astFun, oi2.astFun
    if type(f1) != type(f2):
        return False
    if isinstance(f1, A.AstNode):
        if str(f1) != str(f2):
            return False
    elif f1 != f2:
        return False

    if len(oi1.subops) != len(oi2.subops):
        return False
    for s1, s2 in zip(oi1.subops, oi2.subops):
        if (
            s1.subop != s2.subop
            or s1.occur != s2.occur
            or s1.prepend != s2.prepend
            or s1.associative != s2.associative
        ):
            return False
        if (s1.v.get('param') is None) != (s2.v.get('param') is None):
            return False
        if s1.v.get('param') is not None:
            p1, p2 = s1.v['param'], s2.v['param']
            if p1.precedence != p2.precedence or p1.keyword != p2.keyword:
                return False
    return True


def is_subop_identifier(s: str) -> bool:
    return bool(
        re.match(
            r"^(?:\$[a-zA-Z_][a-zA-Z0-9_]*|[a-zA-Z\u0370-\u03ff\u1f00-\u1ffe][_a-zA-Z0-9\u0370-\u03ff\u1f00-\u1ffe]*[%?]?'*)$",
            s,
        )
    )


def extract_and_register_suboperators(sopSpec: List[SSsubop]) -> None:
    changed = False

    def recurse(subops_list: List[SSsubop]) -> None:
        nonlocal changed
        for ss in subops_list:
            for item in ss.subop:
                if item and not item.isspace() and not item.startswith('!') and not is_subop_identifier(item):
                    if item not in declared_operator_symbols:
                        declared_operator_symbols.add(item)
                        changed = True
            if ss.v.get('param') is not None and ss.v['param'].subsubs is not None:
                recurse(ss.v['param'].subsubs)

    recurse(sopSpec)
    if changed:
        lexer.update_operator_only_pattern(declared_operator_symbols)


def doOperatorCmd(astFun: Any, sopSpecText: str) -> None:
    left, sopSpec, pCnt = getSopSpec(sopSpecText)
    assert sopSpec is not None
    if sopSpec:
        extract_and_register_suboperators(sopSpec)
    evaluatedFun = mctlEval(astFun) if isinstance(astFun, str) else astFun

    whichDict = withLeft if left else noLeft
    opKey = getKeyTuple(sopSpec)
    new_op = OpInfo(left=left, astFun=evaluatedFun, paramLen=pCnt, subops=sopSpec)
    if opKey in whichDict:
        assert isinstance(whichDict[opKey], list)
        for existing_op in whichDict[opKey]:
            if isDuplicateOp(existing_op, new_op):
                return

    insertOp(whichDict, new_op)
