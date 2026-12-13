# compiler.py -- Operator-precedence parser from Wombat4 tokens to AST

import os
import re
import sys
import decimal
from typing import List, Dict, Tuple, Optional, Any, Iterator
from dataclasses import dataclass

import utility as U
import wast as A
import lexer as L
import woperator as op
import wuniverse as WUniv


def _attach_level(node: A.AstNode, tok: Optional[L.Token]) -> None:
    if tok is not None and tok.level_annot is not None:
        try:
            node.level_annot = WUniv.parse_level_annot(tok.level_annot)
        except WUniv.LevelParseError as exc:
            U.die(str(exc), *tok.location)


class TrackingIterator:
    def __init__(self, it: Iterator[L.Token]) -> None:
        self.it = it
        self.history: List[L.Token] = []
        self.peeked: List[L.Token] = []

    def __iter__(self) -> 'TrackingIterator':
        return self

    def __next__(self) -> L.Token:
        if self.peeked:
            tok = self.peeked.pop(0)
        else:
            tok = next(self.it)
        self.history.append(tok)
        return tok

    def prepend(self, tok: Optional[L.Token]) -> None:
        if tok is not None:
            self.peeked.insert(0, tok)
            if self.history and self.history[-1] == tok:
                self.history.pop()

    @property
    def last_tok(self) -> Optional[L.Token]:
        return self.history[-1] if self.history else None


def prepend(tok: Optional[L.Token], toks: Iterator[L.Token]) -> Iterator[L.Token]:
    if hasattr(toks, 'prepend'):
        toks.prepend(tok)  # type: ignore[attr-defined]
    return toks


def get_real_path(filename: Optional[str]) -> Optional[str]:
    if not filename:
        return None
    path = os.path.abspath(filename)
    base = os.path.basename(path)
    if base.startswith(".lsp_temp_"):
        path = os.path.join(os.path.dirname(path), base[10:])
    return path


operatorRE = re.compile(r'\s*("(?:[^\\"]|\\.)+"|[A-Za-z0-9_.]+)\s+([^\n]+)\n?$')


def doMCTcmd(cmd: str, tok: L.Token) -> A.AstNode:
    if cmd.startswith('operator '):
        mo = operatorRE.match(cmd[9:])
        if mo:
            ast_name = U.unquote(mo.group(1))
            op.doOperatorCmd(ast_name, mo.group(2))
        else:
            U.die("invalid operator decl: " + cmd, *tok.location)
    elif cmd.startswith('overrideOperator '):
        raw_tokens = re.findall(r'"(?:[^\\"]|\\.)*"', cmd[17:])
        if not raw_tokens:
            U.die("invalid overrideOperator decl (expected quoted suboperator tokens): " + cmd, *tok.location)
        toks_to_clear = [U.unquote(t) for t in raw_tokens]
        op.removeOperatorsByTokens(toks_to_clear)
    elif cmd.startswith('import '):
        # Module interface (.wi) resolution is deferred to the separate-compilation milestone.
        pass
    elif cmd.startswith('package '):
        pass
    elif cmd.startswith('export '):
        pass
    else:
        U.die("unknown MCTcmd: " + cmd, *tok.location)
    return A.zeroTuple()


def opFunL(fun: Any, astL: Tuple[Optional[A.AstNode], ...]) -> A.AstNode:
    astL_filtered = tuple(a for a in astL if a is not None)
    for a in astL_filtered:
        assert isinstance(a, A.AstNode), f"Expected AstNode, got {type(a)}: {a}"
    if fun is None:
        assert len(astL_filtered) <= 1
        return astL_filtered[0] if astL_filtered else A.zeroTuple()
    if callable(fun):
        return fun(astL_filtered)
    if len(astL_filtered) == 0:
        return fun
    arg = astL_filtered[0] if len(astL_filtered) == 1 else A.AstTuple(members=astL_filtered)
    return A.AstCall(procParam=A.AstTuple(members=(fun, arg)))


def astMatchesKeyword(node: Any, keyword: str) -> bool:
    if keyword == "identifier":
        return isinstance(node, A.AstIdentifier)
    if isinstance(node, A.AstCall):
        func = node.funct()
        if isinstance(func, A.AstIdentifier) and func.identifier == keyword:
            return True
    return False


def getNextNonComment(toks: Iterator[L.Token]) -> Tuple[Optional[L.Token], Iterator[L.Token]]:
    tok = next(toks, None)
    while tok is not None and tok.tT.tType in ('Comment', 'MCTcmd', 'Pragma'):
        if tok.tT.tType == 'MCTcmd':
            doMCTcmd(tok.tT.text, tok)
        tok = next(toks, None)
    return tok, toks


def getMatchingOpInfos(opDict: Dict[Any, Any], token_text: str) -> List[op.OpInfo]:
    if token_text not in opDict:
        return []
    val = opDict[token_text]
    oiL: List[op.OpInfo] = []
    if isinstance(val, op.OpInfo):
        oiL.append(val)
    else:
        for item in val:
            if isinstance(item, op.OpInfo):
                if item not in oiL:
                    oiL.append(item)
            elif item in opDict:
                target = opDict[item]
                if isinstance(target, op.OpInfo):
                    if target not in oiL:
                        oiL.append(target)
                elif isinstance(target, list):
                    for subitem in target:
                        if isinstance(subitem, op.OpInfo) and subitem not in oiL:
                            oiL.append(subitem)

    def countKeywords(oi: op.OpInfo) -> int:
        cnt = 0
        if oi.left is not None and oi.left.keyword is not None:
            cnt += 1
        for sop in oi.subops:
            param = sop.v.get('param')
            if param is not None and param.keyword is not None:
                cnt += 1
        return cnt

    oiL.sort(key=countKeywords, reverse=True)
    return oiL


@dataclass
class OpCtx:
    upOpCtx: Optional['OpCtx']
    indx: int
    altOpInfos: List[op.OpInfo]
    token: Optional[L.Token] = None


def posSubop(tokTT: L.TokTT, opCtx: Optional[OpCtx]) -> bool:
    if tokTT.tType not in ('Identifier', 'OperatorOnly'):
        return False
    if opCtx is None or len(opCtx.altOpInfos) == 0:
        return False

    text = tokTT.text
    for oi in opCtx.altOpInfos:
        if opCtx.indx < len(oi.subops):
            next_poss = oi.subops[opCtx.indx].v['nextPossibles']
            if next_poss is not None and text in next_poss:
                return True
            next_man = oi.subops[opCtx.indx].v['nextMandatory']
            if next_man is not None and text in next_man:
                return True

    for oi in opCtx.altOpInfos:
        if opCtx.indx < len(oi.subops) and oi.subops[opCtx.indx].v['nextMandatory'] is None:
            return posSubop(tokTT, opCtx.upOpCtx)
    return False


def needNoLeft(
    tok: L.Token,
    toks: Iterator[L.Token],
    opCtx: Optional[OpCtx],
    noneOK: bool,
) -> Tuple[Optional[L.Token], Iterator[L.Token]]:
    text = tok.tT.text
    if tok.tT.tType in ('Identifier', 'OperatorOnly') and (
        posSubop(tok.tT, opCtx) or (text not in op.noLeft and text in op.withLeft)
    ):
        if noneOK:
            return None, prepend(tok, toks)
        defOperandTok = L.Token(
            tT=L.TokTT(text='!!defaultOperand', tType='OperatorOnly'),
            indent=-1,
            whiteB4=False,
            location=tok.location,
        )
        return defOperandTok, prepend(tok, toks)
    return tok, toks


def needLeft(tok: L.Token, toks: Iterator[L.Token]) -> Tuple[L.Token, Iterator[L.Token]]:
    text = tok.tT.text
    if tok.tT.tType not in ('Identifier', 'OperatorOnly') or text not in op.withLeft:
        return (
            L.Token(
                tT=L.TokTT(text=" ", tType='OperatorOnly'),
                indent=-1,
                whiteB4=False,
                location=tok.location,
            ),
            prepend(tok, toks),
        )
    return tok, toks


def getExpr(
    toks: Iterator[L.Token],
    left: Optional[A.AstNode],
    prio: Optional[decimal.Decimal],
    opCtx: Optional[OpCtx],
    noneOK: bool,
) -> Tuple[Optional[A.AstNode], Iterator[L.Token]]:
    tok, toks = getNextNonComment(toks)
    if tok is None:
        return None, toks

    if left is None:
        start_pos = (tok.location[1], tok.location[2], tok.location[0])
    else:
        start_pos = (
            (left.start_line, left.start_col, left.filename)
            if left.start_line is not None
            else None
        )

    opDict: Optional[Dict[Any, Any]] = op.withLeft if left is not None else op.noLeft
    oiL: Optional[List[op.OpInfo]] = None

    if left is None:
        tok_opt, toks = needNoLeft(tok, toks, opCtx, noneOK)
        if tok_opt is None:
            return None, toks
        tok = tok_opt
    else:
        if posSubop(tok.tT, opCtx):
            return left, prepend(tok, toks)
        tok, toks = needLeft(tok, toks)
        if posSubop(tok.tT, opCtx):
            return left, prepend(tok, toks)
        text = tok.tT.text
        if not (tok.tT.tType in ("Identifier", "OperatorOnly") and text in op.withLeft):
            U.die(f"Unexpected token '{tok.tT.text}' where infix operator expected", *tok.location)
        oiL = getMatchingOpInfos(op.withLeft, text)
        oiL = [
            oi
            for oi in oiL
            if oi.left is None or oi.left.keyword is None or astMatchesKeyword(left, oi.left.keyword)
        ]
        if not oiL:
            return left, prepend(tok, toks)
        zopInfo = oiL[0]
        assert zopInfo.left is not None
        if prio is not None and zopInfo.left.precedence is not None and zopInfo.left.precedence < prio:
            return left, prepend(tok, toks)

    text = tok.tT.text
    assert opDict is not None
    if text not in opDict or tok.tT.tType in ('Literal', 'NewIdentifier', 'NewFreeIdentifier', 'NewOperator', 'ValueOperator'):
        assert left is None
        if tok.tT.tType == 'Literal':
            ast: A.AstNode = A.AstLiteral(const=tok.tT.text)
        elif tok.tT.tType in ('NewOperator', 'ValueOperator'):
            base_id = f"{{{tok.tT.text}}}"
            count = op.declared_op_ids.get(base_id, 0)
            op.declared_op_ids[base_id] = count + 1
            internal_id = base_id if count == 0 else f"{base_id}#ov{count}"
            ast = A.AstNewIdentifier(identifier=internal_id)
            op.doOperatorCmd(astFun=A.AstIdentifier(identifier=internal_id), sopSpecText=tok.tT.text)
        elif tok.tT.tType == 'Identifier':
            ast = A.AstIdentifier(identifier=tok.tT.text)
            _attach_level(ast, tok)
        elif tok.tT.tType == 'NewIdentifier':
            ast = A.AstNewIdentifier(identifier=tok.tT.text)
            _attach_level(ast, tok)
        elif tok.tT.tType == 'NewFreeIdentifier':
            ast = A.AstNewFreeIdentifier(identifier=tok.tT.text)
            _attach_level(ast, tok)
        else:
            U.die(f"Unexpected token '{tok.tT.text}' ({tok.tT.tType})", *tok.location)
            raise AssertionError("unreachable")
    else:
        if oiL is None:
            oiL = getMatchingOpInfos(opDict, text)
        opInfo, pAsts, toks = getSubops(
            toks=prepend(tok, toks),
            opCtx=OpCtx(upOpCtx=opCtx, indx=0, altOpInfos=oiL, token=tok),
            left=left,
        )
        ast = opFunL(opInfo.astFun, tuple(pAsts))
        _attach_level(ast, tok)
        if opInfo.astFun is None and tok.tT.text == "(":
            ast.explicit_parens = True
        else:
            ast.op_token = tok
            ast.op_info = opInfo
            if tok.tT.text == " ":
                ast.call_kind = "call"

    if start_pos is not None:
        ast.start_line = start_pos[0]
        ast.start_col = start_pos[1]
        ast.filename = get_real_path(start_pos[2])
        if isinstance(toks, TrackingIterator) and toks.last_tok is not None:
            ast.end_line = toks.last_tok.location[1]
            prefix_len = 2 if toks.last_tok.tT.tType == 'NewFreeIdentifier' else (
                1 if toks.last_tok.tT.tType == 'NewIdentifier' else 0
            )
            extra_len = len(toks.last_tok.level_annot) if toks.last_tok.level_annot else 0
            ast.end_col = toks.last_tok.location[2] + prefix_len + len(toks.last_tok.tT.text) + extra_len

    tok, toks = getNextNonComment(toks)
    if tok is None or posSubop(tok.tT, opCtx):
        return ast, prepend(tok, toks) if tok is not None else toks

    return getExpr(toks=prepend(tok, toks), left=ast, prio=prio, opCtx=opCtx, noneOK=False)


def getSubops(
    toks: Iterator[L.Token],
    opCtx: OpCtx,
    left: Optional[A.AstNode] = None,
) -> Tuple[op.OpInfo, List[Any], Iterator[L.Token]]:
    tok, toks = getNextNonComment(toks)
    if tok is None:
        raise Exception("Unexpected EOF in getSubops")
    oiL = opCtx.altOpInfos[:]
    if left is not None:
        oiL = [
            oi
            for oi in oiL
            if oi.left is None or oi.left.keyword is None or astMatchesKeyword(left, oi.left.keyword)
        ]
    maxPL = max(oi.paramLen for oi in oiL)
    pAstL: List[Any] = [None] * maxPL
    if left is not None:
        pAstL[0] = left
    indx = 0

    while True:
        if tok is None:
            raise Exception(f"Unexpected EOF in getSubops (indx={indx}, ops={[oi.astFun for oi in oiL]})")
        text = tok.tT.text
        orig_oiL = list(oiL)
        oiL = [
            oi
            for oi in oiL
            if text in oi.subops[indx].subop
            or (
                oi.subops[indx].occur not in ('mandatory', 'repeating1')
                and (
                    len(oi.subops) - 1 == indx
                    or (
                        oi.subops[indx].v['nextPossibles'] is not None
                        and text in oi.subops[indx].v['nextPossibles']
                    )
                )
            )
        ]
        if not oiL:
            U.die(
                f"Failed to match suboperator '{tok.tT.text}' (candidates: {[s.subop for oi in orig_oiL for s in [oi.subops[indx]]]})",
                *tok.location,
            )

        if len(oiL[0].subops) - 1 == indx and oiL[0].subops[indx].v['param'] is None:
            choicePos = oiL[0].subops[indx].v.get('choicePos')
            if choicePos is not None:
                lit = A.AstLiteral(const=f'"{tok.tT.text}"')
                _attach_level(lit, tok)
                lit.start_line = tok.location[1]
                lit.start_col = tok.location[2]
                lit.end_line = tok.location[1]
                lit.end_col = tok.location[2] + len(tok.tT.text)
                lit.filename = get_real_path(tok.location[0])
                pAstL[choicePos] = lit
            assert oiL[0].subops[indx].occur in ('mandatory', 'repeating1')
            return oiL[0], pAstL[:oiL[0].paramLen], toks

        sopPs: List[A.AstNode] = []
        while True:
            text = tok.tT.text if tok is not None else ""
            nextSopText = oiL[0].subops[indx].subop
            nextSopOccurs = [oi.subops[indx].occur for oi in oiL]
            is_repeating = any(oc in ('repeating0', 'repeating1') for oc in nextSopOccurs)

            if text not in nextSopText or (len(sopPs) == 1 and not is_repeating):
                compatible_oiL: List[op.OpInfo] = []
                for oi in oiL:
                    occur = oi.subops[indx].occur
                    has_param = oi.subops[indx].v['param'] is not None
                    if has_param:
                        if occur == 'mandatory' and len(sopPs) != 1:
                            continue
                        if occur == 'repeating1' and len(sopPs) < 1:
                            continue
                        if occur == 'optional' and len(sopPs) > 1:
                            continue
                    else:
                        if len(sopPs) != 0:
                            continue
                    compatible_oiL.append(oi)

                if compatible_oiL:
                    first_occur = compatible_oiL[0].subops[indx].occur
                    compatible_oiL = [oi for oi in compatible_oiL if oi.subops[indx].occur == first_occur]
                oiL = compatible_oiL
                nextSopOccurs = [oi.subops[indx].occur for oi in oiL]
                nextSopvparams = [oi.subops[indx].v['param'] for oi in oiL]

                if len(sopPs) == 0 and None in nextSopvparams:
                    oiL = [oi for oi in oiL if oi.subops[indx].v['param'] is None]
                    break
                if 'mandatory' in nextSopOccurs:
                    assert len(sopPs) == 1 and all(oc == 'mandatory' for oc in nextSopOccurs)
                    pAstL[oiL[0].subops[indx].v['param'].pos] = sopPs[0]
                elif not is_repeating:
                    assert len(sopPs) < 2 and all(oc == 'optional' for oc in nextSopOccurs)
                    pAstL[oiL[0].subops[indx].v['param'].pos] = sopPs[0] if sopPs else None
                else:
                    sopPs_final = list(sopPs)
                    if oiL[0].subops[indx].prepend:
                        pos_prev = 0 if indx == 0 else oiL[0].subops[indx - 1].v['param'].pos
                        prev_val = pAstL[pos_prev]
                        pAstL[pos_prev] = None
                        sopPs_final.insert(0, prev_val)
                    pAstL[oiL[0].subops[indx].v['param'].pos] = A.AstTuple(
                        members=tuple(sopPs_final),
                        is_associative=oiL[0].subops[indx].associative,
                    )
                break

            choicePos = oiL[0].subops[indx].v.get('choicePos')
            if choicePos is not None:
                lit = A.AstLiteral(const=f'"{tok.tT.text}"')
                _attach_level(lit, tok)
                lit.start_line = tok.location[1]
                lit.start_col = tok.location[2]
                lit.end_line = tok.location[1]
                lit.end_col = tok.location[2] + len(tok.tT.text)
                lit.filename = get_real_path(tok.location[0])
                if is_repeating:
                    if pAstL[choicePos] is None:
                        pAstL[choicePos] = [lit]
                    else:
                        pAstL[choicePos].append(lit)
                else:
                    pAstL[choicePos] = lit

            numWithoutParam = sum(1 for oi in oiL if oi.subops[indx].v['param'] is None)
            noneOK = numWithoutParam > 0
            precedence = None if noneOK else oiL[0].subops[indx].v['param'].precedence
            p: Optional[A.AstNode] = None
            curOpCtx = OpCtx(upOpCtx=opCtx.upOpCtx, indx=indx, altOpInfos=oiL, token=opCtx.token)

            has_id_keyword = any(
                oi.subops[indx].v['param'] is not None and oi.subops[indx].v['param'].keyword == "identifier"
                for oi in oiL
            )
            if has_id_keyword:
                tok_opt, toks = getNextNonComment(toks)
                if tok_opt is not None and tok_opt.tT.tType in ('Identifier', 'NewIdentifier'):
                    p = (
                        A.AstNewIdentifier(identifier=tok_opt.tT.text)
                        if tok_opt.tT.tType == 'NewIdentifier'
                        else A.AstIdentifier(identifier=tok_opt.tT.text)
                    )
                    _attach_level(p, tok_opt)
                    p.start_line = tok_opt.location[1]
                    p.start_col = tok_opt.location[2]
                    p.end_line = tok_opt.location[1]
                    p.end_col = tok_opt.location[2] + len(tok_opt.tT.text)
                    p.filename = get_real_path(tok_opt.location[0])
                    oiL = [
                        oi
                        for oi in oiL
                        if oi.subops[indx].v['param'] is not None
                        and oi.subops[indx].v['param'].keyword == "identifier"
                    ]
                else:
                    if tok_opt is not None:
                        toks = prepend(tok_opt, toks)
                    oiL = [
                        oi
                        for oi in oiL
                        if oi.subops[indx].v['param'] is None
                        or oi.subops[indx].v['param'].keyword != "identifier"
                    ]
                    if not oiL and not noneOK:
                        U.die("Expected identifier", *(tok_opt.location if tok_opt else tok.location))

            if p is None and any(oi.subops[indx].v['param'] is not None for oi in oiL):
                p, toks = getExpr(toks=toks, left=None, prio=precedence, opCtx=curOpCtx, noneOK=noneOK)
                if p is not None:
                    oiL = [
                        oi
                        for oi in oiL
                        if oi.subops[indx].v['param'] is not None
                        and (
                            oi.subops[indx].v['param'].keyword is None
                            or astMatchesKeyword(p, oi.subops[indx].v['param'].keyword)
                        )
                    ]
                    if not oiL:
                        U.die("Expected operand matching keyword constraint", *tok.location)
                else:
                    oiL = [oi for oi in oiL if oi.subops[indx].v['param'] is None]

            if p is not None:
                oiL = [oi for oi in oiL if oi.subops[indx].v['param'] is not None]
                sopPs.append(p)
            else:
                oiL = [oi for oi in oiL if oi.subops[indx].v['param'] is None]

            tok, toks = getNextNonComment(toks)
            if tok is None:
                break

        choicePos = oiL[0].subops[indx].v.get('choicePos')
        if choicePos is not None and isinstance(pAstL[choicePos], list):
            pAstL[choicePos] = A.AstTuple(members=tuple(pAstL[choicePos]))

        indx += 1
        if indx == len(oiL[0].subops):
            if tok is not None:
                toks = prepend(tok, toks)
            return oiL[0], pAstL[:oiL[0].paramLen], toks


def reset_compiler_state() -> None:
    L.reset_lexer_state()
    op.reset_operators()
    A.AstNewFreeIdentifier.allFree.clear()


def compiler(toks: Iterator[L.Token]) -> A.AstClosure:
    if not isinstance(toks, TrackingIterator):
        toks = TrackingIterator(toks)
    dummy = L.Token(L.TokTT('', ''), -1, False, ('', 0, 0))
    doMCTcmd('operator "ZeroTuple" ["!!defaultOperand"]', dummy)
    doMCTcmd('operator "None" ["!!SOF"] ["!!EOF"]', dummy)
    doMCTcmd('operator "None" ["!!SOF"] () ["!!EOF"]', dummy)
    e, toks = getExpr(toks=toks, left=None, prio=None, opCtx=None, noneOK=False)
    assert e is not None
    c = A.AstClosure(e)
    c.fixUp(parent=None, closure=None, upChain=())
    return c


def parse_file(file_path: str) -> A.AstClosure:
    reset_compiler_state()
    toks = TrackingIterator(L.lexer(file_path))
    return compiler(toks)


def parse_file_with_tokens(file_path: str) -> Tuple[A.AstClosure, List[L.Token]]:
    reset_compiler_state()
    toks = TrackingIterator(L.lexer(file_path))
    ast = compiler(toks)
    return ast, toks.history


def parse_text(text: str, file_path: str) -> A.AstClosure:
    """Parse an in-memory Wombat4 buffer (resolving relative includes against `file_path`)."""
    reset_compiler_state()
    toks = TrackingIterator(L.lexer_text(text, file_path))
    return compiler(toks)


def parse_text_with_tokens(text: str, file_path: str) -> Tuple[A.AstClosure, List[L.Token]]:
    """Parse an in-memory Wombat4 buffer and also return the full lexed token history."""
    reset_compiler_state()
    toks = TrackingIterator(L.lexer_text(text, file_path))
    ast = compiler(toks)
    return ast, toks.history


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python3 src/compiler.py <file.w>")
        sys.exit(1)
    traced_toks = TrackingIterator(L.lexer(sys.argv[1]))
    try:
        reset_compiler_state()
        traced_toks = TrackingIterator(L.lexer(sys.argv[1]))
        ast = compiler(traced_toks)
        for line in ast.pp(1):
            print(line)
    except Exception as e:
        print("CRASH HISTORY (last 30 tokens):")
        for t in traced_toks.history[-30:]:
            print(f"  {t.location}: {repr(t.tT.text)} (type={t.tT.tType})")
        raise e
