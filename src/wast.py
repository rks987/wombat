# wast.py -- AST node definitions for Wombat4

import operator
import functools
from typing import List, Tuple, Dict, Optional, Any, Union, Callable


def ppFix(lines: List[str], indent: int) -> List[str]:
    if sum((len(l) - indent) for l in lines) < 60:
        return [' ' * indent + ' '.join(l.strip() for l in lines)]
    return lines


class AstNode:
    parent: Optional['AstNode']
    closure: Optional['AstScope']
    fixed: bool
    upChain: Tuple['AstNode', ...]
    filename: Optional[str]
    start_line: Optional[int]
    start_col: Optional[int]
    end_line: Optional[int]
    end_col: Optional[int]
    level_annot: Optional[Any]
    explicit_parens: bool
    call_kind: Optional[str]  # 'call' (100/101) or None (explicit operator)
    op_token: Optional[Any]
    op_info: Optional[Any]

    def __init__(self, parent: Optional['AstNode'] = None, closure: Optional['AstScope'] = None) -> None:
        self.parent = parent
        self.closure = closure
        self.fixed = False
        self.upChain = ()
        self.filename = None
        self.start_line = None
        self.start_col = None
        self.end_line = None
        self.end_col = None
        self.level_annot = None
        self.explicit_parens = False
        self.call_kind = None
        self.op_token = None
        self.op_info = None

    def _lvl(self) -> str:
        if self.level_annot is None:
            return ""
        return f"↑{self.level_annot}"

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        self.fixed = True
        self.parent = parent
        self.closure = closure
        assert self not in upChain, "Circular reference in upChain"
        self.upChain = upChain

    def gotClRslt(self) -> bool:
        return False

    def __str__(self) -> str:
        raise NotImplementedError("Must be overridden")

    def pp(self, indent: int = 1) -> List[str]:
        return [(' ' * indent) + str(self)]


class AstScope(AstNode):
    """Base for scoped nodes (AstClosure, AstStructureType, AstForeach)."""
    myIds: Dict[str, List[AstNode]]
    extIds: Dict[str, List[AstNode]]

    def __init__(self, parent: Optional['AstNode'] = None, closure: Optional['AstScope'] = None) -> None:
        super().__init__(parent, closure)
        self.myIds = {}
        self.extIds = {}

    def _propagate_ext_ids(self, outer: Optional['AstScope']) -> None:
        if outer is None:
            return
        for id_name in self.extIds:
            if id_name in outer.myIds:
                outer.myIds[id_name].append(self)
            elif id_name in outer.extIds:
                outer.extIds[id_name].append(self)
            else:
                outer.extIds[id_name] = [self]


class AstTuple(AstNode):
    members: Tuple[AstNode, ...]
    is_associative: bool

    def __init__(
        self,
        members: Union[Tuple[AstNode, ...], AstNode],
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
        is_associative: bool = False,
    ) -> None:
        self.members = (members,) if isinstance(members, AstNode) else tuple(members)
        self.is_associative = is_associative
        super().__init__(parent, closure)

    def __str__(self) -> str:
        if not self.members:
            return '()'
        return '(' + ', '.join(str(x) for x in self.members) + ')'

    def gotClRslt(self) -> bool:
        return any(e.gotClRslt() for e in self.members)

    def pp(self, indent: int = 1) -> List[str]:
        if not self.members:
            return [' ' * indent + '()']
        if len(self.members) == 1:
            return ppFix(
                [' ' * indent + '('] + self.members[0].pp(indent + 2) + [' ' * indent + ')'],
                indent,
            )
        mppl = [m.pp(indent + 1) for m in self.members]
        for i in range(len(mppl) - 1):
            mppl[i][-1] += ' ,'
        combined = functools.reduce(operator.add, mppl)
        return ppFix([' ' * indent + '('] + combined + [' ' * indent + ')'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        for x in self.members:
            x.fixUp(self, closure, self.upChain + (self,))


def zeroTuple(*_args: Any) -> AstTuple:
    return AstTuple(members=())


class AstClParam(AstNode):
    def __str__(self) -> str:
        return '$in'


class AstClRslt(AstNode):
    def gotClRslt(self) -> bool:
        return True

    def __str__(self) -> str:
        return '$out'


class AstUnderscoreId(AstNode):
    def __str__(self) -> str:
        return '_'


class AstEqual(AstNode):
    lhs: AstNode
    rhs: AstNode

    def __init__(
        self,
        lhs: AstNode,
        rhs: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.lhs = lhs
        self.rhs = rhs

    def __str__(self) -> str:
        return f'({self.lhs} = {self.rhs})'

    def gotClRslt(self) -> bool:
        return self.lhs.gotClRslt() or self.rhs.gotClRslt()

    def pp(self, indent: int = 1) -> List[str]:
        lhs_pp = self.lhs.pp(indent + 2)
        rhs_pp = self.rhs.pp(indent + 2)
        return ppFix([' ' * indent + '(='] + lhs_pp + rhs_pp + [' ' * indent + ')'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.lhs.fixUp(self, closure, self.upChain + (self,))
        self.rhs.fixUp(self, closure, self.upChain + (self,))


class AstSemicolon(AstNode):
    stmts: Tuple[AstNode, ...]

    def __init__(
        self,
        stmts: Tuple[AstNode, ...],
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        # Flatten nested AstSemicolon nodes (associative)
        flat: List[AstNode] = []
        for s in stmts:
            if isinstance(s, AstSemicolon):
                flat.extend(s.stmts)
            else:
                flat.append(s)
        self.stmts = tuple(flat)

    def __str__(self) -> str:
        return '(; ' + ' ; '.join(str(s) for s in self.stmts) + ')'

    def gotClRslt(self) -> bool:
        return any(s.gotClRslt() for s in self.stmts)

    def pp(self, indent: int = 1) -> List[str]:
        lines = [' ' * indent + '(;']
        for s in self.stmts:
            lines.extend(s.pp(indent + 2))
        lines.append(' ' * indent + ')')
        return lines

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        for s in self.stmts:
            s.fixUp(self, closure, self.upChain + (self,))


class AstSuccessTarget(AstNode):
    """Prefix | operator forcing success targeting up to the next semicolon."""
    expr: AstNode

    def __init__(
        self,
        expr: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.expr = expr

    def __str__(self) -> str:
        return f'(| {self.expr})'

    def gotClRslt(self) -> bool:
        return self.expr.gotClRslt()

    def pp(self, indent: int = 1) -> List[str]:
        return ppFix([' ' * indent + '(|'] + self.expr.pp(indent + 2) + [' ' * indent + ')'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.expr.fixUp(self, closure, self.upChain + (self,))


class AstClosure(AstScope):
    expr: AstNode
    domain: Optional[AstNode]
    arrow: Optional[AstNode]
    codomain: Optional[AstNode]

    def __init__(
        self,
        expr: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
        domain: Optional[AstNode] = None,
        arrow: Optional[AstNode] = None,
        codomain: Optional[AstNode] = None,
        wrap_rslt: bool = False,
    ) -> None:
        super().__init__(parent, closure)
        self.expr = expr
        self.domain = domain
        self.arrow = arrow
        self.codomain = codomain
        if wrap_rslt and not self.expr.gotClRslt():
            self.expr = AstEqual(AstClRslt(), self.expr)

    def __str__(self) -> str:
        lvl = self._lvl()
        if self.domain is not None:
            if self.arrow is not None:
                arrow_base = self.arrow.const.strip('"') if isinstance(self.arrow, AstLiteral) else str(self.arrow).strip()
                arrow_str = f"{arrow_base}{self.arrow._lvl()}" if isinstance(self.arrow, AstLiteral) else arrow_base
                codom_str = str(self.codomain).strip() if self.codomain is not None else ""
                return f'{{{lvl}{self.domain} {arrow_str} {codom_str} : {self.expr}}}'
            return f'{{{lvl}{self.domain} : {self.expr}}}'
        return f'{{{lvl}: {self.expr}}}'

    def pp(self, indent: int = 1) -> List[str]:
        if self.domain is not None:
            if self.arrow is not None:
                arrow_str = self.arrow.const.strip('"') if isinstance(self.arrow, AstLiteral) else str(self.arrow).strip()
                codom_str = str(self.codomain).strip() if self.codomain is not None else ""
                header = f"{self.domain} {arrow_str} {codom_str} :"
            else:
                header = f"{self.domain} :"
            return ppFix([' ' * indent + '{ ' + header] + self.expr.pp(indent + 2) + [' ' * indent + '}'], indent)
        return ppFix([' ' * indent + '{:'] + self.expr.pp(indent + 2) + [' ' * indent + '}'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        if self.domain is not None:
            self.domain.fixUp(self, self, upChain + (self,))
        if self.arrow is not None:
            self.arrow.fixUp(self, self, upChain + (self,))
        if self.codomain is not None:
            self.codomain.fixUp(self, self, upChain + (self,))
        self.expr.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstStructureType(AstScope):
    """Pure structure type: < : body > or < Parent : body >."""
    parent_expr: Optional[AstNode]
    body: AstNode

    def __init__(
        self,
        body: AstNode,
        parent_expr: Optional[AstNode] = None,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.parent_expr = parent_expr
        self.body = body

    def __str__(self) -> str:
        lvl = self._lvl()
        if self.parent_expr is not None:
            return f'<{lvl}{self.parent_expr} : {self.body}>'
        return f'<{lvl}: {self.body}>'

    def pp(self, indent: int = 1) -> List[str]:
        header = f'< {self.parent_expr} :' if self.parent_expr is not None else '< :'
        return ppFix([' ' * indent + header] + self.body.pp(indent + 2) + [' ' * indent + '>'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        if self.parent_expr is not None:
            # Parent expression is evaluated in the enclosing scope
            self.parent_expr.fixUp(self, closure, upChain + (self,))
        self.body.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstStreamGen(AstScope):
    """Stream generator literal: `{' T : ... yield(x) ... }` (pure) or `{~' T : ... }` (action)."""
    elem_type: Optional[AstNode]
    expr: AstNode
    is_action: bool

    def __init__(
        self,
        expr: AstNode,
        elem_type: Optional[AstNode] = None,
        is_action: bool = False,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.elem_type = elem_type
        self.expr = expr
        self.is_action = is_action

    def __str__(self) -> str:
        opener = "{~'" if self.is_action else "{'"
        lvl = self._lvl()
        if self.elem_type is not None:
            return f'{opener}{lvl}{self.elem_type} : {self.expr}}}'
        return f'{opener}{lvl}: {self.expr}}}'

    def pp(self, indent: int = 1) -> List[str]:
        opener = "{~'" if self.is_action else "{'"
        header = f"{opener} {self.elem_type} :" if self.elem_type is not None else f"{opener}:"
        return ppFix([' ' * indent + header] + self.expr.pp(indent + 2) + [' ' * indent + '}'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        if self.elem_type is not None:
            self.elem_type.fixUp(self, closure, upChain + (self,))
        self.expr.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstForLoop(AstScope):
    """Stream / List consumer loop: `for `x in s do body od`."""
    pattern: AstNode
    stream_expr: AstNode
    body: AstNode

    def __init__(
        self,
        pattern: AstNode,
        stream_expr: AstNode,
        body: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.pattern = pattern
        self.stream_expr = stream_expr
        self.body = body

    def __str__(self) -> str:
        return f'for{self._lvl()} {self.pattern} in {self.stream_expr} do {self.body} od'

    def pp(self, indent: int = 1) -> List[str]:
        return ppFix(
            [' ' * indent + f'for {self.pattern} in {self.stream_expr} do']
            + self.body.pp(indent + 2)
            + [' ' * indent + 'od'],
            indent,
        )

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        self.stream_expr.fixUp(self, closure, upChain + (self,))
        self.pattern.fixUp(self, self, upChain + (self,))
        self.body.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstIdListType(AstNode):
    ids: Tuple[AstNode, ...]
    type_expr: AstNode

    def __init__(
        self,
        ids: Tuple[AstNode, ...],
        type_expr: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.ids = ids
        self.type_expr = type_expr

    def __str__(self) -> str:
        return f'({":,".join(str(i) for i in self.ids)} : {self.type_expr})'

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        for i in self.ids:
            i.fixUp(self, closure, self.upChain + (self,))
        self.type_expr.fixUp(self, closure, self.upChain + (self,))


class AstForeach(AstScope):
    bindings: Tuple[AstNode, ...]
    body: AstNode

    def __init__(
        self,
        bindings: Tuple[AstNode, ...],
        body: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.bindings = bindings
        self.body = body

    def __str__(self) -> str:
        b = ', '.join(str(x) for x in self.bindings)
        return f'foreach{self._lvl()} {b} do {self.body} od'

    def pp(self, indent: int = 1) -> List[str]:
        b = ', '.join(str(x) for x in self.bindings)
        return ppFix(
            [' ' * indent + f'foreach {b} do'] + self.body.pp(indent + 2) + [' ' * indent + 'od'],
            indent,
        )

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        for b in self.bindings:
            b.fixUp(self, self, upChain + (self,))
        self.body.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstStreamGen(AstScope):
    """Stream generator literal: `{' T : ... yield(x) ... }` (pure) or `{~' T : ... }` (action)."""
    elem_type: Optional[AstNode]
    expr: AstNode
    is_action: bool

    def __init__(
        self,
        expr: AstNode,
        elem_type: Optional[AstNode] = None,
        is_action: bool = False,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.elem_type = elem_type
        self.expr = expr
        self.is_action = is_action

    def __str__(self) -> str:
        opener = "{~'" if self.is_action else "{'"
        lvl = self._lvl()
        if self.elem_type is not None:
            return f'{opener}{lvl}{self.elem_type} : {self.expr}}}'
        return f'{opener}{lvl}: {self.expr}}}'

    def pp(self, indent: int = 1) -> List[str]:
        opener = "{~'" if self.is_action else "{'"
        header = f"{opener} {self.elem_type} :" if self.elem_type is not None else f"{opener}:"
        return ppFix([' ' * indent + header] + self.expr.pp(indent + 2) + [' ' * indent + '}'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        if self.elem_type is not None:
            self.elem_type.fixUp(self, closure, upChain + (self,))
        self.expr.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstForLoop(AstScope):
    """Stream / List consumer loop: `for `x in s do body od`."""
    pattern: AstNode
    stream_expr: AstNode
    body: AstNode

    def __init__(
        self,
        pattern: AstNode,
        stream_expr: AstNode,
        body: AstNode,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.pattern = pattern
        self.stream_expr = stream_expr
        self.body = body

    def __str__(self) -> str:
        return f'for{self._lvl()} {self.pattern} in {self.stream_expr} do {self.body} od'

    def pp(self, indent: int = 1) -> List[str]:
        return ppFix(
            [' ' * indent + f'for {self.pattern} in {self.stream_expr} do']
            + self.body.pp(indent + 2)
            + [' ' * indent + 'od'],
            indent,
        )

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.myIds = {}
        self.extIds = {}
        self.stream_expr.fixUp(self, closure, upChain + (self,))
        self.pattern.fixUp(self, self, upChain + (self,))
        self.body.fixUp(self, self, upChain + (self,))
        self._propagate_ext_ids(closure)


class AstIdentifier(AstNode):
    identifier: str

    def __init__(
        self,
        identifier: str,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.identifier = identifier

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        if closure is not None:
            id_name = self.identifier
            if id_name in closure.myIds:
                closure.myIds[id_name].append(self)
            elif id_name in closure.extIds:
                closure.extIds[id_name].append(self)
            else:
                closure.extIds[id_name] = [self]

    def __str__(self) -> str:
        return f'{self.identifier}{self._lvl()}'


class AstNewIdentifier(AstIdentifier):
    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        AstNode.fixUp(self, parent, closure, upChain)
        if closure is not None:
            id_name = self.identifier
            if id_name in closure.myIds:
                closure.myIds[id_name].append(self)
            else:
                closure.myIds[id_name] = [self]

    def __str__(self) -> str:
        return f'`{self.identifier}{self._lvl()}'


class AstNewFreeIdentifier(AstIdentifier):
    allFree: List['AstNewFreeIdentifier'] = []

    def __init__(
        self,
        identifier: str,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(identifier, parent, closure)
        AstNewFreeIdentifier.allFree.append(self)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        AstNode.fixUp(self, parent, closure, upChain)
        if closure is not None:
            id_name = self.identifier
            if id_name in closure.myIds:
                closure.myIds[id_name].append(self)
            else:
                closure.myIds[id_name] = [self]

    def __str__(self) -> str:
        return f'``{self.identifier}{self._lvl()}'


class AstCall(AstNode):
    procParam: AstTuple

    def __init__(
        self,
        procParam: AstTuple,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.procParam = procParam

    def __str__(self) -> str:
        return f'CALL{self._lvl()}({self.funct()}, {self.param()})'

    def funct(self) -> AstNode:
        return self.procParam.members[0]

    def param(self) -> AstNode:
        return self.procParam.members[1]

    def pp(self, indent: int = 1) -> List[str]:
        f = self.funct().pp(indent)
        f[-1] += '('
        return ppFix(f + self.param().pp(indent + 2) + [' ' * indent + ')'], indent)

    def fixUp(
        self,
        parent: Optional['AstNode'],
        closure: Optional['AstScope'],
        upChain: Tuple['AstNode', ...],
    ) -> None:
        super().fixUp(parent, closure, upChain)
        self.procParam.fixUp(self, closure, self.upChain + (self,))

    def gotClRslt(self) -> bool:
        return self.procParam.gotClRslt()


class AstLiteral(AstNode):
    """Raw constant literal; types with .fromConstant claim their own constants."""
    const: str
    constType: Optional[str]

    def __init__(
        self,
        const: str,
        constType: Optional[str] = None,
        parent: Optional['AstNode'] = None,
        closure: Optional['AstScope'] = None,
    ) -> None:
        super().__init__(parent, closure)
        self.const = const
        self.constType = constType

    def __str__(self) -> str:
        return self.const


# --- Constructors coordinated with %^operator declarations in wlib/wombat.wh ---

def callOp(operands: Tuple[AstNode, ...]) -> AstCall:
    assert len(operands) == 2
    return AstCall(procParam=AstTuple(members=(operands[0], operands[1])))


def toClosure(operands: Tuple[AstNode, ...]) -> AstClosure:
    if len(operands) == 4:
        return AstClosure(expr=operands[3], domain=operands[0], arrow=operands[1], codomain=operands[2])
    if len(operands) == 2:
        return AstClosure(expr=operands[1], domain=operands[0])
    assert len(operands) == 1
    return AstClosure(expr=operands[0])


def toStructureType(operands: Tuple[AstNode, ...]) -> AstStructureType:
    if len(operands) == 2:
        return AstStructureType(parent_expr=operands[0], body=operands[1])
    assert len(operands) == 1
    return AstStructureType(parent_expr=None, body=operands[0])


def toEqual(operands: Tuple[AstNode, ...]) -> AstEqual:
    assert len(operands) == 2
    return AstEqual(lhs=operands[0], rhs=operands[1])


def toSemicolon(operands: Tuple[AstNode, ...]) -> AstSemicolon:
    if len(operands) == 1 and isinstance(operands[0], AstTuple):
        return AstSemicolon(stmts=operands[0].members)
    return AstSemicolon(stmts=operands)


def toSuccessTarget(operands: Tuple[AstNode, ...]) -> AstSuccessTarget:
    assert len(operands) == 1
    return AstSuccessTarget(expr=operands[0])


def toIdListType(operands: Tuple[AstNode, ...]) -> AstIdListType:
    assert len(operands) == 2
    ids = operands[0].members if isinstance(operands[0], AstTuple) else (operands[0],)
    return AstIdListType(ids=ids, type_expr=operands[1])


def toForeach(operands: Tuple[AstNode, ...]) -> AstForeach:
    assert len(operands) == 2
    bindings = operands[0].members if isinstance(operands[0], AstTuple) else (operands[0],)
    return AstForeach(bindings=bindings, body=operands[1])


def toStreamGen(operands: Tuple[AstNode, ...]) -> AstStreamGen:
    if len(operands) == 2:
        return AstStreamGen(expr=operands[1], elem_type=operands[0], is_action=False)
    assert len(operands) == 1
    return AstStreamGen(expr=operands[0], elem_type=None, is_action=False)


def toActionStreamGen(operands: Tuple[AstNode, ...]) -> AstStreamGen:
    if len(operands) == 2:
        return AstStreamGen(expr=operands[1], elem_type=operands[0], is_action=True)
    assert len(operands) == 1
    return AstStreamGen(expr=operands[0], elem_type=None, is_action=True)


def toForLoop(operands: Tuple[AstNode, ...]) -> AstForLoop:
    assert len(operands) == 3
    return AstForLoop(pattern=operands[0], stream_expr=operands[1], body=operands[2])


AST_OPERATORS: Dict[str, Optional[Callable[[Tuple[AstNode, ...]], AstNode]]] = {
    "None": None,
    "ProcedureCall": callOp,
    "ZeroTuple": lambda _ops: zeroTuple(),
    "UnderscoreId": lambda _ops: AstUnderscoreId(),
    "ClosureArg": lambda _ops: AstClParam(),
    "ClosureResult": lambda _ops: AstClRslt(),
    "Closure": toClosure,
    "StreamGen": toStreamGen,
    "ActionStreamGen": toActionStreamGen,
    "StructureType": toStructureType,
    "Equal": toEqual,
    "Semicolon": toSemicolon,
    "SuccessTarget": toSuccessTarget,
    "IdListType": toIdListType,
    "Foreach": toForeach,
    "ForLoop": toForLoop,
}
