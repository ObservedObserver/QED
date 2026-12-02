"""Advisory AST checks for rounding in comparisons used by falsify."""

from __future__ import annotations

import ast
from contextlib import contextmanager
from typing import NamedTuple

FLOAT_MATH = set("sqrt sin cos tan exp log log2 log10 pow fabs fsum hypot atan2 asin acos atan".split())
EXACT = {"Fraction", "Rational", "S", "arb", "fmpq"}
FLOAT_FUNCTIONS = {"math." + name for name in FLOAT_MATH} | {"float"}


class _Function(NamedTuple):
    return_kind: str | None


class _DeferredKind:
    """Analyze a binding on first use. A recursive reference has unknown kind."""

    def __init__(self, compute):
        self.compute = compute
        self.result = None

    def get(self):
        if self.compute is not None:
            compute, self.compute = self.compute, None
            self.result = compute()
        return self.result


class _Comparisons(ast.NodeVisitor):
    def __init__(self, quick=False):
        self.quick = quick
        self.types = {}
        self.names = {}
        self.lines = set()
        self.expression_kinds = {}
        self.return_kinds = set()
        self.script_functions = []

    @contextmanager
    def local_scope(self, scope=None):
        outer_types, outer_names = self.types, self.names
        types, names = scope or (outer_types, outer_names)
        self.types, self.names = types.copy(), names.copy()
        try:
            yield
        finally:
            self.types, self.names = outer_types, outer_names

    def visit_Module(self, node):
        if not self.quick:
            self.generic_visit(node)
            # Scripts can contain comparisons in entry points or callbacks.
            for function in self.script_functions:
                function.get()
            return
        for statement in node.body:
            if isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Import, ast.ImportFrom)):
                self.visit(statement)
            elif isinstance(statement, (ast.Assign, ast.AnnAssign)) and statement.value is not None:
                self.defer_assignment(statement)

    def defer_assignment(self, node):
        # A setup assignment uses the names bound at the time of assignment.
        names = {ref.id for ref in ast.walk(node.value) if isinstance(ref, ast.Name)}
        scope = ({name: self.types[name] for name in names if name in self.types},
                 {name: self.names[name] for name in names if name in self.names})

        def compute():
            with self.local_scope(scope):
                self.visit(node.value)
                return self.kind(node.value)

        binding = _DeferredKind(compute)
        targets = node.targets if isinstance(node, ast.Assign) else [node.target]
        for target in targets:
            if isinstance(target, ast.Name):
                self.types[target.id] = binding
                self.names[target.id] = ""

    def visit_FunctionDef(self, node):
        # Functions look up free names when called, including later definitions.
        scope = self.types, self.names

        def compute():
            with self.local_scope(scope):
                self.visit(node.args)
                for decorator in node.decorator_list:
                    self.visit(decorator)
                if node.returns:
                    self.visit(node.returns)
                self.bind_arguments(node.args)
                return self.function_result(node.body)

        function = _DeferredKind(compute)
        self.types[node.name] = function
        self.names[node.name] = ""
        if not self.quick:
            self.script_functions.append(function)

    def bind_arguments(self, args):
        for arg in ast.iter_child_nodes(args):
            if isinstance(arg, ast.arg):
                self.types.pop(arg.arg, None)
                self.names[arg.arg] = ""

    def function_result(self, body):
        outer_returns, self.return_kinds = self.return_kinds, set()
        try:
            for statement in body:
                self.visit(statement)
            if "float" in self.return_kinds:
                return _Function("float")
            if "exact" in self.return_kinds:
                return _Function("exact")
            return _Function(None)
        finally:
            self.return_kinds = outer_returns

    def visit_Return(self, node):
        if node.value is not None:
            self.visit(node.value)
            self.return_kinds.add(self.kind(node.value))

    def visit_Name(self, node):
        if isinstance(node.ctx, ast.Load):
            self.kind(node)

    def visit_Lambda(self, node):
        self.visit(node.args)
        with self.local_scope():
            self.bind_arguments(node.args)
            self.visit(node.body)
            self.expression_kinds[node] = _Function(self.kind(node.body))

    visit_AsyncFunctionDef = visit_FunctionDef

    def visit_ListComp(self, node):
        with self.local_scope():
            for generator in node.generators:
                self.visit(generator.iter)
                for target in ast.walk(generator.target):
                    if isinstance(target, ast.Name):
                        self.types.pop(target.id, None)
                        self.names[target.id] = ""
                if isinstance(generator.target, ast.Name) and isinstance(generator.iter, (ast.List, ast.Tuple, ast.Set)):
                    self.types[generator.target.id] = self.kind(generator.iter)
                for condition in generator.ifs:
                    self.visit(condition)
            if isinstance(node, ast.DictComp):
                self.visit(node.key)
                self.visit(node.value)
                kinds = (self.kind(node.key), self.kind(node.value))
            else:
                self.visit(node.elt)
                kinds = (self.kind(node.elt),)
            self.expression_kinds[node] = "float" if "float" in kinds else None

    visit_SetComp = visit_ListComp
    visit_GeneratorExp = visit_ListComp
    visit_DictComp = visit_ListComp

    def visit_Import(self, node):
        for alias in node.names:
            self.names[alias.asname or alias.name] = alias.name

    def visit_ImportFrom(self, node):
        for alias in node.names:
            if alias.name == "*" and node.module == "math":
                self.names.update({name: "math." + name for name in FLOAT_MATH | {"pi", "e", "tau"}})
            else:
                self.names[alias.asname or alias.name] = f"{node.module}.{alias.name}"

    def name(self, node):
        if isinstance(node, ast.Name):
            return self.names.get(node.id, node.id)
        if isinstance(node, ast.Attribute):
            return self.name(node.value) + "." + node.attr
        return ""

    def kind(self, node):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            return "float"
        name = self.name(node)
        if name in {"math.pi", "math.e", "math.tau"}:
            return "float"
        if isinstance(node, ast.Name):
            value = self.types.get(node.id)
            return value.get() if isinstance(value, _DeferredKind) else value
        if isinstance(node, ast.Compare):
            return None  # The operands are checked separately. The result is a boolean.
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                called = self.kind(node.func)
                if isinstance(called, _Function) and called.return_kind is not None:
                    return called.return_kind
            func = self.name(node.func)
            if func in FLOAT_FUNCTIONS:
                return "float"
            if func.split(".")[-1] in EXACT:
                return "exact"
        if isinstance(node, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp, ast.Lambda)):
            return self.expression_kinds.get(node)
        children = {self.kind(child) for child in ast.iter_child_nodes(node)}
        if "float" in children:
            return "float"
        if isinstance(node, (ast.UnaryOp, ast.BinOp)) and "exact" in children:
            return "exact"
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            return "float"
        return None

    def visit_Assign(self, node):
        self.generic_visit(node)
        kind = self.kind(node.value)
        for target in node.targets:
            if isinstance(target, ast.Name):
                self.types[target.id] = kind

    def visit_AnnAssign(self, node):
        self.generic_visit(node)
        if isinstance(node.target, ast.Name) and node.value is not None:
            self.types[node.target.id] = self.kind(node.value)

    def visit_Call(self, node):
        # forall also accepts claim and where expressions as strings in user scripts.
        if self.name(node.func) in ("forall", "qed_falsify.forall"):
            expressions = list(node.args[1:3])
            expressions.extend(kw.value for kw in node.keywords if kw.arg in ("claim", "where"))
            for expr in expressions:
                if isinstance(expr, ast.Constant) and isinstance(expr.value, str):
                    try:
                        tree = ast.parse(expr.value, mode="eval")
                    except SyntaxError:
                        continue
                    self.visit(ast.increment_lineno(tree, expr.lineno - 1))
        self.generic_visit(node)

    def visit_Compare(self, node):
        self.generic_visit(node)
        left = node.left
        for op, right in zip(node.ops, node.comparators):
            if isinstance(op, (ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
                if "float" in (self.kind(left), self.kind(right)):
                    self.lines.add(node.lineno)
            left = right


def _check_float_soundness(source, *, claims=(), domain_names=()):
    checker = _Comparisons(quick=bool(claims))
    try:
        checker.visit(ast.parse(source))
        with checker.local_scope():
            for name in domain_names:
                checker.types.pop(name, None)
                checker.names[name] = ""
            for expr in filter(None, claims):
                claim = ast.parse(expr, mode="eval").body
                checker.visit(claim)
                if checker.kind(claim) == "float":
                    checker.lines.add(claim.lineno)
    except (SyntaxError, ValueError, RecursionError):
        return []
    if not checker.lines:
        return []
    lines = sorted(checker.lines)
    return [{"code": "floating_point_risk", "lines": lines,
             "message": f"Floating-point arithmetic on lines {', '.join(map(str, lines))}. "
                        "IEEE-754 rounding can hide or invent counterexamples. Prefer fractions.Fraction, "
                        "sympy.Rational, or python-flint (Arb) ball arithmetic."}]
