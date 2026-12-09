"""Classify syntax with CPython 3.15, or request a previous-version import check.

Usage: python3.15 feature.py GROUP sol.py
"""

import ast
import sys
from pathlib import Path

group, path = sys.argv[1:]
src = Path(path).read_text()
m = ast.parse(src)
nodes = list(ast.walk(m))
future = any(isinstance(n, ast.ImportFrom) and n.module == "__future__" for n in nodes)


def tparams(n: ast.AST) -> list:
    return getattr(n, "type_params", None) or []


used = {
    "G695": lambda: any(
        tparams(n) for n in nodes if isinstance(n, (ast.FunctionDef, ast.ClassDef))
    ),
    "TA": lambda: any(isinstance(n, ast.TypeAlias) for n in nodes),
    "F701": lambda: (
        "SyntaxError"
        if not any(isinstance(n, ast.TypeAlias) or tparams(n) for n in nodes)
        else False
    ),
    "D696": lambda: any(
        getattr(n, "default_value", None) is not None
        for n in nodes
        if isinstance(n, (ast.TypeVar, ast.ParamSpec, ast.TypeVarTuple))
    ),
    "T750": lambda: any(isinstance(n, ast.TemplateStr) for n in nodes) or "templatelib" in src,
    "F649": lambda: "NameError" if not future else False,
    "L810": lambda: any(
        getattr(n, "is_lazy", 0) for n in nodes if isinstance(n, (ast.Import, ast.ImportFrom))
    ),
    "U798": lambda: any(
        (
            isinstance(n, (ast.ListComp, ast.SetComp, ast.GeneratorExp))
            and isinstance(n.elt, ast.Starred)
        )
        or (isinstance(n, ast.DictComp) and n.value is None)
        for n in nodes
    ),
    "FD814": lambda: any(isinstance(n, ast.Name) and n.id == "frozendict" for n in nodes),
}[group]
result = used()
print(int(result) if isinstance(result, bool) else result)
