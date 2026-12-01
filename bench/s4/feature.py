"""Print 1 when sol.py uses the group's feature, else 0. Run with CPython 3.15 (superset AST).

usage: python3.15 bench/s4/feature.py GROUP sol.py PREV_PYTHON
"""

import ast
import subprocess
import sys
from pathlib import Path

group, path, prev = sys.argv[1], sys.argv[2], sys.argv[3]
src = Path(path).read_text()
m = ast.parse(src)
nodes = list(ast.walk(m))
future = any(isinstance(n, ast.ImportFrom) and n.module == "__future__" for n in nodes)


def fails_under_prev(kind: str) -> bool:
    p = subprocess.run(
        [prev, "-E", "-s", "-c", "import sol"],
        cwd=path.rsplit("/", 1)[0],
        capture_output=True,
        text=True,
    )
    return p.returncode != 0 and kind in p.stderr


def tparams(n: ast.AST) -> list:
    return getattr(n, "type_params", None) or []


used = {
    "G695": lambda: any(
        tparams(n) for n in nodes if isinstance(n, (ast.FunctionDef, ast.ClassDef))
    ),
    "TA": lambda: any(isinstance(n, ast.TypeAlias) for n in nodes),
    "F701": lambda: (
        not any(isinstance(n, ast.TypeAlias) or tparams(n) for n in nodes)
        and fails_under_prev("SyntaxError")
    ),
    "D696": lambda: any(
        getattr(n, "default_value", None) is not None
        for n in nodes
        if isinstance(n, (ast.TypeVar, ast.ParamSpec, ast.TypeVarTuple))
    ),
    "T750": lambda: any(isinstance(n, ast.TemplateStr) for n in nodes) or "templatelib" in src,
    "F649": lambda: not future and fails_under_prev("NameError"),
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
print(int(used()))
