"""The compiler's own Yan sources keep to selfhost/SUBSET.md (R1044, RFC 0082 D3).

uv run python -m tools.selfhost_subset

Each row of the table names run cases that exist, and no source under selfhost/ uses a word that
is out of the subset: shared and interior-mutable types, tasks that outlive their call, and
capabilities other than those of the driver. `unsafe`, `Ptr` and extern blocks stay under `ffi/`.
"""

import re
import sys
from collections.abc import Iterator
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TABLE = ROOT / "selfhost" / "SUBSET.md"

BANNED = re.compile(
    r"\b(Rc|Arc|Weak|Mutex|RwLock|Cell|RefCell|RawCell|Once|Atomic\w*|[Cc]hannel|[Aa]ctor|nondet)\b"
)
FFI_ONLY = re.compile(r"\b(unsafe|Ptr|extern)\b")
USES = re.compile(r"\buses\s+([\w.]+(?:\s*,\s*[\w.]+)*)")
CAPABILITIES = {"none", "alloc", "io", "fs", "env", "proc", "llvm"}


def code(source: str) -> str:
    """`source` with its comments and the text of its strings blanked, `\\(...)` kept."""
    out = []
    # The parentheses open in each interpolation being read, outermost first.
    depth: list[int] = []
    in_string = False
    i = 0
    while i < len(source):
        c, two = source[i], source[i : i + 2]
        width = 1
        if in_string:
            if two == "\\(":
                depth.append(0)
                in_string = False
            in_string = in_string and c != '"'
            width = 2 if c == "\\" else 1
            out.append(re.sub(r"[^\n]", " ", source[i : i + width]))
        elif two == "--":
            end = source.find("\n", i)
            width = (len(source) if end < 0 else end) - i
            out.append(" " * width)
        else:
            if c == '"':
                in_string = True
            elif depth and c == "(":
                depth[-1] += 1
            elif depth and c == ")":
                in_string = depth[-1] == 0
                depth[-1] -= 1
                if in_string:
                    depth.pop()
            out.append(" " if in_string else c)
        i += width
    return "".join(out)


def scan(rel: str, source: str) -> Iterator[str]:
    ffi = "ffi" in Path(rel).parts
    for n, line in enumerate(code(source).splitlines(), 1):
        words = BANNED.findall(line) + ([] if ffi else FFI_ONLY.findall(line))
        for caps in USES.findall(line):
            words += [c for c in re.split(r"\s*,\s*", caps) if c not in CAPABILITIES]
        for w in words:
            yield f"{rel}:{n}: `{w}` is not in selfhost/SUBSET.md"


def rows(table: str) -> Iterator[str]:
    """What is wrong with the rows of `table`."""
    listed = [r.strip("| ").split(" | ") for r in table.splitlines() if r.startswith("| ")]
    for cells in listed[2:]:
        cases = re.findall(r"`([^`]+)`", cells[-1])
        if not cases:
            yield f"selfhost/SUBSET.md: `{cells[0]}` names no run case"
        for case in cases:
            if "/run/" not in case or not (ROOT / case).exists():
                yield f"selfhost/SUBSET.md: {case} is no run case"


def main() -> int:
    errors = list(rows(TABLE.read_text(encoding="utf-8")))
    for f in sorted((ROOT / "selfhost").rglob("*.yn")):
        errors += scan(str(f.relative_to(ROOT)), f.read_text(encoding="utf-8"))
    print("\n".join(errors) or "selfhost: every source is in the subset")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
