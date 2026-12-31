"""The compiler's own Yan sources keep to selfhost/SUBSET.md (R1044, RFC 0082 D3).

uv run python -m tools.selfhost_subset

Each row of the table names run cases that exist, and no source under selfhost/ uses a word that
is out of the subset: shared and interior-mutable types, tasks that outlive their call, and
capabilities other than those of the driver. `unsafe`, `Ptr` and extern blocks stay under `ffi/`.
"""

import re
import sys
from collections.abc import Collection, Iterator
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TABLE = ROOT / "selfhost" / "SUBSET.md"

BANNED = re.compile(
    r"\b(Rc|Arc|Weak|Mutex|RwLock|Cell|RefCell|RawCell|Once|Atomic\w*|[Cc]hannel|[Aa]ctor|nondet)\b"
)
FFI_ONLY = re.compile(r"\b(unsafe|Ptr|extern)\b")
TYPE = re.compile(r"^(?:pub |pkg )?type (\w+)[^=\n]*=(.*)", re.M)
VARIANT = re.compile(r"(?:^|\|)\s*([A-Z]\w*)\(")
USES = re.compile(r"\buses\s+([\w.]+(?:\s*,\s*[\w.]+)*)")
CAPABILITIES = {"none", "alloc", "io", "fs", "env", "proc", "llvm", "c"}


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


def declared(sources: list[str]) -> set[str]:
    """The types and variants that `sources` declare: a package may call its own type `Atomic`."""
    types = [t for s in sources for t in TYPE.findall(code(s))]
    return {name for name, body in types for name in (name, *VARIANT.findall(body))}


def scan(rel: str, source: str, own: Collection[str] = ()) -> Iterator[str]:
    ffi = "ffi" in Path(rel).parts
    for n, line in enumerate(code(source).splitlines(), 1):
        words = BANNED.findall(line) + ([] if ffi else FFI_ONLY.findall(line))
        for caps in USES.findall(line):
            words += [c for c in re.split(r"\s*,\s*", caps) if c not in CAPABILITIES]
        for w in (w for w in words if w not in own):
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
    files = sorted((ROOT / "selfhost").rglob("*.yn"))
    texts = {f: f.read_text(encoding="utf-8") for f in files}
    for f in files:
        own = declared([texts[g] for g in files if g.parent == f.parent])
        errors += scan(str(f.relative_to(ROOT)), texts[f], own)
    print("\n".join(errors) or "selfhost: every source is in the subset")
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
