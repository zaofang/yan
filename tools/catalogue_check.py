"""Diagnostic codes used in crates must match the section 25 catalogue (RFC 0082 D5, #1510).

uv run python -m tools.catalogue_check

Fails on a code written in crate source and absent from the catalogue, or listed in the catalogue
and absent from crate source. A catalogued code may be absent when spec/code-map.toml marks it
unimplemented with its gap issue (and `expires`, checked by tools/rows.py), or when
conformance/catalogue.toml marks it retired or reserved; a retired or reserved code must not be
used. Test modules (`#[cfg(test)] mod`) are not crate source: their fixture codes are not checked.
"""

import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CATALOGUE = ROOT / "spec" / "25-diagnostics-catalogue.md"
CODE_MAP = ROOT / "spec" / "code-map.toml"
CONFORM_CATALOGUE = ROOT / "conformance" / "catalogue.toml"
CODE = r"[EWHVPIN]\d{2,3}"
TEST_MODULE = re.compile(r"^#\[cfg\(test\)\]\s*\n(?:#\[.*\]\s*\n)*mod \w+ \{", re.M)
# A string, raw string or char literal, whose braces do not count.
LITERAL = re.compile(r'r(#*)".*?"\1|"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])\'', re.S)


def expand(a: str, b: str) -> set[str]:
    width = len(a) - 1
    return {f"{a[0]}{n:0{width}d}" for n in range(int(a[1:]), int(b[1:]) + 1)}


def catalogued(text: str) -> tuple[set[str], set[str]]:
    """(codes with their own row, codes covered by a range row)"""
    rows = set(re.findall(rf"^\| ({CODE}) \|", text, re.M))
    ranges: set[str] = set()
    for a, b in re.findall(rf"^\| ({CODE}) to ({CODE}) \|", text, re.M):
        ranges |= expand(a, b)
    return rows, ranges


def non_test(text: str) -> str:
    """The source with each inline test module (`#[cfg(test)] mod name { ... }`) cut out."""
    out, pos = [], 0
    for m in TEST_MODULE.finditer(text):
        if m.start() < pos:
            continue
        out.append(text[pos : m.start()])
        depth, i = 1, m.end()
        while depth and i < len(text):
            lit = LITERAL.match(text, i)
            if lit and text[i] in "r\"'":
                i = lit.end()
                continue
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            i += 1
        pos = i
    return "".join(out) + text[pos:]


def used(root: Path) -> set[str]:
    files = subprocess.check_output(
        ["git", "ls-files", "crates/**.rs"], cwd=root, text=True
    ).split()
    out: set[str] = set()
    for f in files:
        if "selftest" in f or "/tests/" in f:
            continue
        out |= set(re.findall(rf'"({CODE})"', non_test((root / f).read_text(encoding="utf-8"))))
    return out


def absent_ok() -> tuple[set[str], set[str]]:
    """(codes marked unimplemented in the code map, codes retired or reserved)"""
    mapped = tomllib.loads(CODE_MAP.read_text(encoding="utf-8"))["codes"]
    status = tomllib.loads(CONFORM_CATALOGUE.read_text(encoding="utf-8"))["codes"]
    unimplemented = {c for c, e in mapped.items() if isinstance(e, dict)}
    inactive = {c for c, v in status.items() if v["status"] in ("retired", "reserved")}
    return unimplemented, inactive


def check(
    rows: set[str], ranges: set[str], in_code: set[str], unimplemented: set[str], inactive: set[str]
) -> list[str]:
    errors = [
        f"{c}: used in crates, missing from the catalogue" for c in sorted(in_code - rows - ranges)
    ]
    errors += [
        f"{c}: in the catalogue, not used in crates, and not unimplemented in spec/code-map.toml"
        for c in sorted(rows - in_code - unimplemented - inactive)
    ]
    errors += [f"{c}: retired or reserved, but used in crates" for c in sorted(inactive & in_code)]
    return errors


def message_codes() -> set[str]:
    table = tomllib.loads((ROOT / "crates/yan-diag/messages.toml").read_text(encoding="utf-8"))
    return {c for k in table if re.fullmatch(CODE, c := k.split(".")[0])}


def main() -> int:
    rows, ranges = catalogued(CATALOGUE.read_text(encoding="utf-8"))
    missing = sorted(message_codes() - rows - ranges)
    if missing:
        print(
            "\n".join(f"{c}: has a message template, missing from the catalogue" for c in missing)
        )
        return 1
    errors = check(rows, ranges, used(ROOT), *absent_ok())
    print("\n".join(errors))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
