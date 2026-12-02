"""Regenerate examples/props-front/reader.yn: its property tests, then the selfhost reader.

uv run python -m tools.props_front           # rewrite the copy below the marker
uv run python -m tools.props_front --check   # exit 1 when the copy is stale

A module cannot name another module's items yet, so the property tests of the selfhost Yan Core
reader (#2460) sit in one file with the lexer, parser and printer of selfhost/s0 copied after them,
as the selfhost check scripts concatenate them.
"""

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "examples" / "props-front" / "reader.yn"
SOURCES = ["selfhost/s0/core_lex.yn", "selfhost/s0/core_parse.yn", "selfhost/s0/core_print.yn"]
MARKER = "-- Generated below from selfhost/s0 by tools/props_front.py; do not edit by hand.\n"


def render(current: str, root: Path = ROOT) -> str:
    """`current` up to and including the marker line, then each source in order."""
    head, sep, _ = current.partition(MARKER)
    if not sep:
        raise ValueError(f"{TARGET.relative_to(ROOT)} has no marker line")
    parts = [(root / s).read_text(encoding="utf-8") for s in SOURCES]
    return head + MARKER + "\n" + "".join(p if p.endswith("\n") else p + "\n" for p in parts)


def main(argv: list[str]) -> int:
    current = TARGET.read_text(encoding="utf-8")
    want = render(current)
    if "--check" in argv:
        if want != current:
            print(
                f"{TARGET.relative_to(ROOT)} is stale: run uv run python -m tools.props_front",
                file=sys.stderr,
            )
            return 1
        return 0
    TARGET.write_text(want, encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
