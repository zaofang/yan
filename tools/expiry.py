"""Expiry dates on exception lists (DL5, #4117).

uv run python -m tools.expiry [--today YYYY-MM-DD]

Every entry of an exception list in LISTS carries `expires = "YYYY-MM-DD"`: the date by which its
issue should have removed it, the due date of that issue's milestone when the entry was added. The
field is required on every entry, so a new entry without it fails its list's own check; each
reader calls `errors` where it reads the TOML, and a missing or malformed date is refused there.

An entry past its date is overdue. Overdue entries are listed in the weekly progress report
(`tools.report`) with their issue and fail nothing, so a passed date never blocks unrelated work.

With no arguments this validates every list (exit 1 on a missing or malformed `expires`) and
prints the overdue entries (which never change the exit status).
"""

import argparse
import re
import sys
import tomllib
from dataclasses import dataclass
from datetime import date
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
DATE = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}")


@dataclass(frozen=True)
class ExceptionList:
    path: str  # relative to the repo root
    table: str  # the array of tables holding the entries
    key: str  # the field that names an entry
    reader: str  # the check that reads the list
    issue_field: str = "issue"  # the field that names the entry's issue
    mapped: bool = False  # `table` maps each entry's name to it; only table values are entries


LISTS = (
    ExceptionList("tools/conform_xfail.toml", "fail", "case", "tools/conform.py"),
    ExceptionList("tools/difftest_allow.toml", "allow", "program", "tools/difftest.py"),
    ExceptionList("tools/nativelive_allow.toml", "allow", "program", "tools/nativelive.py"),
    ExceptionList("tools/ubsweep_allow.toml", "allow", "program", "tools/ubsweep.py"),
    ExceptionList("tools/mirsweep_allow.toml", "allow", "program", "tools/mirsweep.py"),
    ExceptionList("tools/valgrind_allow.toml", "allow", "program", "tools/valgrind_sweep.py"),
    ExceptionList("tools/ownergrid_allow.toml", "allow", "program", "tools/ownergrid.py"),
    ExceptionList("tools/case_with_row_allow.toml", "row", "rows", "tools/rows.py"),
    ExceptionList(
        "tools/loans_diff_allow.toml", "case", "program", "crates/yan-elab/tests/loans_diff.rs"
    ),
    ExceptionList("formal/drt_allow.toml", "allow", "case", "formal/drt.py"),
    ExceptionList("formal/premise_allow.toml", "allow", "program", "formal/drt.py"),
    ExceptionList(
        "spec/code-map.toml", "codes", "code", "tools/rows.py", "unimplemented", mapped=True
    ),
)


@dataclass(frozen=True)
class Overdue:
    path: str
    entry: str
    issue: str
    expires: date


def parse(value: object) -> date | None:
    """The date of a well-formed `expires` value, else None. Only a quoted "YYYY-MM-DD" is
    well formed: a bare TOML date, another layout or an impossible day is not."""
    if not isinstance(value, str) or not DATE.fullmatch(value):
        return None
    try:
        return date.fromisoformat(value)
    except ValueError:
        return None


def errors(entries: list[dict[str, Any]], tool: str, key: str) -> list[str]:
    """One message per entry whose `expires` is missing or malformed."""
    out = []
    for e in entries:
        if "expires" not in e:
            out.append(
                f'{tool}: entry {e.get(key)} needs expires = "YYYY-MM-DD", '
                "the due date of its issue's milestone"
            )
        elif parse(e["expires"]) is None:
            out.append(
                f'{tool}: entry {e.get(key)} has expires = {e["expires"]!r}; write "YYYY-MM-DD"'
            )
    return out


def entries(lst: ExceptionList, root: Path = ROOT) -> list[dict[str, Any]]:
    path = root / lst.path
    if not path.exists():
        return []
    table = tomllib.loads(path.read_text(encoding="utf-8")).get(lst.table, [])
    if lst.mapped:
        return [{lst.key: k, **v} for k, v in table.items() if isinstance(v, dict)]
    found: list[dict[str, Any]] = table
    return found


def label(lst: ExceptionList, e: dict[str, Any]) -> str:
    extra = e.get("executor") or e.get("backend")
    return f"{e.get(lst.key)} [{extra}]" if extra else str(e.get(lst.key))


def issue(e: dict[str, Any], field: str = "issue") -> str:
    value = e.get(field, "")
    return f"#{value}" if isinstance(value, int) else str(value)


def check(root: Path = ROOT, lists: tuple[ExceptionList, ...] = LISTS) -> list[str]:
    return [m for lst in lists for m in errors(entries(lst, root), lst.path, lst.key)]


def overdue(
    today: date, root: Path = ROOT, lists: tuple[ExceptionList, ...] = LISTS
) -> list[Overdue]:
    """Entries whose `expires` is before `today`. A list with a missing or malformed date is
    refused here too, so the report never drops an entry silently."""
    bad = check(root, lists)
    if bad:
        sys.exit("\n".join(bad))
    found = []
    for lst in lists:
        for e in entries(lst, root):
            d = parse(e["expires"])
            assert d is not None  # check() refused every malformed date above
            if d < today:
                found.append(Overdue(lst.path, label(lst, e), issue(e, lst.issue_field), d))
    return sorted(found, key=lambda o: (o.expires, o.path, o.entry))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--today", type=date.fromisoformat, default=date.today())
    args = ap.parse_args(argv)
    bad = check()
    for m in bad:
        print(m, file=sys.stderr)
    if bad:
        return 1
    late = overdue(args.today)
    for o in late:
        print(f"OVERDUE {o.path}: {o.entry} ({o.issue}) expired {o.expires.isoformat()}")
    print(f"expiry: {len(LISTS)} lists, {len(late)} overdue entries on {args.today.isoformat()}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
