"""Change-row registry: check spec/rows.toml, print free row numbers, render Appendix A.1.

rows.py check            fail on a row allocated twice, a cited row that is not registered,
                         a stale Appendix A.1, an A.1 section that does not exist, a code
                         listed twice in section 25, a code cited in spec/ but missing from
                         section 25, two RFCs with one number, or a study cited in spec/ or
                         rfcs/ that docs/research/README.md does not list
                         a row above R1009 with no conformance case and no entry in
                         tools/case_with_row_allow.toml (an entry whose row has a case is stale)
                         and the code map (spec/code-map.toml) disagreeing with section 25, the
                         conformance catalogue, rows.toml or the crate files it names
rows.py next [N]         print the next N free row numbers (default 1)
rows.py next-code FAM    print the next free diagnostic code in a family, e.g. E3 or W8
rows.py render           rewrite Appendix A.1 from spec/rows.toml
rows.py renumber --base REF [--check]
                         when REF already allocates one of this branch's new rows (rows the
                         merge-base does not allocate), move all of them above REF's top in
                         order, rewriting rows.toml, spec/ and SPEC_QUESTIONS.md, then render;
                         --check only reports (exit 1 on a collision). Run it before merging
                         main into the branch: after the merge old and new citations of one
                         number cannot be told apart. New conformance cases of this branch (a
                         paired PR, see tools/guard.py) are rewritten too and the manifest is
                         regenerated.
"""

import argparse
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))  # CI runs this file as a script, where `tools` is not importable

from tools import conform, expiry  # noqa: E402

SPEC = ROOT / "spec"
REGISTRY = SPEC / "rows.toml"
EXEMPTIONS = SPEC / "row-exemptions.toml"
APPENDIX = SPEC / "appendix-a.md"
CATALOGUE = SPEC / "25-diagnostics-catalogue.md"
CODE_MAP = SPEC / "code-map.toml"
CONFORM_CATALOGUE = ROOT / "conformance" / "catalogue.toml"
CASE_ALLOW = ROOT / "tools" / "case_with_row_allow.toml"
RFCS = ROOT / "rfcs"
RESEARCH = ROOT / "docs" / "research" / "README.md"
BEGIN = "<!-- rows: generated from spec/rows.toml by tools/rows.py render; do not edit -->"
END = "<!-- /rows -->"
# Last row allocated when the spec freeze ended (CASE WITH ROW, #1025); rows above it need a case.
FREEZE_EXIT_TOP = 1009
ID = re.compile(r"\b((?:R|SQ)\d+)(?:\s+to\s+((?:R|SQ)\d+))?\b")
CITED_ROW = re.compile(r"\bR(\d+)\b")
ROWS_HEADER = re.compile(r"^(?:#|--) rows:(.*)$", re.M)
CODE_CELL = re.compile(r"^\| ([A-Z]\d{2,3}) \|", re.M)
CODE_LIST_CELL = re.compile(r"^\| ([A-Z]\d{2,3}(?:, [A-Z]\d{2,3})*) \|", re.M)
CITED_CODE = re.compile(r"\b[EWHVP]\d{3}\b")
HEADING = re.compile(r"^#{2,4} (?:Appendix )?(\d+(?:\.\d+)*|[A-Z]\.\d+)[. ]", re.M)
SECTION_REF = re.compile(r"\b\d+(?:\.\d+)*\b")
ARTIFACT = re.compile(r"https://claude\.ai/artifact/[A-Za-z0-9]+")
RFC_FILE = re.compile(r"^(\d{4})-.+\.md$")

type Entry = dict[str, Any]


def expand(label: str) -> list[str]:
    ids = []
    for first, last in ID.findall(label):
        prefix = first.rstrip("0123456789")
        lo = int(first[len(prefix) :])
        hi = int(last[len(prefix) :]) if last else lo
        ids += [f"{prefix}{n}" for n in range(lo, hi + 1)]
    return ids


def load() -> list[Entry]:
    entries: list[Entry] = tomllib.loads(REGISTRY.read_text())["entry"]
    return entries


def exemptions() -> list[Entry]:
    exempt: list[Entry] = tomllib.loads(EXEMPTIONS.read_text())["row"]
    return exempt


def exempt_rows() -> set[str]:
    return {rid for e in exemptions() for rid in expand(e["rows"])}


def exemption_errors(owner: dict[str, int]) -> list[str]:
    errors = []
    seen: set[str] = set()
    for e in exemptions():
        ids = expand(e["rows"])
        errors += [
            f"row-exemptions.toml: {rid} is not allocated" for rid in ids if rid not in owner
        ]
        errors += [f"row-exemptions.toml: {rid} listed twice" for rid in ids if rid in seen]
        seen.update(ids)
        if e["kind"] not in ("exempt", "merge"):
            errors.append(f"row-exemptions.toml: bad kind {e['kind']} for {e['rows']}")
        if (e["kind"] == "merge") != ("into" in e):
            errors.append(
                f"row-exemptions.toml: {e['rows']} needs `into` exactly when kind is merge"
            )
    targets = {e["into"] for e in exemptions() if "into" in e}
    errors += [
        f"row-exemptions.toml: merge target {t} is missing or exempt itself"
        for t in sorted(targets)
        if t not in owner or t in seen
    ]
    return errors


def allocations(entries: list[Entry]) -> tuple[dict[str, int], list[str]]:
    owner: dict[str, int] = {}
    errors = []
    for i, e in enumerate(entries):
        also = set(e.get("also", []))
        for rid in expand(e["rows"]):
            if rid in also:
                continue
            if rid in owner:
                errors.append(f"{rid} allocated by entries {owner[rid]} and {i} ({e['rows']})")
            owner[rid] = i
    for i, e in enumerate(entries):
        for rid in e.get("also", []):
            if rid not in owner:
                errors.append(
                    f"entry {i} ({e['rows']}) lists {rid} in also, but no entry allocates it"
                )
    return owner, errors


def render(entries: list[Entry]) -> str:
    lines = [BEGIN, "", "| Rows | Topic | Sections |", "| --- | --- | --- |"]
    lines += [f"| {e['rows']} | {e['topic']} | {e['sections']} |" for e in entries]
    return "\n".join(lines + ["", END])


def block(text: str) -> str:
    start, end = text.index(BEGIN), text.index(END) + len(END)
    return text[start:end]


def cited_rows() -> dict[str, set[str]]:
    cited: dict[str, set[str]] = {}

    def add(path: Path, rows: list[str]) -> None:
        for r in rows:
            cited.setdefault(r, set()).add(str(path.relative_to(ROOT)))

    for path in SPEC.glob("*.md"):
        add(path, [f"R{n}" for n in CITED_ROW.findall(path.read_text())])
    add(
        ROOT / "SPEC_QUESTIONS.md",
        [f"R{n}" for n in CITED_ROW.findall((ROOT / "SPEC_QUESTIONS.md").read_text())],
    )
    for path in (ROOT / "conformance").rglob("*"):
        if path.is_file() and path.suffix in {".yag", ".yn", ".yir"}:
            for header in ROWS_HEADER.findall(path.read_text(errors="replace")):
                add(path, [r for r in expand(header) if r.startswith("R")])
    return cited


def missing_sections(entries: list[Entry]) -> list[str]:
    headings = {h for path in SPEC.glob("*.md") for h in HEADING.findall(path.read_text())}
    errors = []
    for e in entries:
        refs = SECTION_REF.findall(re.sub(r"\(.*?\)", "", e["sections"]))
        errors += [f"{e['rows']}: section {s} does not exist" for s in refs if s not in headings]
    return errors


def duplicate_rfcs() -> list[str]:
    numbers = [m[1] for p in RFCS.glob("*.md") if (m := RFC_FILE.match(p.name))]
    return [
        f"RFC {n} used by more than one file" for n in sorted(set(numbers)) if numbers.count(n) > 1
    ]


def unindexed_studies() -> list[str]:
    indexed = set(ARTIFACT.findall(RESEARCH.read_text()))
    errors = []
    for path in [*SPEC.glob("*.md"), *RFCS.glob("*.md")]:
        for url in sorted(set(ARTIFACT.findall(path.read_text())) - indexed):
            errors.append(
                f"{url} cited in {path.relative_to(ROOT)} but not in {RESEARCH.relative_to(ROOT)}"
            )
    return errors


def uncatalogued_codes() -> list[str]:
    listed = {c for cell in CODE_LIST_CELL.findall(CATALOGUE.read_text()) for c in cell.split(", ")}
    errors = []
    # Appendix A records history, including codes later moved or retired (R379).
    for path in sorted(p for p in SPEC.glob("*.md") if p != APPENDIX):
        for code in sorted(set(CITED_CODE.findall(path.read_text())) - listed):
            errors.append(f"{code} cited in {path.relative_to(ROOT)} but not listed in section 25")
    return errors


def code_map_errors() -> list[str]:
    section = {
        c for cell in CODE_LIST_CELL.findall(CATALOGUE.read_text()) for c in cell.split(", ")
    }
    catalogue = tomllib.loads(CONFORM_CATALOGUE.read_text())["codes"]
    mapped: dict[str, Any] = tomllib.loads(CODE_MAP.read_text())["codes"]
    inactive = {c for c, v in catalogue.items() if v["status"] in ("retired", "reserved")}
    known = section | set(catalogue)
    errors = [
        f"{c} has no entry in spec/code-map.toml" for c in sorted(known - inactive - set(mapped))
    ]
    errors += [
        f"{c} is in spec/code-map.toml but in neither section 25 nor the catalogue"
        for c in sorted(set(mapped) - known)
    ]
    errors += [
        f"{c} is {catalogue[c]['status']} in the catalogue but has a code-map entry"
        for c in sorted(inactive & set(mapped))
    ]
    registry = {c for e in load() for c in CITED_CODE.findall(str(e))}
    errors += [
        f"{c} cited in spec/rows.toml but not a known code" for c in sorted(registry - known)
    ]
    for code, entry in sorted(mapped.items()):
        if isinstance(entry, str):
            path = ROOT / entry
            if not path.is_file():
                errors.append(f"{code} maps to {entry}, which does not exist")
            elif not re.search(rf"\b{code}\b", path.read_text()):
                errors.append(f"{code} maps to {entry}, which does not mention it")
        elif not re.fullmatch(r"#\d+", str(entry.get("unimplemented", ""))):
            errors.append(f'{code} needs a file path or unimplemented = "#<gap issue>"')
        else:
            errors += expiry.errors([{"code": code, **entry}], "spec/code-map.toml", "code")
    unimplemented = {c for c, e in mapped.items() if isinstance(e, dict)}
    for path in sorted((ROOT / "crates").rglob("*.rs")):
        for code in sorted(unimplemented & set(CITED_CODE.findall(path.read_text()))):
            errors.append(
                f"{code} is marked unimplemented but {path.relative_to(ROOT)} mentions it"
            )
    return errors


def case_with_row_errors(owner: dict[str, int]) -> list[str]:
    cased = {
        r for c in conform.discover(ROOT / "conformance") for label in c.rows for r in expand(label)
    }
    allowed: dict[str, str] = {}
    listed = tomllib.loads(CASE_ALLOW.read_text()).get("row", [])
    expiry_errors = expiry.errors(listed, "case_with_row_allow.toml", "rows")
    for e in listed:
        for rid in expand(e["rows"]):
            allowed[rid] = e["issue"]
    errors = [
        f"{rid} has no conformance case (CASE WITH ROW): add one or list it in "
        "tools/case_with_row_allow.toml with an issue"
        for rid in sorted((r for r in owner if r.startswith("R")), key=lambda r: int(r[1:]))
        if int(rid[1:]) > FREEZE_EXIT_TOP
        and rid not in cased
        and rid not in allowed
        and rid not in exempt_rows()
    ]
    errors += [
        f"case_with_row_allow.toml: {rid} ({issue}) now has a case or is not allocated: remove it"
        for rid, issue in sorted(allowed.items())
        if rid in cased or rid not in owner
    ]
    return errors + expiry_errors


def check() -> list[str]:
    entries = load()
    owner, errors = allocations(entries)
    errors += exemption_errors(owner)
    errors += case_with_row_errors(owner)
    if block(APPENDIX.read_text()) != render(entries):
        errors.append("Appendix A.1 is stale: run tools/rows.py render")
    for rid, paths in sorted(cited_rows().items()):
        if rid not in owner:
            errors.append(f"{rid} cited in {', '.join(sorted(paths))} but not in spec/rows.toml")
    codes = CODE_CELL.findall(CATALOGUE.read_text())
    errors += [
        f"diagnostic code {c} listed twice in section 25"
        for c in sorted(set(codes))
        if codes.count(c) > 1
    ]
    return (
        errors
        + uncatalogued_codes()
        + code_map_errors()
        + missing_sections(entries)
        + duplicate_rfcs()
        + unindexed_studies()
    )


def base_entries(ref: str) -> list[Entry]:
    text = subprocess.run(
        ["git", "show", f"{ref}:spec/rows.toml"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout
    entries: list[Entry] = tomllib.loads(text)["entry"]
    return entries


def row_numbers(entries: list[Entry]) -> list[int]:
    return [int(r[1:]) for e in entries for r in expand(e["rows"]) if r.startswith("R")]


def added_rows(ref: str) -> set[str]:
    """Rows this branch allocates that REF does not."""
    base_owner, _ = allocations(base_entries(ref))
    owner, _ = allocations(load())
    return {r for r in owner if r.startswith("R") and r not in base_owner}


def merge_base_entries(ref: str) -> list[Entry]:
    """Entries at the merge-base: main entries merged in earlier, before main edited them."""
    sha = subprocess.run(
        ["git", "merge-base", ref, "HEAD"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.strip()
    return base_entries(sha)


def renumbering(base: list[Entry], head: list[Entry], ancestor: list[Entry]) -> dict[str, str]:
    """Old to new ids for this branch's rows when any of them shares a number with base.

    The branch's rows are the head rows the merge-base ancestor does not allocate: a row
    merged in from main stays main's even after main or the branch rewords its entry. When
    one collides, all of them move above base's top in their order.
    """
    base_owner, _ = allocations(base)
    ancestor_owner, _ = allocations(ancestor)
    head_owner, _ = allocations(head)
    head_rows = [r for r in head_owner if r.startswith("R")]
    own = sorted((r for r in head_rows if r not in ancestor_owner), key=lambda r: int(r[1:]))
    if not any(r in base_owner for r in own):
        return {}
    kept = [int(r[1:]) for r in head_rows if r not in own]
    top = max(row_numbers(base) + kept)
    return {r: f"R{top + k}" for k, r in enumerate(own, 1)}


def new_case_files(base: str) -> list[Path]:
    """Conformance files this branch adds: a paired PR owns their row citations."""
    out = subprocess.run(
        ["git", "diff", "--diff-filter=A", "--name-only", "--no-renames", f"{base}...HEAD"],
        cwd=ROOT,
        check=True,
        capture_output=True,
        text=True,
    ).stdout.split()
    return [
        ROOT / p for p in out if p.startswith("conformance/") and p != "conformance/manifest.json"
    ]


def rewrite_target(path: Path) -> Path:
    """Refuse rewrite destinations with a symlink at or below the checkout root."""
    relative = path.relative_to(ROOT)
    if ".." in relative.parts:
        raise ValueError(f"rewrite target is outside the checkout: {path}")
    current = ROOT
    for part in relative.parts:
        current /= part
        if current.is_symlink():
            raise ValueError(f"symlink in row rewrite target: {current}")
    return path


def apply_renumbering(mapping: dict[str, str], base: str) -> None:
    def sub(m: re.Match[str]) -> str:
        return mapping.get(m.group(0), m.group(0))

    pattern = re.compile(r"\bR\d+\b")
    cases = new_case_files(base)
    changes: dict[Path, str] = {}
    rewrite_target(APPENDIX)
    touched = False
    for path in [REGISTRY, ROOT / "SPEC_QUESTIONS.md", *SPEC.glob("*.md"), *cases]:
        try:
            text = rewrite_target(path).read_text()
        except UnicodeDecodeError:
            # A binary fixture in a new case, such as an archive, cites no row.
            if path in cases:
                continue
            raise
        new = pattern.sub(sub, text)
        if new != text:
            changes[path] = new
            touched = touched or path in cases
    root = ROOT / "conformance"
    if touched:
        rewrite_target(root / "manifest.json")
        # Read every case before writing anything, so a case the manifest cannot be built from
        # fails here and leaves the branch as it was.
        conform.discover(root)
    for path, new in changes.items():
        rewrite_target(path).write_text(new)
    if touched:
        out = json.dumps(conform.manifest(conform.discover(root), root), indent=1) + "\n"
        rewrite_target(root / "manifest.json").write_text(out)
    stale = {p for rid, paths in cited_rows().items() if rid in mapping for p in paths}
    for p in sorted(p for p in stale if p.startswith("conformance/")):
        print(f"conformance case not in this branch cites a moved row: {p}", file=sys.stderr)


def next_free(count: int) -> list[str]:
    owner, _ = allocations(load())
    top = max(int(r[1:]) for r in owner if r.startswith("R"))
    return [f"R{top + k}" for k in range(1, count + 1)]


def next_code(family: str) -> str:
    taken = [c for c in CODE_CELL.findall(CATALOGUE.read_text()) if c.startswith(family)]
    width = 3 - len(family) + 1
    top = max((int(c[len(family) :]) for c in taken), default=-1)
    return f"{family}{top + 1:0{width}d}"


def render_appendix() -> None:
    text = rewrite_target(APPENDIX).read_text()
    rewrite_target(APPENDIX).write_text(text.replace(block(text), render(load())))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("check")
    nxt = sub.add_parser("next")
    nxt.add_argument("count", nargs="?", type=int, default=1)
    code = sub.add_parser("next-code")
    code.add_argument("family")
    sub.add_parser("render")
    ren = sub.add_parser("renumber")
    ren.add_argument("--base", required=True)
    ren.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    match args.cmd:
        case "check":
            errors = check()
            for e in errors:
                print(e, file=sys.stderr)
            return 1 if errors else 0
        case "next":
            print(" ".join(next_free(args.count)))
        case "next-code":
            print(next_code(args.family))
        case "renumber":
            mapping = renumbering(base_entries(args.base), load(), merge_base_entries(args.base))
            for old, new in mapping.items():
                print(f"{old} -> {new}")
            if mapping and args.check:
                return 1
            if mapping:
                apply_renumbering(mapping, args.base)
                render_appendix()
        case "render":
            render_appendix()
    return 0


if __name__ == "__main__":
    sys.exit(main())
