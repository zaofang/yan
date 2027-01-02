"""Valgrind sweep (#1583): build every difftest program and example natively and run it under
valgrind. A memory error (any valgrind error but a leak) fails at every exit status. A
definitely-lost block fails only on the exits the native leak gate checks: a panic aborts
without running drops (8.3), so what it still owns is not a leak (#4338). A program that does
not build (a refusal) is skipped. Programs listed in tools/valgrind_allow.toml are expected to
fail (their issue owns the fix); an entry that no longer fails is stale and fails the run.

Nightly only: each program is built and run under valgrind.
"""

import argparse
import os
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from tools import difftest, nativelive

ROOT = difftest.ROOT
ALLOWLIST = ROOT / "tools" / "valgrind_allow.toml"
VALGRIND = ["valgrind", "-q", "--leak-check=full"]
DEFINITE = "Leak_DefinitelyLost"
# `static_str_block` leaks one block per string literal by design, which valgrind reports as
# possibly lost; indirect losses are counted with the definite block that holds them.
OTHER_LEAKS = {"Leak_PossiblyLost", "Leak_IndirectlyLost", "Leak_StillReachable"}


def finding(reports: list[Path], status: int) -> str | None:
    """The first error valgrind's XML reports hold that fails a program exiting with `status`."""
    leak = None
    errors: list[ET.Element] = []
    for xml in reports:
        try:
            errors += ET.parse(xml).getroot().iter("error")
        except ET.ParseError as e:
            return f"exit {status}: unreadable valgrind report {xml.name}: {e}"
    for err in errors:
        kind = err.findtext("kind", "")
        what = err.findtext("what") or err.findtext("xwhat/text") or ""
        if kind == DEFINITE:
            leak = leak or f"exit {status}: {kind}: {what}"
        elif kind not in OTHER_LEAKS:
            return f"exit {status}: {kind}: {what}"
    return leak if status in nativelive.CHECKED_EXITS else None


def clean(yan: Path, program: str, flags: list[str], tmp: Path) -> str | None:
    """None when `program` runs clean or does not build, else the error that fails it."""
    exe = tmp / program.replace("/", "_")
    build = subprocess.run(
        [str(yan), "build", *flags, str(ROOT / program), "-o", str(exe)],
        capture_output=True,
        timeout=difftest.TIMEOUT,
        cwd=ROOT,
    )
    if build.returncode != 0:
        return None
    # One report per process: `%p` keeps a forked child from writing into its parent's file.
    xml = tmp / (exe.name + ".%p.xml")
    try:
        out = subprocess.run(
            [*VALGRIND, "--xml=yes", f"--xml-file={xml}", str(exe)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=difftest.TIMEOUT,
            cwd=ROOT,
            # A program that nobody asks for a report leaves its memory to the system (RFC 0274).
            env={**os.environ, "YAN_REPORT_LIVE": "1"},
        )
    except subprocess.TimeoutExpired:
        return "timeout"
    finally:
        exe.unlink()
    reports = sorted(tmp.glob(exe.name + ".[0-9]*.xml"))
    what = (
        finding(reports, out.returncode)
        if reports
        else f"exit {out.returncode}: no valgrind report"
    )
    for r in reports:
        r.unlink()
    return what[:160] if what else None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--yan", type=Path, default=ROOT / "target" / "release" / "yan")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--allowlist", type=Path, default=ALLOWLIST)
    ap.add_argument("--only", help="substring filter on program paths")
    ap.add_argument("--report-only", action="store_true", help="always exit 0")
    args = ap.parse_args(argv)

    progs = [(p, f) for p, f in nativelive.programs() if args.only is None or args.only in p]
    allow = nativelive.load_allowlist(args.allowlist)

    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(args.jobs) as pool:
        found = list(pool.map(lambda pf: clean(args.yan, pf[0], pf[1], Path(d)), progs))
    hits = {p: what for (p, _), what in zip(progs, found, strict=True) if what}

    unexplained = {p: w for p, w in hits.items() if p not in allow}
    stale = sorted(p for p in allow if p not in hits and (args.only is None or args.only in p))
    for p, w in sorted(unexplained.items()):
        print(f"VALGRIND {p}: {w}")
    for p in stale:
        print(f"STALE allowlist entry {p} ({allow[p]})")
    print(
        f"valgrind: {len(progs)} programs: {len(unexplained)} failing, "
        f"{len(hits) - len(unexplained)} allowlisted, {len(stale)} stale"
    )
    return 0 if args.report_only or not (unexplained or stale) else 1


if __name__ == "__main__":
    sys.exit(main())
