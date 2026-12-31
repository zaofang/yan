"""Differential harness (DL5): run every conformance run case, bench program, example and
differential program on each backend and compare stdout, exit status and stderr diagnostics
against the interpreter, the oracle.

Differential programs (`examples/difftest/`) cover what no conformance case prints yet; agents
add one with each interpreter/native divergence they fix, since the cases are the lead's (DL4).
A program that needs an `ffi` module (`core.ptr`, A9) lives in `examples/difftest/ffi/`.

Backends are the values of `yan run --backend`; `vm` joins automatically once the CLI lists it.
A mismatch is unexplained unless tools/difftest_allow.toml lists the program and backend with an
issue link. An allowlist entry that no longer mismatches is stale and fails the run.

`--level check|release` runs every executor, the oracle included, at that level of 8.5 (`yan run
--level`), so native code is built in `checked-all` or `unchecked-proven` and compared with the
interpreter in the same mode (RFC 0203 D11, #4141). A program whose own flags fix another level is
left out of that run and counted as pinned; the run without `--level` covers it with its own flags.
Without `--level` no level flag is added, as before.

With `yan-cg-llvm` beside `yan` (`tools.llvm_gen`) LLVM's code is the third leg (RFC 0242 D9): each
program built by `yan build --release` is compared with the interpreter at `--level release`. It is
reported and fails nothing until no program differs and none is refused that Cranelift accepts.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from pathlib import Path

from tools import conform, expiry, llvm_gen

ROOT = Path(__file__).resolve().parent.parent
ORACLE = "interp"
ALLOWLIST = ROOT / "tools" / "difftest_allow.toml"
TIMEOUT = 120
TOOL_FAILURE = 2
LLVM = "llvm"
# A construct a backend does not lower yet is E017 at the construct, exit 1 (R649, #2587).
REFUSAL = re.compile(r"^E017 \S+ .*: not supported by this toolchain yet$")
EXAMPLES = ("examples/tally/g5_tally.yag", "examples/tally/g5_tally.yn")
DIFFERENTIAL = ROOT / "examples" / "difftest"
# The levels of 8.5 that fix a build mode: `check` is `checked-all`, `release` is
# `unchecked-proven`. `prove` adds static goals (R1277) to "either" mode and is not offered.
LEVELS = ("check", "release")


@dataclass(frozen=True)
class Outcome:
    stdout: str
    exit: int
    stderr: str


@dataclass
class Mismatch:
    program: str
    backend: str
    field: str
    oracle: str
    got: str


def backends(yan: Path) -> list[str]:
    out = subprocess.run([str(yan), "run", "--help"], capture_output=True, text=True).stdout
    m = re.search(r"--backend <BACKEND>.*?possible values: ([^\]]+)\]", out, re.S)
    if m is None:
        sys.exit("difftest: cannot read the backend list from `yan run --help`")
    names = [b.strip() for b in m.group(1).split(",")]
    return [ORACLE, *(b for b in names if b != ORACLE)]


def programs() -> list[tuple[str, list[str]]]:
    """(repo-relative path, flags) of every program the law covers."""
    found: dict[str, list[str]] = {}
    for case in conform.discover(ROOT / "conformance"):
        if case.kind == "run":
            found[case.path.relative_to(ROOT).as_posix()] = case.flags
    for p in sorted((ROOT / "bench" / "programs").glob("*/main.yir")):
        found[p.relative_to(ROOT).as_posix()] = []
    for e in EXAMPLES:
        found[e] = []
    for p in sorted(
        [*DIFFERENTIAL.glob("*.yag"), *DIFFERENTIAL.glob("*.yn"), *DIFFERENTIAL.glob("ffi/*.yn")]
    ):
        found[p.relative_to(ROOT).as_posix()] = []
    return sorted(found.items())


def own_level(flags: list[str]) -> str | None:
    """The level a program's own flags fix (`--level L` or `--level=L`), if any."""
    for i, f in enumerate(flags):
        if f == "--level":
            if i + 1 == len(flags):
                sys.exit(f"difftest: `--level` with no value in flags {flags}")
            return flags[i + 1]
        if f.startswith("--level="):
            return f.removeprefix("--level=")
    return None


def at_level(flags: list[str], level: str | None) -> list[str] | None:
    """A program's flags for a run at `level`, or None when its own flags fix another level."""
    if level is None:
        return flags
    own = own_level(flags)
    if own is None:
        return ["--level", level, *flags]
    return flags if own == level else None


def run_one(yan: Path, backend: str, program: str, flags: list[str]) -> Outcome:
    try:
        out = subprocess.run(
            [str(yan), "run", "--backend", backend, *flags, str(ROOT / program)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            cwd=ROOT,
        )
    except subprocess.TimeoutExpired:
        return Outcome("", -1, f"timeout after {TIMEOUT}s")
    return Outcome(out.stdout, out.returncode, diagnostics(out.stderr))


def run_llvm(yan: Path, program: str, at: Path) -> Outcome:
    """What `program` does as LLVM's code, or why `yan build --release` does not make it."""
    exe = at / program.replace("/", "__")
    argv = [str(yan), "build", "--release", str(ROOT / program), "-o", str(exe)]
    built = subprocess.run(argv, capture_output=True, text=True, cwd=ROOT)
    if built.returncode != 0:
        return Outcome(built.stdout, built.returncode, diagnostics(built.stderr))
    try:
        out = subprocess.run(
            [str(exe)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            cwd=ROOT,
        )
    except subprocess.TimeoutExpired:
        return Outcome("", -1, f"timeout after {TIMEOUT}s")
    finally:
        exe.unlink()
    return Outcome(out.stdout, out.returncode, diagnostics(out.stderr))


def third_leg(yan: Path, progs: list[tuple[str, list[str]]], jobs: int) -> list[Mismatch]:
    """LLVM's code against the interpreter at the release level, over the programs without flags
    of their own, printed and not judged."""
    plain = [p for p, flags in progs if not flags]

    def work(program: str) -> list[Mismatch]:
        oracle = run_one(yan, ORACLE, program, ["--level", "release"])
        if timed_out_run(oracle):
            print(f"NO VERDICT {program}: the oracle timed out after {TIMEOUT}s")
            return []
        return compare(program, LLVM, oracle, run_llvm(yan, program, Path(tmp)))

    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        found = [m for ms in pool.map(work, plain) for m in ms]
    lacks = [m for m in found if m.field == "refused"]
    differ = {m.program for m in found} - {m.program for m in lacks}
    for m in found:
        if m.program in differ:
            print(f"LLVM differs {m.program} {m.field}: {m.oracle[:200]!r} got={m.got[:200]!r}")
    agree = len(plain) - len(lacks) - len(differ)
    print(f"llvm: {agree} of {len(plain)} agree, {len(differ)} differ, {len(lacks)} refused")
    return found


def timed_out_run(o: Outcome) -> bool:
    return o.exit == -1 and o.stderr == f"timeout after {TIMEOUT}s"


FRAMES_ELIDED = re.compile(r"  \.\.\. \d+ more frames")


def diagnostics(stderr: str) -> str:
    """Stderr as the law compares it: everything but the backtrace frames.

    A panic's `panic(kind): message` line is compared whole, kind and message, since an
    `ex ... panics kind "text"` matches the message and RFC 0128 D6 requires every backend to
    give the same verdict (#2681 item 4). The `  at` frames are not compared: native code
    carries no source frames. Nor is the `  ... N more frames` line that stands for the middle
    of a trace past 100 frames (R1312).
    """
    lines = [
        ln
        for ln in stderr.replace(str(ROOT) + "/", "").splitlines()
        if not ln.startswith("  at ") and not FRAMES_ELIDED.fullmatch(ln)
    ]
    return "".join(ln + "\n" for ln in lines)


def refused(o: Outcome) -> bool:
    if o.exit == 1 and REFUSAL.match(o.stderr.strip()):
        return True
    return o.exit == TOOL_FAILURE and o.stderr.startswith("yan: not supported yet")


def compare(program: str, backend: str, oracle: Outcome, got: Outcome) -> list[Mismatch]:
    if refused(got) and got != oracle:
        return [Mismatch(program, backend, "refused", "", got.stderr.strip())]
    return [
        Mismatch(program, backend, f, str(getattr(oracle, f)), str(getattr(got, f)))
        for f in ("stdout", "exit", "stderr")
        if getattr(oracle, f) != getattr(got, f)
    ]


def load_allowlist(path: Path) -> dict[tuple[str, str], str]:
    if not path.exists():
        return {}
    entries = tomllib.loads(path.read_text(encoding="utf-8")).get("allow", [])
    for e in entries:
        if not re.fullmatch(r"#\d+", e.get("issue", "")):
            sys.exit(f'difftest: allowlist entry {e.get("program")} needs issue = "#N"')
    bad = expiry.errors(entries, "difftest", "program")
    if bad:
        sys.exit("\n".join(bad))
    return {(e["program"], e["backend"]): e["issue"] for e in entries}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--yan", type=Path, default=ROOT / "target" / "release" / "yan")
    ap.add_argument("--json", type=Path, help="write the report here")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--allowlist", type=Path, default=ALLOWLIST)
    ap.add_argument("--only", help="substring filter on program paths")
    ap.add_argument(
        "--strict-refusals",
        action="store_true",
        help="count `not supported yet` as a mismatch (#758)",
    )
    ap.add_argument("--llvm-only", action="store_true", help="run the LLVM leg alone")
    ap.add_argument("--report-only", action="store_true", help="always exit 0")
    ap.add_argument(
        "--level",
        choices=LEVELS,
        help="run every executor at this level (8.5); default: no level flag",
    )
    args = ap.parse_args(argv)

    names = backends(args.yan)
    progs: list[tuple[str, list[str]]] = []
    pinned: list[str] = []
    for p, f in programs():
        if args.only is not None and args.only not in p:
            continue
        flags = at_level(f, args.level)
        if flags is None:
            pinned.append(p)
        else:
            progs.append((p, flags))
    allow = load_allowlist(args.allowlist)
    if args.llvm_only:
        third_leg(args.yan, progs, args.jobs)
        return 0

    timed_out: list[str] = []

    def work(item: tuple[str, list[str]]) -> list[Mismatch]:
        program, flags = item
        oracle = run_one(args.yan, ORACLE, program, flags)
        if timed_out_run(oracle):
            timed_out.append(program)
        found: list[Mismatch] = []
        for b in names[1:]:
            found += compare(program, b, oracle, run_one(args.yan, b, program, flags))
        return found

    with ThreadPoolExecutor(args.jobs) as pool:
        found = [m for ms in pool.map(work, progs) for m in ms]
    timed_out.sort()
    refusals = [m for m in found if m.field == "refused"]
    mismatches = found if args.strict_refusals else [m for m in found if m.field != "refused"]

    seen = {(m.program, m.backend) for m in mismatches}
    unexplained = [m for m in mismatches if (m.program, m.backend) not in allow]
    # An entry for a program this run left out (by --only, or pinned to another level) is not stale.
    stale = sorted(
        k
        for k in allow
        if k not in seen and (args.only is None or args.only in k[0]) and k[0] not in pinned
    )

    by_pair: dict[tuple[str, str], list[Mismatch]] = defaultdict(list)
    for m in unexplained:
        by_pair[(m.program, m.backend)].append(m)
    for (program, backend), ms in sorted(by_pair.items()):
        print(f"MISMATCH {program} [{backend} vs {ORACLE}]: {', '.join(m.field for m in ms)}")
        for m in ms:
            print(f"  {m.field}: oracle={m.oracle[:200]!r} got={m.got[:200]!r}")
    for program, backend in stale:
        print(f"STALE allowlist entry {program} [{backend}] ({allow[(program, backend)]})")
    explained = len(seen) - len(by_pair)
    at = "" if args.level is None else f" at --level {args.level}"
    left_out = "" if args.level is None else f", {len(pinned)} pinned to another level"
    # A program the oracle does not finish has no verdict; a backend that finishes it mismatches.
    for program in timed_out:
        print(f"NO VERDICT {program}: the oracle timed out after {TIMEOUT}s")
    if timed_out:
        left_out += f", {len(timed_out)} with no verdict (the oracle timed out)"
    print(
        f"difftest: {len(progs)} programs x {names[1:]} vs {ORACLE}{at}: "
        f"{len(by_pair)} unexplained, {explained} allowlisted, {len(stale)} stale, "
        f"{len(refusals)} refused by a backend{left_out}"
    )

    leg: list[Mismatch] = []
    if args.level is None and args.yan.resolve().with_name(llvm_gen.NAME).is_file():
        leg = third_leg(args.yan, progs, args.jobs)

    if args.json:
        args.json.write_text(
            json.dumps(
                {
                    "backends": names,
                    "level": args.level,
                    "programs": len(progs),
                    "pinned": pinned,
                    "timed_out": timed_out,
                    "unexplained": [asdict(m) for m in unexplained],
                    "allowlisted": sorted(
                        f"{p} [{b}] {allow[(p, b)]}" for p, b in seen & allow.keys()
                    ),
                    "refused": [f"{m.program} [{m.backend}] {m.got}" for m in refusals],
                    "llvm": [asdict(m) for m in leg],
                    "stale": [f"{p} [{b}]" for p, b in stale],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
    failed = bool(by_pair or stale)
    return 0 if args.report_only or not failed else 1


if __name__ == "__main__":
    sys.exit(main())
