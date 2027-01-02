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
program built by `yan build --release` is compared with the interpreter at `--level release`. It
must agree, and neither it nor the generator may leave a block allocated. A program that Cranelift
refuses too is counted. There is no allowlist: any other refusal, difference or leak fails the run.

With `libyan_rt_wasm32.a` and `libyan_rt_board.a` there too, the surface programs that `core` and
`alloc` can run are built once more as WebAssembly modules, which Node runs, and as executables that
need no operating system's library (`tools.bare_leg`). Both must print what the interpreter does.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, dataclass
from pathlib import Path

from tools import bare_leg, board_depth, conform, expiry, llvm_gen, windows_rt

ROOT = Path(__file__).resolve().parent.parent
ORACLE = "interp"
REFUSED = ROOT / "tools" / "difftest_refused.toml"
ALLOWLIST = ROOT / "tools" / "difftest_allow.toml"
TIMEOUT = 120
TOOL_FAILURE = 2
LLVM = "llvm"
# The same code for Windows, which Wine runs (RFC 0242 D7).
WINDOWS = "windows"
# The suite has at least this many programs, so losing some is not silent. Raise it as it grows.
FLOOR = 1000
# The programs that the LLVM leg does not run, each with the reason.
LEFT_OUT = {
    "conformance/yir/run/comptime_closure_unit_variant_arms.yir": (
        "its flag `--opt` is the interpreter's, and `yan build` has none"
    ),
    "conformance/yir/run/loop_decreases_stuck.yir": (
        "it never ends in a release build, where nothing checks its `decreases` (8.5)"
    ),
}
# The programs that ask the C library for what POSIX has and Windows lacks, and what that is.
POSIX = {
    "conformance/yn/run/ffi/c_enum_by_value.yn": "qsort_r",
    "conformance/yn/run/ffi/callback_captures_its_context.yn": "qsort_r",
    "conformance/yn/run/ffi/drop_bodies_run_once.yn": "write",
    "conformance/yn/run/ffi/extern_static_is_read.yn": "optind",
    "conformance/yn/run/ffi/moved_field_is_written_back.yn": "write",
    "conformance/yn/run/ffi/optional_pointer_crosses_as_null.yn": "strdup",
    "conformance/yn/run/ffi/owned_pointer_is_freed_once.yn": "fileno",
    "conformance/yn/run/ffi/partly_moved_value_drops_in_place.yn": "write",
    "conformance/yn/run/ffi/record_crosses_beside_a_pointer.yn": "inet_ntoa",
    "conformance/yn/run/ffi/temporary_drops_with_its_statement.yn": "write",
    "conformance/yn/run/ffi/variadic_takes_further_arguments.yn": "snprintf",
    "conformance/yn/run/ffi/with_body_drops_its_handler.yn": "write",
    "conformance/yn/run/stage0/ffi/errno_slot.yn": "open",
    "conformance/yn/run/stage0/ffi/extern_out_parameter.yn": "strdup",
    "conformance/yn/run/stage0/ffi/main_thread_par_for.yn": "pthread_self",
    "conformance/yn/run/stage0/ffi/main_thread_par_for_statement.yn": "pthread_self",
    "conformance/yn/run/stage0/ffi/main_thread_scope.yn": "pthread_self",
    "conformance/yn/run/stage0/ffi/thread_affine_root_task.yn": "pthread_self",
}
# What the Windows leg leaves out besides (RFC 0242 D7).
WINDOWS_LEFT_OUT = {
    **{
        p: f"it asks the C library for `{name}`, which that of Windows lacks"
        for p, name in POSIX.items()
    },
    "conformance/yn/run/ffi/record_crosses_by_value.yn": (
        "its `ldiv` is that of a C `long` of 64 bits, and Wine has no `csqrt`"
    ),
    "conformance/yn/run/stage0/ffi/extern_scalar_calls.yn": (
        "it gives a C `long` a number that takes more than 32 bits"
    ),
}
LIVE = re.compile(r"^live: \d+\n", re.M)
# A construct a backend does not lower yet is E017 at the construct, exit 1 (R649, #2587).
REFUSAL = re.compile(r"^E017 \S+ .*: not supported by this toolchain yet$")
ERROR = re.compile(r"^E\d{3} \S+:\d+:\d+ ", re.M)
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


def run_llvm(
    yan: Path, on: str, program: str, at: Path, facts: str = ""
) -> tuple[Outcome, list[str]]:
    """What `program` does as LLVM's code, `on` the host or Windows, or why `yan build --release`
    does not make it, and what the generator and the program say of the blocks they leave. `facts`
    is `YAN_LLVM_FACTS`."""
    exe = at / (program.replace("/", "__") + (".exe" if on == WINDOWS else ""))
    target = ["--target", windows_rt.TARGET] if on == WINDOWS else []
    runner = [windows_rt.WINE] if on == WINDOWS else []
    env = {**os.environ, "YAN_REPORT_LIVE": "1", "YAN_LLVM_FACTS": facts}
    ran_with = {**windows_rt.environment(), "YAN_REPORT_LIVE": "1"} if on == WINDOWS else env
    argv = [str(yan), "build", "--release", *target, str(ROOT / program), "-o", str(exe)]
    built = subprocess.run(argv, capture_output=True, text=True, cwd=ROOT, env=env)
    if built.returncode != 0:
        return Outcome(built.stdout, built.returncode, diagnostics(built.stderr)), []

    def run(env: dict[str, str]) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [*runner, str(exe)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=TIMEOUT,
            cwd=ROOT,
            env=env,
        )

    try:
        out = run(ran_with)
        # As a user runs it: one that nobody asks for a report frees less at its end (RFC 0274).
        unasked = run({k: v for k, v in ran_with.items() if k != "YAN_REPORT_LIVE"})
    except subprocess.TimeoutExpired:
        return Outcome("", -1, f"timeout after {TIMEOUT}s"), []
    finally:
        exe.unlink()
    said = LIVE.findall(built.stderr) or ["the generator reports no blocks"]
    if out.returncode in (0, 1):
        said += LIVE.findall(out.stderr) or ["the program reports no blocks"]
    if (unasked.stdout, unasked.returncode) != (out.stdout, out.returncode):
        said.append(f"with no report it exits {unasked.returncode}: {unasked.stdout[-200:]!r}")
    return Outcome(out.stdout, out.returncode, diagnostics(LIVE.sub("", out.stderr))), said


def windows_calls(yan: Path) -> list[Mismatch]:
    """The programs of `tools/windows` that say to Windows what the suite says to POSIX,
    each against the output that it names itself."""
    fails = []
    for source in sorted((ROOT / "tools/windows/ffi").glob("*.yn")):
        program = source.relative_to(ROOT).as_posix()
        said = source.read_text(encoding="utf-8").partition("-- stdout:\n")[2]
        want = re.match(r"(?:-- .*\n)*", said)
        with tempfile.TemporaryDirectory() as tmp:
            got, _ = run_llvm(yan, WINDOWS, program, Path(tmp))
        oracle = Outcome(re.sub(r"^-- ", "", want[0] if want else "", flags=re.M), 0, "")
        fails += compare(program, WINDOWS, oracle, got)
    for m in fails:
        print(f"WINDOWS {m.program} {m.field}: want={m.oracle[:300]!r} got={m.got[:300]!r}")
    return fails


def third_leg(
    yan: Path, progs: list[tuple[str, list[str]]], jobs: int, on: str = LLVM
) -> tuple[list[Mismatch], list[Mismatch]]:
    """LLVM's code `on` the host or Windows against the interpreter at the release level: what
    fails, and the programs that Cranelift refuses too, which must be those of `REFUSED`. A program
    that `yan build --release` cannot run as its flags say must be in `LEFT_OUT`."""
    left_out = LEFT_OUT if on == LLVM else {**LEFT_OUT, **WINDOWS_LEFT_OUT}
    release = ["--level", "release"]
    out = [p for p, _ in progs if p in left_out]
    unfit = [p for p, flags in progs if flags not in ([], release) and p not in left_out]
    chosen = [p for p, _ in progs if p not in out and p not in unfit]

    def work(program: str) -> list[Mismatch]:
        oracle = run_one(yan, ORACLE, program, release)
        if timed_out_run(oracle):
            return [Mismatch(program, on, "no verdict", oracle.stderr, "")]
        got, said = run_llvm(yan, on, program, Path(tmp))
        found = compare(program, on, oracle, got)
        if any(m.field == "refused" for m in found):
            if not refused(run_one(yan, "cranelift", program, release)):
                found[0].field = "refused by LLVM alone"
            return found
        if found:
            plain, _ = run_llvm(yan, on, program, Path(tmp), "none")
            if not compare(program, on, oracle, plain):
                found[0].field += " (agrees with YAN_LLVM_FACTS=none)"
        left = [s for s in said if s != "live: 0\n"]
        return found + [Mismatch(program, on, "blocks", "live: 0\n", s) for s in left]

    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(jobs) as pool:
        found = [m for ms in pool.map(work, chosen) for m in ms]
    found += [Mismatch(p, on, "left out without a reason", "", "") for p in unfit]
    lacks = [m for m in found if m.field == "refused"]
    listed, lacking = known_refusals(), {m.program for m in lacks}
    for m in lacks:
        if m.program not in listed:
            m.field = "refused, and not in the list"
    built = [p for p in chosen if p in listed and p not in lacking]
    found += [Mismatch(p, on, "in the list of the refused, and it builds", "", "") for p in built]
    lacks = [m for m in found if m.field == "refused"]
    fails = [m for m in found if m.field != "refused"]
    for m in fails:
        print(f"{on.upper()} {m.program} {m.field}: oracle={m.oracle[:200]!r} got={m.got[:200]!r}")
    for p in out:
        print(f"LEFT OUT {p}: {left_out[p]}")
    bad = len({m.program for m in fails})
    print(
        f"{on}: {len(progs)} programs, {len(progs) - len(lacks) - len(out) - bad} agree, "
        f"{bad} fail, {len(lacks)} refused by Cranelift too, {len(out)} left out"
    )
    return fails, lacks


# How many programs with random call graphs the board leg makes at each level (`tools.board_depth`).
DEPTHS = 8


def bare(
    on: bare_leg.Machine, yan: Path, progs: list[tuple[str, list[str]]], jobs: int
) -> list[Mismatch]:
    """The programs of the two surfaces that `on` has room for, against the interpreter: what
    fails."""
    known = known_refusals() | LEFT_OUT.keys() | on.left_out.keys()
    chosen = [
        p
        for p, flags in progs
        if flags in ([], ["--level", "release"])
        and p not in known
        and Path(p).suffix in bare_leg.MAIN
    ]

    def work(program: str) -> tuple[str, list[Mismatch]]:
        want = run_one(yan, ORACLE, program, ["--level", "release"])
        if rejected(want):
            return "beyond", []
        with tempfile.TemporaryDirectory() as tmp:
            got = bare_leg.result(on, yan, ROOT / program, Path(tmp))
        if got is None:
            return "beyond", []
        if got == bare_leg.UNBOUND:
            return "unbound", []
        if isinstance(got, str):
            return "fail", [Mismatch(program, on.name, "refused", "", got)]
        panic = next((ln for ln in want.stderr.splitlines() if ln.startswith("panic(")), "")
        status = got.exit
        if status is None and want.exit not in (0, 101):
            status = want.exit
        pairs = [("stdout", want.stdout, got.stdout), ("exit", str(want.exit), str(status))]
        # An engine that runs out of stack says so in its own words.
        if not panic.startswith("panic(stack)"):
            pairs.append(("panic", panic, got.panic))
        bad = [Mismatch(program, on.name, f, a, b) for f, a, b in pairs if a != b]
        return "fail" if bad else "agree", bad

    with ThreadPoolExecutor(jobs) as pool:
        ran = list(pool.map(work, chosen))
    fails = [m for _, ms in ran for m in ms]
    for m in fails:
        said = f"oracle={m.oracle[:200]!r} got={m.got[:300]!r}"
        print(f"{on.name.upper()} {m.program} {m.field}: {said}")
    counts = Counter(verdict for verdict, _ in ran)
    print(
        f"{on.name}: {counts['agree']} agree, {counts['fail']} fail, "
        f"{counts['beyond']} are refused by the interpreter or need more than core and alloc, "
        f"{counts['unbound']} have no stack bound"
    )
    if on is bare_leg.BOARD:
        for said in board_depth.wrong(yan, DEPTHS, ["debug", "release"], jobs):
            print(f"{on.name.upper()} {said}")
            fails.append(Mismatch("a random call graph", on.name, "stack", "", said))
    return fails


def known_refusals() -> set[str]:
    groups = tomllib.loads(REFUSED.read_text(encoding="utf-8"))["refused"]
    return {p for g in groups for p in g["programs"]}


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


def rejected(o: Outcome) -> bool:
    """Whether the program did not run, for any error of its own or of a backend."""
    return refused(o) or (o.exit == 1 and ERROR.search(o.stderr) is not None)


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


def each_bare(yan: Path, progs: list[tuple[str, list[str]]], jobs: int) -> list[Mismatch]:
    return [m for on in bare_leg.MACHINES.values() for m in bare(on, yan, progs, jobs)]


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
    ap.add_argument(
        "--bare-only", choices=sorted(bare_leg.MACHINES), help="run this leg alone (tools.bare_leg)"
    )
    ap.add_argument(
        "--windows-only", action="store_true", help="run the programs for Windows alone, under Wine"
    )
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
    if args.only is None:
        named = LEFT_OUT.keys() | known_refusals()
        lost = sorted(named - {p for p, _ in progs} - set(pinned))
        if len(progs) + len(pinned) < FLOOR or lost:
            sys.exit(
                f"difftest: {len(progs) + len(pinned)} programs, of at least {FLOOR}; "
                f"not found: {lost}"
            )
    allow = load_allowlist(args.allowlist)
    generator = args.yan.resolve().with_name(llvm_gen.NAME)
    if args.llvm_only:
        if not generator.is_file():
            sys.exit(f"difftest: no {generator}; `tools.llvm_gen` builds it")
        bad, _ = third_leg(args.yan, progs, args.jobs)
        bad += each_bare(args.yan, progs, args.jobs)
        return 1 if bad and not args.report_only else 0

    if args.windows_only:
        bad, _ = third_leg(args.yan.resolve(), progs, args.jobs, WINDOWS)
        bad += windows_calls(args.yan.resolve())
        return 1 if bad and not args.report_only else 0

    if args.bare_only:
        on = bare_leg.MACHINES[args.bare_only]
        return 1 if bare(on, args.yan, progs, args.jobs) and not args.report_only else 0

    timed_out: list[str] = []

    def work(item: tuple[str, list[str]]) -> list[Mismatch]:
        program, flags = item
        oracle = run_one(args.yan, ORACLE, program, flags)
        if timed_out_run(oracle):
            timed_out.append(program)
        found: list[Mismatch] = []
        # `tools.conform` says so of a case; nothing else runs an example.
        if program.startswith("examples/") and rejected(oracle):
            found.append(
                Mismatch(program, ORACLE, "refused by the oracle", oracle.stderr.strip(), "")
            )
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

    fails: list[Mismatch] = []
    lacks: list[Mismatch] = []
    if args.level is None and generator.is_file():
        fails, lacks = third_leg(args.yan, progs, args.jobs)
        fails += each_bare(args.yan, progs, args.jobs)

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
                    "llvm": [asdict(m) for m in fails],
                    "llvm_refused": [f"{m.program} {m.got}" for m in lacks],
                    "stale": [f"{p} [{b}]" for p, b in stale],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
        )
    failed = bool(by_pair or stale or fails)
    return 0 if args.report_only or not failed else 1


if __name__ == "__main__":
    sys.exit(main())
