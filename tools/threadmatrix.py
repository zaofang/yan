"""Thread-count matrix (RFC 0086 D6, #1584): run every program at each thread count and compare
stdout, exit status and diagnostics byte for byte against the first count. No allowlist: a
divergence is a bug in the pool.

The programs of the `ub` family run under `--ub` as well, at a few seeds: the checked machine, which
chooses by its seed what threads do, finds the same each time (DL11, #776).

The count reaches the runtime as YAN_THREADS. Until the pool honours it every count runs the same
sequential code, so the matrix passes trivially; it fails the day a count changes a result.
"""

import argparse
import os
import subprocess
import sys
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from tools import conform, difftest

ROOT = difftest.ROOT
COUNTS = (1, 2, 4, 8, 16)
# The seeds and the counts of a `ub` program. The machine has one thread, so two counts are enough.
UB_SEEDS = (0, 1, 2)
UB_COUNTS = (1, 8)


def ub_programs() -> list[tuple[str, list[str]]]:
    """(repo-relative path, flags) of each program of the `ub` family at each seed."""
    cases = [c for c in conform.discover(ROOT / "conformance") if c.kind == "ub"]
    paths = sorted(c.path.relative_to(ROOT).as_posix() for c in cases)
    return [(p, ["--ub", "--seed", str(n)]) for p in paths for n in UB_SEEDS]


def run(yan: Path, backend: str, program: str, flags: list[str], threads: int) -> difftest.Outcome:
    try:
        out = subprocess.run(
            [str(yan), "run", "--backend", backend, *flags, str(ROOT / program)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=difftest.TIMEOUT,
            cwd=ROOT,
            env={**os.environ, "YAN_THREADS": str(threads)},
        )
    except subprocess.TimeoutExpired:
        return difftest.Outcome("", -1, f"timeout after {difftest.TIMEOUT}s")
    return difftest.Outcome(out.stdout, out.returncode, difftest.diagnostics(out.stderr))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--yan", type=Path, default=ROOT / "target" / "release" / "yan")
    ap.add_argument("--backend", default="cranelift")
    ap.add_argument("--counts", type=int, nargs="+", default=list(COUNTS))
    ap.add_argument("--repeats", type=int, default=2, help="runs per count")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--only", help="substring filter on program paths")
    args = ap.parse_args(argv)

    def chosen(progs: list[tuple[str, list[str]]]) -> list[tuple[str, list[str]]]:
        return [(p, f) for p, f in progs if args.only is None or args.only in p]

    def work(item: tuple[str, str, list[str], Sequence[int]]) -> list[str]:
        backend, program, flags, counts = item
        runs = [n for n in counts for _ in range(args.repeats)]
        base = run(args.yan, backend, program, flags, runs[0])
        bad = []
        for n in runs[1:]:
            got = run(args.yan, backend, program, flags, n)
            fields = [
                f for f in ("stdout", "exit", "stderr") if getattr(base, f) != getattr(got, f)
            ]
            if fields:
                shown = " ".join([program, *flags])
                bad.append(f"DIVERGENCE {shown} threads={n} vs {runs[0]}: {', '.join(fields)}")
        return bad

    progs, ub = chosen(difftest.programs()), chosen(ub_programs())
    items = [(args.backend, p, f, args.counts) for p, f in progs]
    items += [("interp", p, f, UB_COUNTS) for p, f in ub]
    with ThreadPoolExecutor(args.jobs) as pool:
        bad = [line for lines in pool.map(work, items) for line in lines]
    print("\n".join(bad))
    print(
        f"threadmatrix: {len(progs)} programs on {args.backend} at counts {args.counts} "
        f"and {len(ub)} runs under --ub at counts {list(UB_COUNTS)}, "
        f"x{args.repeats}: {len(bad)} divergences"
    )
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
