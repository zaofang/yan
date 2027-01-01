"""The M2a gate: the programs of bench/gate in Yan, Rust, C and Zig (spec 23, R389, RFC 0269).

Every program reads its input, a file on stdin, and prints its result; one that prints another
result than the others fails the run before any time is taken. The wall time of a program is the
whole process's, the median of --runs rounds. A round runs every program in every language once, in
a random order, so that a slow moment of the host falls on all of them.

A geometric mean has the interval that 95% of the means of as many rounds, drawn again from those
that were run, lie in. The gate passes where the upper end is within the limit.

`--set tune` is for work on the compiler. The gate reads `--set held` alone: other sizes and seeds,
which nobody tunes on.
"""

import argparse
import json
import math
import os
import platform
import random
import re
import statistics
import subprocess
import sys
import time
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

GATE = Path(__file__).resolve().parent
ROOT = GATE.parent.parent
sys.path.insert(0, str(GATE))

import gen  # noqa: E402


@dataclass(frozen=True)
class Inputs:
    tune: str | Callable[[], str]
    held: str | Callable[[], str]

    def text(self, which: str) -> str:
        made = self.tune if which == "tune" else self.held
        return made if isinstance(made, str) else made()


INPUTS = {
    "nbody": Inputs("2000000\n", "3100000\n"),
    "matmul": Inputs("480 7\n", "547 90210\n"),
    "sieve": Inputs("30000000\n", "41000000\n"),
    "query": Inputs("1000000 20000 5\n", "1400000 31000 77031\n"),
    "json": Inputs(lambda: gen.requests(50_000, 1), lambda: gen.requests(67_000, 40_961)),
    "lexer": Inputs(lambda: gen.tokens(1_500_000, 2), lambda: gen.tokens(2_100_000, 51_413)),
    "graph": Inputs("60000 300000 3\n", "83000 390000 60017\n"),
    "ring": Inputs("4096 3000000 3\n", "6007 4100000 8191\n"),
}


def builders(yan: Path, zig: str) -> dict[str, Callable[[Path, Path], list[str]]]:
    """Each language's release build for an x86-64-v3 or Armv8 processor, whole program at once."""
    x86 = platform.machine() == "x86_64"
    rust = ["-C", "target-cpu=x86-64-v3"] if x86 else []
    c = ["-march=x86-64-v3"] if x86 else []
    z = ["-mcpu=x86_64_v3"] if x86 else []
    return {
        "yan": lambda d, o: [str(yan), "build", "--release", "-o", str(o), str(d / "main.yn")],
        "rust": lambda d, o: [
            *("rustc", "--edition", "2024", "-C", "opt-level=3", "-C", "overflow-checks=on"),
            *("-C", "lto=fat", "-C", "codegen-units=1", "-C", "panic=abort", *rust),
            *("-o", str(o), str(d / "main.rs")),
        ],
        "c": lambda d, o: [
            *("clang", "-std=c17", "-O3", "-flto", "-ffp-contract=off", *c),
            *("-o", str(o), str(d / "main.c"), "-lm"),
        ],
        "zig": lambda d, o: [
            *(zig, "build-exe", "-O", "ReleaseFast", *z, f"-femit-bin={o}", str(d / "main.zig")),
        ],
    }


def once(exe: Path, text: Path) -> tuple[float, bytes]:
    with text.open() as stdin:
        start = time.perf_counter()
        done = subprocess.run([exe], stdin=stdin, capture_output=True)
        elapsed = time.perf_counter() - start
    if done.returncode != 0:
        sys.exit(f"{exe} exited {done.returncode}\n{done.stderr.decode()}")
    return elapsed, done.stdout


def instructions(exe: Path, text: Path) -> int:
    cmd = ["valgrind", "--tool=callgrind", "--callgrind-out-file=/dev/null", str(exe)]
    with text.open() as stdin:
        done = subprocess.run(cmd, stdin=stdin, capture_output=True)
    line = next(x for x in done.stderr.decode().splitlines() if "Collected" in x)
    return int(line.split(":")[1])


def geometric_mean(xs: list[float]) -> float:
    return math.exp(statistics.fmean(map(math.log, xs)))


type Times = dict[str, dict[str, list[float]]]  # of each program and language, one a round


def means(times: Times, other: str, rounds: list[int]) -> float:
    def median(ts: list[float]) -> float:
        return statistics.median([ts[i] for i in rounds])

    return geometric_mean([median(r["yan"]) / median(r[other]) for r in times.values()])


def interval(times: Times, other: str) -> tuple[float, float]:
    """The middle 95% of the means over rounds that are drawn again."""
    n = len(next(iter(times.values()))[other])
    draw = random.Random(389)
    got = sorted(means(times, other, draw.choices(range(n), k=n)) for _ in range(2000))
    return got[50], got[-51]


def report(times: Times, langs: list[str], unit: str) -> str:
    others = [x for x in langs if x != "yan"]
    lines = [
        f"| program | {' | '.join(f'{x} {unit}' for x in langs)} |"
        + "".join(f" yan/{x} |" for x in others),
        "|---|" + "---:|" * (len(langs) + len(others)),
    ]
    for name, row in times.items():
        mid = {x: statistics.median(row[x]) for x in langs}
        cells = []
        for x in langs:
            low, _, high = statistics.quantiles(row[x], n=4) if len(row[x]) > 1 else row[x] * 3
            cells.append(f"{mid[x]:,.1f} ({low:,.1f}-{high:,.1f})")
        cells += [f"{mid['yan'] / mid[x]:.2f}" for x in others]
        lines.append(f"| {name} | {' | '.join(cells)} |")
    cells = []
    for x in others:
        low, high = interval(times, x)
        mean = means(times, x, list(range(len(next(iter(times.values()))[x]))))
        cells.append(f"{mean:.3f} ({low:.3f}-{high:.3f})")
    lines.append(f"| geometric mean |{' |' * len(langs)} {' | '.join(cells)} |")
    return "\n".join(lines)


def output(*cmd: str | Path) -> str:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def setting(
    args: argparse.Namespace, build: dict[str, Callable[[Path, Path], list[str]]]
) -> dict[str, object]:
    """What a figure goes with: the commit, the host, the compilers and how they were called."""
    info = Path("/proc/cpuinfo")
    models = re.findall(r"model name\s*: (.*)", info.read_text()) if info.exists() else []
    here = Path("PROGRAM")
    return {
        "commit": output("git", "describe", "--always", "--dirty", "--abbrev=40", "--exclude=*"),
        "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "set": args.set,
        "rounds": args.runs,
        "host": {
            "machine": platform.machine(),
            "system": platform.platform(),
            "processor": models[0] if models else platform.processor(),
            "cpus": os.cpu_count(),
        },
        "compilers": {
            "yan": output(args.yan.resolve(), "--version"),
            "rust": output("rustc", "--version"),
            "c": output("clang", "--version").splitlines()[0],
            "zig": output(args.zig, "version"),
        },
        "commands": {
            x: " ".join([Path(c[0]).name, *c[1:]])
            for x, f in build.items()
            for c in [f(here, Path("OUT"))]
        },
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    ap.add_argument("--zig", default=os.environ.get("ZIG", "zig"))
    ap.add_argument("--set", choices=("tune", "held"), default="tune")
    ap.add_argument("--runs", type=int, default=11)
    ap.add_argument("--langs", default="yan,rust,c,zig")
    ap.add_argument("--callgrind", action="store_true", help="count instructions, not time")
    ap.add_argument("--json", type=Path, help="also write the figures here")
    ap.add_argument("programs", nargs="*", help="program names (default: all)")
    args = ap.parse_args()

    langs = args.langs.split(",")
    build = builders(args.yan.resolve(), args.zig)
    names = args.programs or list(INPUTS)
    texts = {name: ROOT / "target/gate" / name / f"{args.set}.txt" for name in names}
    exe = {(name, lang): ROOT / "target/gate" / name / lang for name in names for lang in langs}
    for name in names:
        texts[name].parent.mkdir(parents=True, exist_ok=True)
        texts[name].write_text(INPUTS[name].text(args.set))
        for lang in langs:
            to = exe[name, lang]
            subprocess.run(build[lang](GATE / name, to), check=True, cwd=to.parent)
        said = {lang: once(exe[name, lang], texts[name])[1] for lang in langs}
        for lang in langs:
            if said[lang] != said[langs[-1]]:
                sys.exit(f"{name}: {lang} and {langs[-1]} print different results")
        print(f"{name} built", file=sys.stderr)
    times: Times = {name: {lang: [] for lang in langs} for name in names}
    order = list(exe)
    for _ in range(1 if args.callgrind else args.runs):
        random.shuffle(order)
        for name, lang in order:
            if args.callgrind:
                took = instructions(exe[name, lang], texts[name]) / 1e6
            else:
                took = once(exe[name, lang], texts[name])[0] * 1000
            times[name][lang].append(took)
    made = setting(args, build)
    print(json.dumps(made, indent=1), file=sys.stderr)
    print(report(times, langs, "M instructions" if args.callgrind else "ms"))
    if args.json:
        args.json.write_text(json.dumps(made | {"times": times}) + "\n")


if __name__ == "__main__":
    main()
