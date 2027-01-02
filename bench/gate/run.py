"""The M2a gate: the programs of bench/gate in Yan, Rust, C and Zig (spec 23, R389, RFC 0269).

Every program reads its input, a file on stdin, and prints its result; one that prints another
result than the others fails the run before any time is taken. The wall time of a program is the
whole process's, the median of --runs rounds. A round runs every program in every language once, in
a random order, so that a slow moment of the host falls on all of them.

A geometric mean has the interval that 95% of the means of as many rounds, drawn again from those
that were run, lie in. The gate passes where the upper end is within the limit.

`--set tune` is for work on the compiler, and `--set check` has other sizes and seeds, to see that
the work holds for them. The gate reads `--set verdict` alone. Its sizes and seeds come from the
hash of the commit that is measured, so nobody can have tuned on them (RFC 0269 D2).

Against Rust there is a second figure, which decides nothing: the programs that hash built with a
fast keyed hash in place of `std`'s (RFC 0269 D4).
"""

import argparse
import hashlib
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

# One of the inputs of a set: takes the smallest and the largest value there may be.
type Pick = Callable[[int, int], int]


@dataclass(frozen=True)
class Inputs:
    tune: str | Callable[[], str]
    check: str | Callable[[], str]
    # An input for the verdict: each size is between that of `tune` and one and a half times it.
    drawn: Callable[[Pick], str]

    def text(self, which: str, pick: Pick) -> str:
        if which == "verdict":
            return self.drawn(pick)
        made = self.tune if which == "tune" else self.check
        return made if isinstance(made, str) else made()


SEEDS = (1, 100_000)


def graph(pick: Pick) -> str:
    nodes = pick(60_000, 90_000)
    return f"{nodes} {5 * nodes} {pick(*SEEDS)}\n"


INPUTS = {
    "nbody": Inputs("2000000\n", "3100000\n", lambda pick: f"{pick(2_000_000, 3_000_000)}\n"),
    "matmul": Inputs("480 7\n", "547 90210\n", lambda pick: f"{pick(480, 720)} {pick(*SEEDS)}\n"),
    "sieve": Inputs("30000000\n", "41000000\n", lambda pick: f"{pick(30_000_000, 45_000_000)}\n"),
    "query": Inputs(
        "1000000 20000 5\n",
        "1400000 31000 77031\n",
        lambda pick: f"{pick(1_000_000, 1_500_000)} {pick(20_000, 30_000)} {pick(*SEEDS)}\n",
    ),
    "json": Inputs(
        lambda: gen.requests(50_000, 1),
        lambda: gen.requests(67_000, 40_961),
        lambda pick: gen.requests(pick(50_000, 75_000), pick(*SEEDS)),
    ),
    "lexer": Inputs(
        lambda: gen.tokens(1_500_000, 2),
        lambda: gen.tokens(2_100_000, 51_413),
        lambda pick: gen.tokens(pick(1_500_000, 2_250_000), pick(*SEEDS)),
    ),
    "graph": Inputs("60000 300000 3\n", "83000 390000 60017\n", graph),
    "ring": Inputs(
        "4096 3000000 3\n",
        "6007 4100000 8191\n",
        lambda pick: f"{pick(4096, 6144)} {pick(3_000_000, 4_500_000)} {pick(*SEEDS)}\n",
    ),
}


def drawn_from(commit: str, name: str) -> Pick:
    """Picks the values of program `name` by the hash of the commit, its name and their order."""
    at = 0

    def pick(low: int, high: int) -> int:
        nonlocal at
        at += 1
        digest = hashlib.sha256(f"{commit} {name} {at}".encode()).digest()
        return low + int.from_bytes(digest[:8]) % (high - low + 1)

    return pick


def measured_commit() -> str:
    """The commit of a verdict: one of main, with nothing changed since."""
    if output("git", "status", "--porcelain", "--untracked-files=no"):
        sys.exit("a verdict is of a commit, and this tree has changes")
    main = subprocess.run(["git", "merge-base", "--is-ancestor", "HEAD", "origin/main"], cwd=ROOT)
    if main.returncode != 0:
        sys.exit("a verdict is of a commit of origin/main")
    return output("git", "rev-parse", "HEAD")


def build_yan() -> None:
    """Build `yan`, its runtime and its release generator from this tree."""
    # A build script that misses a new file of std or of the runtime would keep the old ones.
    own = ["-p", "yan-rt", "-p", "yan-std"]
    for argv in (
        ["cargo", "clean", "--locked", "--release", *own],
        ["cargo", "build", "--locked", "--release", "-p", "yan-rt", "-p", "yan-cli"],
        [sys.executable, "-m", "tools.llvm_gen", "--yan", "target/release/yan"],
    ):
        subprocess.run(argv, check=True, cwd=ROOT, stdout=subprocess.DEVNULL)


# Rust with a fast keyed hash, for the programs that `fold.rs` is for.
FAST = "rust-fold"


def hashes(name: str) -> bool:
    return "cfg(fold)" in (GATE / name / "main.rs").read_text()


def builders(yan: Path, zig: str) -> dict[str, Callable[[Path, Path], list[str]]]:
    """Each language's release build for an x86-64-v3 or Armv8 processor, whole program at once."""
    x86 = platform.machine() == "x86_64"
    rust = ["-C", "target-cpu=x86-64-v3"] if x86 else []
    c = ["-mcpu=x86_64_v3"] if x86 else []
    z = ["-mcpu=x86_64_v3"] if x86 else []

    def compile_rust(flags: list[str], d: Path, o: Path) -> list[str]:
        return [
            *("rustc", "--edition", "2024", "-C", "opt-level=3", "-C", "overflow-checks=on"),
            *("-C", "lto=fat", "-C", "codegen-units=1", "-C", "panic=abort", *rust, *flags),
            *("-o", str(o), str(d / "main.rs")),
        ]

    return {
        "yan": lambda d, o: [str(yan), "build", "--release", "-o", str(o), str(d / "main.yn")],
        "rust": lambda d, o: compile_rust([], d, o),
        FAST: lambda d, o: compile_rust(["--cfg", "fold"], d, o),
        "c": lambda d, o: [
            *(zig, "cc", "-std=c17", "-O3", "-flto", "-ffp-contract=off", *c),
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


def compared(times: Times, x: str) -> str:
    """The mean of Yan's time over that of `x`, and its interval."""
    low, high = interval(times, x)
    mean = means(times, x, list(range(len(next(iter(times.values()))[x]))))
    return f"{mean:.3f} ({low:.3f}-{high:.3f})"


def spread(ts: list[float]) -> str:
    """The median and the middle half."""
    low, _, high = statistics.quantiles(ts, n=4) if len(ts) > 1 else ts * 3
    return f"{statistics.median(ts):,.1f} ({low:,.1f}-{high:,.1f})"


def with_fast_hash(times: Times, unit: str) -> str:
    """Yan against Rust where the programs that hash have a fast hash in Rust too."""
    swapped = {n: {"yan": r["yan"], "rust": r.get(FAST, r["rust"])} for n, r in times.items()}
    lines = [
        f"Against Rust with a fast keyed hash, which decides nothing: {compared(swapped, 'rust')}"
    ]
    for name, row in times.items():
        if FAST in row:
            ratio = statistics.median(row["yan"]) / statistics.median(row[FAST])
            lines.append(f"- {name}: {spread(row[FAST])} {unit}, yan/rust {ratio:.2f}")
    return "\n".join(lines)


def report(times: Times, langs: list[str], unit: str) -> str:
    others = [x for x in langs if x != "yan"]
    lines = [
        f"| program | {' | '.join(f'{x} {unit}' for x in langs)} |"
        + "".join(f" yan/{x} |" for x in others),
        "|---|" + "---:|" * (len(langs) + len(others)),
    ]
    for name, row in times.items():
        mid = {x: statistics.median(row[x]) for x in langs}
        cells = [spread(row[x]) for x in langs]
        cells += [f"{mid['yan'] / mid[x]:.2f}" for x in others]
        lines.append(f"| {name} | {' | '.join(cells)} |")
    cells = [compared(times, x) for x in others]
    lines.append(f"| geometric mean |{' |' * len(langs)} {' | '.join(cells)} |")
    return "\n".join(lines)


def output(*cmd: str | Path) -> str:
    return subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()


def compilers(yan: Path, zig: str, langs: list[str]) -> dict[str, str]:
    """The compiler of each of `langs`. That of C has the LLVM of Rust's, whose LLVM Yan links."""
    asked = {
        "yan": lambda: output(yan, "--version"),
        "rust": lambda: " ".join(re.findall(r"^rustc.*|^LLVM.*", output("rustc", "-vV"), re.M)),
        "c": lambda: output(zig, "cc", "--version").splitlines()[0],
        "zig": lambda: output(zig, "version"),
    }
    try:
        found = {x: asked[x]() for x in langs}
    except OSError as e:
        sys.exit(f"a compiler is missing: {e}")
    major = {
        x: re.search(r"(?:clang|LLVM) version:? (\d+)", found.get(x, "")) for x in ("c", "rust")
    }
    if major["c"] and major["rust"] and major["c"][1] != major["rust"][1]:
        sys.exit(f"C and Rust have different versions of LLVM: {found['c']}; {found['rust']}")
    return found


def setting(
    args: argparse.Namespace,
    found: dict[str, str],
    build: dict[str, Callable[[Path, Path], list[str]]],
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
        "compilers": found,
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
    ap.add_argument("--set", choices=("tune", "check", "verdict"), default="tune")
    ap.add_argument("--runs", type=int, default=11)
    ap.add_argument("--langs", default="yan,rust,c,zig")
    ap.add_argument("--callgrind", action="store_true", help="count instructions, not time")
    ap.add_argument("--json", type=Path, help="also write the figures here")
    ap.add_argument("programs", nargs="*", help="program names (default: all)")
    args = ap.parse_args()

    langs = args.langs.split(",")
    if args.set == "verdict":
        whole = not args.programs and set(langs) == set(ap.get_default("langs").split(","))
        if not whole or args.yan != ap.get_default("yan"):
            sys.exit("a verdict is of every program in every language, with the `yan` of this tree")
        commit = measured_commit()
        build_yan()
    else:
        commit = ""
    found = compilers(args.yan.resolve(), args.zig, langs)
    build = builders(args.yan.resolve(), args.zig)
    names = args.programs or list(INPUTS)
    of = {n: [*langs, FAST] if "rust" in langs and hashes(n) else langs for n in names}
    texts = {name: ROOT / "target/gate" / name / f"{args.set}.txt" for name in names}
    exe = {(name, lang): ROOT / "target/gate" / name / lang for name in names for lang in of[name]}
    for name in names:
        texts[name].parent.mkdir(parents=True, exist_ok=True)
        texts[name].write_text(INPUTS[name].text(args.set, drawn_from(commit, name)))
        for lang in of[name]:
            to = exe[name, lang]
            subprocess.run(build[lang](GATE / name, to), check=True, cwd=to.parent)
        said = {lang: once(exe[name, lang], texts[name])[1] for lang in of[name]}
        for lang in of[name]:
            if said[lang] != said[langs[-1]]:
                sys.exit(f"{name}: {lang} and {langs[-1]} print different results")
        print(f"{name} built", file=sys.stderr)
    times: Times = {name: {lang: [] for lang in of[name]} for name in names}
    order = list(exe)
    for _ in range(1 if args.callgrind else args.runs):
        random.shuffle(order)
        for name, lang in order:
            if args.callgrind:
                took = instructions(exe[name, lang], texts[name]) / 1e6
            else:
                took = once(exe[name, lang], texts[name])[0] * 1000
            times[name][lang].append(took)
    made = setting(args, found, {x: build[x] for x in dict.fromkeys(sum(of.values(), []))})
    print(json.dumps(made, indent=1), file=sys.stderr)
    unit = "M instructions" if args.callgrind else "ms"
    print(report(times, langs, unit))
    if {"yan", "rust"} <= set(langs) and any(FAST in row for row in times.values()):
        print(f"\n{with_fast_hash(times, unit)}")
    if args.json:
        args.json.write_text(json.dumps(made | {"times": times}) + "\n")


if __name__ == "__main__":
    main()
