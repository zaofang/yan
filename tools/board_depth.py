"""Check the stack depth that `yan build` gives for programs without an operating system (17.1,
R321): programs with call graphs made at random, on an x86-64 Linux host.

uv run python -m tools.board_depth [--yan target/release/yan] [--count 20] [--level release]

Every instruction of a run is stepped through, so its depth is exact, and no run may go deeper than
the figure. In half of the programs every call is made, so the run takes the deepest path, and the
figure of a debug build has to be its depth. In the others a value chooses each call. A release
build merges most of the functions, so there a panic of the runtime can go deeper.
"""

import argparse
import random
import re
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from tools.board_run import run

ROOT = Path(__file__).resolve().parents[1]
BOUND = re.compile(r": (\d+) bytes of stack at most$", re.M)
# A function that calls nothing may keep this much beneath the stack pointer, where stepping does
# not see it.
BENEATH = 128
# How many functions of a program call nothing.
LEAVES = 5
PACKAGE = """package: Package = Package(
    name="@conf/depth",
    version="0.1.0",
    yan="1.x",
    profile="embedded",
    abort="depth.stop",
    edition="next",
)
"""


def function(at: int, last: int, every: bool, rng: random.Random) -> str:
    """Function `at` of `last`: it keeps some values over its calls of later functions. The last
    ones call nothing."""
    kept = rng.randint(1, 120)
    lines = [f"f{at}(a: u64, b: u64) -> u64 =", "  let x0 = a ^ b"]
    lines += [f"  let x{i} = (x{i - 1} & b) ^ {rng.getrandbits(40)}" for i in range(1, kept)]
    value = "x0"
    if at < last - LEAVES:
        passed = f"(x0, x{rng.randrange(kept)})"
        near, far, leaf = at + 1, rng.randint(at + 1, last - 1), rng.randrange(last - LEAVES, last)
        call = f"f{near if every else far}{passed}"
        if not every:
            call = f"if (x0 & {1 << rng.randrange(8)}) == 0 then {call} else f{near}{passed}"
        lines += [f"  let r0 = f{leaf}{passed}", f"  let r1 = {call}", "  let r2 = r0 ^ r1"]
        value = "r2"
    for i in range(kept):
        lines.append(f"  let y{i} = ({value} & x{i}) ^ {rng.getrandbits(40)}")
        value = f"y{i}"
    return "\n".join([*lines, f"  {value}", ""])


def program(every: bool, rng: random.Random) -> str:
    last = rng.randint(40, 70)
    parts = [function(at, last, every, rng) for at in range(last)]
    # The runtime works this one out, so an optimiser can't run the program in its place.
    made = f"math.to_bits(math.exp({rng.random()}))"
    main = (
        f"main() =\n  let a = {made}\n  let r = f0(a, a ^ {rng.getrandbits(40)})\n  assert r != 1\n"
    )
    stop = "pkg stop(kind: str, message: str) =\n  ()\n"
    return "\n".join([*parts, stop, main])


def check(yan: Path, seed: int, level: str) -> str | None:
    """What is wrong with the figure of the program made from `seed`, if anything is."""
    flags = ["--release"] if level == "release" else []
    every = seed % 2 == 0
    with tempfile.TemporaryDirectory() as tmp:
        at = Path(tmp)
        (at / "src").mkdir()
        (at / "package.yag").write_text(PACKAGE)
        (at / "src/depth.yn").write_text(program(every, random.Random(seed)))
        argv = [str(yan), "build", *flags, "src/depth.yn", "-o", "program"]
        built = subprocess.run(argv, cwd=at, capture_output=True, text=True)
        found = BOUND.search(built.stdout)
        if found is None:
            return f"seed {seed} at level {level}: no figure\n{built.stdout}{built.stderr}"
        bound, depth = int(found[1]), run(at / "program", depth=True).depth
    exact = every and level == "debug"
    if depth > bound or (exact and depth + BENEATH < bound):
        return f"seed {seed} at level {level}: {bound} bytes at most, and a run took {depth}"
    return None


def wrong(yan: Path, count: int, levels: list[str], jobs: int) -> list[str]:
    """What is wrong with the figures of `count` programs at each of `levels`."""
    yan = yan.resolve()
    each = [(seed, level) for level in levels for seed in range(count)]
    with ThreadPoolExecutor(jobs) as pool:
        return [w for w in pool.map(lambda s: check(yan, *s), each) if w]


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    ap.add_argument("--count", type=int, default=20)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--level", choices=["debug", "release"], default="debug")
    args = ap.parse_args()
    found = wrong(args.yan, args.count, [args.level], args.jobs)
    print("\n".join(found))
    print(f"{args.count} programs at level {args.level}, {len(found)} with a wrong stack depth")
    return 1 if found else 0


if __name__ == "__main__":
    raise SystemExit(main())
