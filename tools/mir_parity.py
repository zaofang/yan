"""The MIR reader written in Yan agrees with the Rust one (RFC 0242, #4712).

uv run python -m tools.mir_parity [--yan target/release/yan] [--interpreter]

The MIR text of every program that `tools.mirsweep` lowers, and texts made from each by small
changes, go through `selfhost/llvm` and through `crates/yan-mir/examples/mir_dump.rs`. Both print
the text again and what the validator finds, or the line at which it is no MIR, and must print the
same bytes; the text of a program must also come back as it was. The Yan one runs as native code and
must leave nothing allocated; `--interpreter` runs it on the smallest texts under `yan run` too.
"""

import argparse
import random
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from tools import nativelive, selfhost_parity

ROOT = selfhost_parity.ROOT
MAIN = "selfhost/llvm/src/main.yn"
TOKENS = r"""
%0 %1 %7 %4000 bb0 bb1 bb99 fn0 fn1 fn999 cfn0 s0 s999 () 0 -1 7 1.5 -0.0 1e300 1e16 1.25e-7 inf
-inf nan:0x7ff8000000000001 nan:0x1 true false i64 u8 i65 f64 bool unit ptr copy ret jump br
switch panic par suspend task_end unwind call rt.concat rt.print rt.nope move load store addr
i64.add i64.add_checked i64.nope i8.wrap_as.u16 ptr.with ptr.root retag.unique.protected
retag.cell atomic.add.i64 atomic.cas.u32 relaxed seq_cst fence arm.enter arm.fork freeze thaw
list [0] [+4:4] [+4:8/4] [+0:3] @3 , ( ) [ ] = : -> { } msg else join inout unsafe pin local "a"
"\n" "\x41" "\u{1F600}" "\u{d800}" "\q" "\01" 170141183460469231731687303715884105727
170141183460469231731687303715884105728 -170141183460469231731687303715884105728 4294967296
""".split()  # noqa: SIM905


def mir_text(yan: str, program: str) -> bytes:
    """The MIR text of `program`, empty when it does not lower."""
    try:
        r = subprocess.run(
            [yan, "view", "--as", "mir", str(ROOT / program)],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=60,
            cwd=ROOT,
        )
    except subprocess.TimeoutExpired:
        return b""
    return r.stdout if r.returncode == 0 and r.stdout.startswith(b"mir ") else b""


KINDS = re.compile(
    r"%\d+|\bbb\d+|\bs\d+\b|\bc?fn\d+|\b[iu](?:8|16|32|64)\b|\bf(?:32|64)\b|(?<![\w%.:+-])-?\d+\b"
)


def kind(token: str) -> str:
    """What `token` can stand for: a number, or what its letters say, with every scalar type one."""
    word = token.rstrip("0123456789")
    return "i" if word in ("i", "u", "f") else word.removeprefix("-")


def swapped(text: str, rng: random.Random) -> str:
    """`text` with one or two of its locals, blocks, functions, types or numbers replaced by
    another of the same kind: most still read, and the validator has to find what is wrong."""
    for _ in range(rng.randint(1, 2)):
        found = list(KINDS.finditer(text))
        if not found:
            break
        m = rng.choice(found)
        same = [o[0] for o in found if kind(o[0]) == kind(m[0]) and o[0] != m[0]]
        text = text[: m.start()] + rng.choice(same or [m[0]]) + text[m.end() :]
    return text


def changed(text: str, rng: random.Random) -> str:
    """`text` with one to three small changes: a token replaced, put in or taken out, a line taken
    out, doubled or swapped with the next."""
    lines = text.split("\n")
    for _ in range(rng.randint(1, 3)):
        i = rng.randrange(len(lines))
        words = lines[i].split(" ")
        k = rng.randrange(len(words))
        match rng.randrange(8):
            case 0 | 1 | 2:
                words[k] = rng.choice(TOKENS) + ("," if words[k].endswith(",") else "")
                lines[i] = " ".join(words)
            case 3:
                words.insert(k, rng.choice(TOKENS))
                lines[i] = " ".join(words)
            case 4:
                del words[k]
                lines[i] = " ".join(words)
            case 5:
                del lines[i]
            case 6:
                lines.insert(i, lines[i])
            case 7 if i + 1 < len(lines):
                lines[i], lines[i + 1] = lines[i + 1], lines[i]
            case _:
                at = rng.randrange(len(lines[i]) + 1)
                lines[i] = lines[i][:at] + rng.choice(' ,()[]"%@:.\\0a\t') + lines[i][at + 1 :]
        if not lines:
            break
    return "\n".join(lines)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--changes", type=int, default=4, help="changed texts for each program")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--only", default="", help="substring filter on program paths")
    ap.add_argument("--interpreter", action="store_true")
    args = ap.parse_args()
    yan = str(args.yan.resolve())
    must, run = selfhost_parity.must, selfhost_parity.run
    must(["cargo", "build", "--release", "--locked", "-p", "yan-mir", "--example", "mir_dump"])
    dump = str(ROOT / "target/release/examples/mir_dump")
    programs = [p for p, _ in nativelive.programs() if args.only in p]
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        exe = str(Path(tmp) / "mir")
        must([yan, "build", str(ROOT / MAIN), "-o", exe])
        texts = [t for t in pool.map(lambda p: mir_text(yan, p), programs) if t]
        rng = random.Random(args.seed)
        files = []
        for i, t in enumerate(texts):
            changes = [changed, swapped] * args.changes
            made = [f(t.decode(), rng).encode() for f in changes[: args.changes]]
            for k, x in enumerate([t, *made]):
                files.append(Path(tmp) / f"{i}.{k}.mir")
                files[-1].write_bytes(x)
        errors = []
        # `mir_dump` ends the text of a program with an empty line, before what the validator finds.
        for i, t in enumerate(texts):
            path = str(files[i * (args.changes + 1)])
            if not must([dump, path]).startswith(f"file {path}\n".encode() + t):
                errors.append(f"{path}: the Rust reader prints another text")
        batches = [[str(f) for f in files[i :: args.jobs]] for i in range(args.jobs)]

        def native(batch: list[str]) -> list[str]:
            r = run([exe, *batch], YAN_REPORT_LIVE="1")
            found = selfhost_parity.differs("native", r.stdout, must([dump, *batch]))
            if r.returncode != 0 or not r.stderr.startswith(b"live: 0"):
                found.append(f"native: exit {r.returncode}, {r.stderr.decode()[:300]}")
            return found

        errors += [e for es in pool.map(native, batches) for e in es]
        small = [str(f) for f in sorted(files, key=lambda f: f.stat().st_size)[:60]]
        if args.interpreter:
            got = run([yan, "run", str(ROOT / MAIN), "--", *small]).stdout
            errors += selfhost_parity.differs("interpreter", got, must([dump, *small]))
        said = must([dump, *map(str, files)]).decode().split("\n")
    codes = Counter(m[0] for line in said if (m := re.match(r"I1\d\d\b", line)))
    print(f"mir_parity: {len(texts)} programs, {len(files)} texts, {len(errors)} differences")
    print(", ".join(f"{c} {n}" for c, n in sorted(codes.items())))
    print("\n".join(errors))
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
