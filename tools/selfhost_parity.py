"""The Yan Core reader written in Yan agrees with the Rust one (R1044, #1505).

uv run python -m tools.selfhost_parity [--yan target/release/yan] [--interpreter]

Each program of selfhost/s0 is built and run over the Yan Core conformance files and the edge
files beside it. It must exit 0, leave nothing allocated, and print, byte for byte, what the Rust
reader prints (the examples of crates/yan-core). `--interpreter` runs each under `yan run` too,
which takes minutes. Needs `target/release/yan` and `libyan_rt.a` beside it.
"""

import argparse
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
S0 = "selfhost/s0"
DIRS = ["conformance/yir", f"{S0}/lex_edge", f"{S0}/parse_edge"]
# Every form of the grammar that the conformance files do not reach.
FORMS = f"{S0}/parse_edge/all_forms.yir"
LEX, PARSE, PRINT = "core_lex.yn", "core_parse.yn", "core_print.yn"
# Each program: its files (one source text, as they lie outside a package) and the Rust example it
# agrees with. `core_main.yn` walks the directories itself and checks that what it prints reads
# back the same.
PROGRAMS = [
    (["core_lex_main.yn", LEX], "lex_dump"),
    (["core_parse_main.yn", LEX, PARSE], "parse_dump"),
    (["core_main.yn", LEX, PARSE, PRINT], "print_dump"),
]


def run(argv: list[str], **env: str) -> subprocess.CompletedProcess[bytes]:
    return subprocess.run(argv, cwd=ROOT, capture_output=True, env={**os.environ, **env})


def must(argv: list[str]) -> bytes:
    r = run(argv)
    if r.returncode != 0:
        sys.exit(f"{argv[0]} failed:\n{r.stdout.decode()}{r.stderr.decode()}")
    return r.stdout


def differs(what: str, got: bytes, want: bytes) -> list[str]:
    if got == want:
        return []
    pairs = zip(got.splitlines() + [b""], want.splitlines() + [b""], strict=False)
    n, (g, w) = next(((n, p) for n, p in enumerate(pairs, 1) if p[0] != p[1]), (0, (b"", b"")))
    return [f"{what}, line {n}: printed {g.decode()[:200]!r}, Rust {w.decode()[:200]!r}"]


def check(yan: str, parts: list[str], example: str, interpreter: bool, tmp: Path) -> list[str]:
    name = parts[0]
    source, exe = tmp / name, tmp / name.removesuffix(".yn")
    source.write_text("".join((ROOT / S0 / p).read_text(encoding="utf-8") for p in parts), "utf-8")
    must([yan, "build", str(source), "-o", str(exe)])
    files = sorted(str(f.relative_to(ROOT)) for d in DIRS for f in (ROOT / d).rglob("*.yir"))
    args = DIRS if name == "core_main.yn" else files
    native = run([str(exe), *args], YAN_REPORT_LIVE="1")
    if args is DIRS:
        files = [s[5:].decode() for s in native.stdout.splitlines() if s.startswith(b"file ")]
    want = must([str(ROOT / "target/release/examples" / example), *files])
    errors = differs(f"{name}, native", native.stdout, want)
    if f"file {FORMS}\ndiag ".encode() in want:
        errors.append(f"{FORMS} is not valid Yan Core, so its forms are not compared")
    if native.returncode != 0 or not native.stderr.startswith(b"live: 0"):
        errors.append(f"{name}, native: exit {native.returncode}, {native.stderr.decode()[:300]}")
    if interpreter:
        out = run([yan, "run", str(source), "--", *args])
        errors += differs(f"{name}, interpreter", out.stdout, want)
        if out.returncode != 0:
            errors.append(f"{name}, interpreter: exit {out.returncode}")
    print(f"{name}: {len(files)} files, {'differs' if errors else 'as the Rust reader'}")
    return errors


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    ap.add_argument("--interpreter", action="store_true")
    args = ap.parse_args()
    must(["cargo", "build", "--release", "--locked", "-p", "yan-core", "--examples"])
    yan = str(args.yan.resolve())
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor() as pool:
        errors = sum(
            pool.map(lambda p: check(yan, p[0], p[1], args.interpreter, Path(tmp)), PROGRAMS),
            start=[],
        )
    print("\n".join(errors))
    return bool(errors)


if __name__ == "__main__":
    sys.exit(main())
