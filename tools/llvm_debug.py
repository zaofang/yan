"""What a debugger finds in a release build (18.7, #4717).

uv run python -m tools.llvm_debug [--yan target/release/yan]

Builds a program of two modules through LLVM and through Cranelift. In both, the code of each
function must name the lines of its own file and set up a frame, and `gdb`, where there is one,
must stop on a line of the second module and name every caller with its line. The same package in
another directory must give the same bytes (19.5, #4783). The generator is built beside a copy of
`yan`, so the given one stays as it is.
"""

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from tools import llvm_gen

ROOT = Path(__file__).resolve().parent.parent

MANIFEST = """\
package: Package = Package(
    name="@yan/seen",
    version="0.1.0",
    edition="next",
    yan="1.x",
    platform="cli",
    capabilities=["io", "env"],
)
"""
MAIN = """\
main() uses io, env =
  let n = len(env.args()) + 3
  io.print("\\(deep.sums(n))")
"""
DEEP = """\
pkg sums(n: int) -> int uses io =
  if n == 0
    io.print("the last")
    return 7
  let rest = sums(n - 1)
  rest * 3 + n
"""
# The first instruction that makes the stack pointer the frame pointer.
FRAME = {"x86_64": r"mov +%rsp,%rbp", "aarch64": r"mov\s+x29, sp|add\s+x29, sp"}
LAST = r"#0 .*sums \(.*?\) at \S*deep\.yn:3\n"
CALLERS = r".*sums \(.*?\) at \S*deep\.yn:5\n" * 3 + r".* main \(.*?\) at \S*main\.yn:3\n"


def run(*argv: str | Path, cwd: Path) -> str:
    done = subprocess.run(argv, cwd=cwd, capture_output=True, text=True)
    if done.returncode:
        sys.exit(f"{argv[0]}: {done.stdout[-2000:]}{done.stderr[-2000:]}")
    return done.stdout


def wrong(exe: Path) -> list[str]:
    """What the code of `sums` and `main` lacks."""
    code = run("objdump", "-d", "-l", "--no-show-raw-insn", exe, cwd=exe.parent)
    bodies = dict(re.findall(r"^\w+ <(yan\.\d+\.\S+)>:\n(.*?)(?=^$|\Z)", code, re.M | re.S))
    out = []
    for name, file, lines in (("deep.sums", "deep.yn", {2, 3, 5, 6}), ("main", "main.yn", {2, 3})):
        found = [b for k, b in bodies.items() if k.split(".", 2)[2] == name]
        if len(found) != 1:
            out.append(f"{len(found)} functions `{name}`")
            continue
        seen = {int(n) for n in re.findall(rf"/{re.escape(file)}:(\d+)", found[0])}
        if not lines <= seen:
            out.append(f"`{name}` has code for lines {sorted(seen)} of {file}, not all of {lines}")
        if not re.search(FRAME[platform.machine()], found[0]):
            out.append(f"`{name}` sets up no frame")
    return out


def stops(exe: Path) -> list[str]:
    argv = ["gdb", "-batch", "-ex", "break deep.yn:3", "-ex", "run", "-ex", "bt", str(exe)]
    said = subprocess.run(argv, cwd=exe.parent, capture_output=True, text=True).stdout
    return [] if re.search(LAST + CALLERS, said) else [f"gdb said:\n{said}"]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    given = ap.parse_args().yan.resolve()
    debugger = shutil.which("gdb") is not None
    bad = []
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t).resolve()
        files = {"package.yag": MANIFEST, "src/main.yn": MAIN, "src/deep.yn": DEEP}
        places = [tmp / "here", tmp / "over/there"]
        for place in places:
            (place / "src").mkdir(parents=True)
            for name, text in files.items():
                (place / name).write_text(text, encoding="utf-8")
        for backend in ("cranelift", "llvm"):
            at = tmp / backend
            at.mkdir()
            yan = at / "yan"
            shutil.copy2(given, yan)
            os.symlink(given.parent / "libyan_rt.a", at / "libyan_rt.a")
            if backend == "llvm":
                llvm_gen.put_beside(yan)
            for place in places:
                run(yan, "build", "--release", "src/main.yn", "-o", place / "main", cwd=place)
            exes = [place / "main" for place in places]
            problems = wrong(exes[0]) + (stops(exes[0]) if debugger else [])
            if exes[0].read_bytes() != exes[1].read_bytes():
                problems.append("the build depends on the directory of its sources")
            bad += [f"{backend}: {p}" for p in problems]
    print("\n".join(bad) or f"llvm_debug: agree{'' if debugger else ', with no gdb to stop them'}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
