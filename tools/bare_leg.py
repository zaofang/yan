"""The programs of the suite for machines without an operating system (23, RFC 0242 D8, RFC 0256):
as WebAssembly modules that import nothing, and as executables for an x86-64 Linux host that need
no library.

A program is made a package for platform `freestanding` whose `main` calls the program's, with an
allocator and an `Io` that keeps the output in the machine's memory (`tools/wasm`, `tools/board`).
What it left there is compared with the interpreter.

A program that needs more than the `core` and `alloc` tiers, or a capability other than `alloc` and
`io`, is out of scope: the checker says so, with E320 and E301. So is one that the profile
`embedded` refuses, which holds of the executables. `yan build` gives each of those its greatest
stack depth (R321), and no run may go deeper.
"""

import json
import re
import subprocess
import sys
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
TIMEOUT = 120

PACKAGE = """package: Package = Package(
    name="@conf/bare",
    version="0.1.0",
    yan="1.x",
    {kind},
    abort="ffi.host.stop",
    edition="next",
    allow_ffi=["@conf/bare"],
)
"""
# The `main` that each surface gets in place of the program's own, which becomes `program`.
MAIN = {
    ".yn": """
main() =
  with alloc = {alloc}()
    with io = ffi.host.keep()
      program(){fails}
""",
    ".yag": """

def main():
    with alloc = {alloc}():
        with io = ffi.host.keep():
            program(){fails}
""",
}
# The line that `main` starts with.
STARTS = {
    ".yn": re.compile(r"^(?:pub |pkg )?main\((?P<rest>.*)$", re.M),
    ".yag": re.compile(r"^(?:pub |pkg )?def main\((?P<rest>.*)$", re.M),
}
NAMED = {".yn": "program(", ".yag": "def program("}
# The programs that no machine here runs, each with the reason.
LEFT_OUT = {
    "conformance/yn/run/ffi/alloc_handler_serves_actors.yn": (
        "an actor outside the root module has no handlers (#4818)"
    ),
    "conformance/yn/run/ffi/allocator_out_of_memory.yn": (
        "it prints where its allocator has no block to give, and `host.yn` takes one to print"
    ),
}
WASM_LEFT_OUT = {
    **LEFT_OUT,
    "conformance/yn/run/ffi/pointer_layout.yn": "it prints the size of a pointer",
    "conformance/yn/run/ffi/sum_layout_in_memory.yn": "it prints the bytes of a pointer",
}
OUT_OF_SCOPE = re.compile(r"^E3(01|20) |not supported yet: a call of a foreign function", re.M)
# A program whose stack depth has no limit that `yan build` can show (R321).
UNBOUND = "no stack bound"
BOUND = re.compile(r": (\d+) bytes of stack at most$", re.M)


@dataclass(frozen=True)
class Ran:
    """What a program printed, its exit status and the first line of its panic. The status is none
    for a `main` that failed, since the module has no platform to choose one."""

    stdout: str
    exit: int | None
    panic: str


@dataclass(frozen=True)
class Machine:
    """One kind of machine without an operating system."""

    name: str
    # What its package says of it, its handler of `alloc`, and its module `ffi.host`.
    kind: str
    alloc: str
    host: Path
    build: tuple[str, ...]
    left_out: dict[str, str]
    run: Callable[[Path, int | None], Ran]


def package(on: Machine, source: Path, at: Path, fails: bool = False) -> Path:
    """Writes the package of the program at `source`, whose `main` may fail with no `fail` in its
    header where `fails`, into `at`, and gives its root module."""
    kind = source.suffix
    text = source.read_text(encoding="utf-8")
    start = STARTS[kind].search(text)
    if start is None:
        raise ValueError(f"{source}: no main")
    text = text[: start.start()] + NAMED[kind] + start["rest"] + text[start.end() :]
    # A lone file is not a package, so nothing of it is public.
    text = re.sub(r"^pub ", "pkg ", text, flags=re.M)
    fails = fails or re.search(r"\bfail\b", start["rest"]) is not None
    (at / "ffi").mkdir(exist_ok=True)
    (at / "ffi/host.yn").write_text(on.host.read_text(encoding="utf-8"))
    (at / "package.yag").write_text(PACKAGE.format(kind=on.kind))
    # The root module keeps its name, which a program can print.
    root = at / f"src/{re.sub('_+', '_', source.stem)}{kind}"
    root.parent.mkdir(exist_ok=True)
    call = MAIN[kind].format(alloc=on.alloc, fails=" else e -> ffi.host.failed()" if fails else "")
    if source.parent.name == "ffi":
        # An `ffi` program is a module of its own, beside the root one.
        text = re.sub(re.escape(NAMED[kind]), "pkg " + NAMED[kind], text, count=1)
        (at / f"ffi/case{kind}").write_text(text, encoding="utf-8")
        text, call = "", call.replace("program(", "ffi.case.program(")
    root.write_text(text + call, encoding="utf-8")
    return root


def build(on: Machine, yan: Path, main: Path, made: Path) -> tuple[bool, str]:
    """Whether `yan build` makes a program, and what it says."""
    argv = [str(yan), "build", *on.build, str(main), "-o", str(made)]
    built = subprocess.run(argv, capture_output=True, text=True, cwd=main.parent.parent)
    return built.returncode == 0, built.stdout + built.stderr


def result(on: Machine, yan: Path, source: Path, at: Path) -> Ran | str | None:
    """What the program at `source` does, why it is not built (`UNBOUND` for one of no stack bound),
    or nothing out of scope."""
    made = at / "program"
    is_made, said = build(on, yan, package(on, source, at), made)
    if "E315" in said:
        is_made, said = build(on, yan, package(on, source, at, fails=True), made)
    if is_made:
        most = BOUND.search(said)
        return on.run(made, int(most[1]) if most else None)
    if OUT_OF_SCOPE.search(said):
        return None
    return UNBOUND if re.search(r"^E321 ", said, re.M) else said or "no program"


def ran(out: str, end: str | None, status: int | None) -> Ran:
    """What a program did that left `out` and, where its end is no plain one, `end`."""
    if end == "fail":
        return Ran(out, None, "")
    if end is not None:
        kind, message = end.split("\n", 1)
        return Ran(out, 101, f"panic({kind}): {message}")
    return Ran(out, status, "")


def run_module(module: Path, _: int | None) -> Ran:
    argv = ["node", str(HERE / "wasm/run.mjs"), str(module)]
    try:
        out = subprocess.run(argv, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return Ran("", -1, f"timeout after {TIMEOUT}s")
    if out.returncode != 0:
        return Ran("", -1, out.stderr)
    left = json.loads(out.stdout)
    # No handler runs once the stack is used up (R1619).
    if left["trap"] is not None and left["end"] is None:
        return Ran(left["out"], 101, f"panic(stack): {left['trap']}")
    return ran(left["out"], left["end"], 0)


def run_executable(program: Path, most: int | None) -> Ran:
    """What `program` does, which may go `most` bytes deep."""
    argv = [sys.executable, "-m", "tools.board_run", str(program)]
    try:
        out = subprocess.run(argv, capture_output=True, text=True, timeout=TIMEOUT, cwd=HERE.parent)
    except subprocess.TimeoutExpired:
        return Ran("", -1, f"timeout after {TIMEOUT}s")
    if out.returncode != 0:
        return Ran("", -1, out.stderr)
    left = json.loads(out.stdout)
    if most is None or left["depth"] > most:
        return Ran("", -1, f"{left['depth']} bytes of stack, and `yan build` said {most} at most")
    return ran(left["out"] or "", left["end"], left["status"])


WASM = Machine(
    name="wasm",
    kind='platform="freestanding"',
    alloc="Global",
    host=HERE / "wasm/host.yn",
    build=("--release", "--target", "wasm32-freestanding"),
    left_out=WASM_LEFT_OUT,
    run=run_module,
)
BOARD = Machine(
    name="board",
    kind='profile="embedded"',
    alloc="ffi.host.Ram",
    host=HERE / "board/board.yn",
    build=("--release",),
    left_out=LEFT_OUT,
    run=run_executable,
)
MACHINES = {m.name: m for m in (WASM, BOARD)}
