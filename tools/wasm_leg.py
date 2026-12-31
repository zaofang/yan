"""The programs of the suite as WebAssembly modules that import nothing (23, RFC 0242 D8).

A program is made a package for platform `freestanding` whose `main` calls the program's, with
`Global` as its allocator and an `Io` that keeps the output in the module's memory (`tools/wasm`).
Node runs the module, and what it left there is compared with the interpreter.

A program that needs more than the `core` and `alloc` tiers, or a capability other than `alloc` and
`io`, is out of the target's scope: the checker says so, with E320 and E301.
"""

import json
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent / "wasm"
TARGET = "wasm32-freestanding"
TIMEOUT = 120

PACKAGE = """package: Package = Package(
    name="@conf/wasm",
    version="0.1.0",
    yan="1.x",
    platform="freestanding",
    abort="ffi.host.stop",
    edition="next",
    allow_ffi=["@conf/wasm"],
)
"""
# The `main` that each surface gets in place of the program's own, which becomes `program`.
MAIN = {
    ".yn": """
main() =
  with alloc = Global()
    with io = ffi.host.keep()
      program(){fails}
""",
    ".yag": """

def main():
    with alloc = Global():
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
# The programs that the leg does not run, each with the reason.
LEFT_OUT = {
    "conformance/yn/run/ffi/alloc_handler_serves_actors.yn": (
        "an actor outside the root module has no handlers (#4818)"
    ),
    "conformance/yn/run/ffi/allocator_out_of_memory.yn": (
        "it prints where its allocator has no block to give, and `host.yn` takes one to print"
    ),
    "conformance/yn/run/ffi/pointer_layout.yn": "it prints the size of a pointer",
    "conformance/yn/run/ffi/sum_layout_in_memory.yn": "it prints the bytes of a pointer",
}
OUT_OF_SCOPE = re.compile(r"^(E301|E320) ", re.M)


@dataclass(frozen=True)
class Ran:
    """What a program printed, its exit status and the first line of its panic. The status is none
    for a `main` that failed, since the module has no platform to choose one."""

    stdout: str
    exit: int | None
    panic: str


def package(source: Path, at: Path, fails: bool = False) -> Path:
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
    (at / "ffi/host.yn").write_text((HERE / "host.yn").read_text(encoding="utf-8"))
    (at / "package.yag").write_text(PACKAGE)
    # The root module keeps its name, which a program can print.
    root = at / f"src/{re.sub('_+', '_', source.stem)}{kind}"
    root.parent.mkdir(exist_ok=True)
    call = MAIN[kind].replace("{fails}", " else e -> ffi.host.failed()" if fails else "")
    if source.parent.name == "ffi":
        # An `ffi` program is a module of its own, beside the root one.
        text = re.sub(re.escape(NAMED[kind]), "pkg " + NAMED[kind], text, count=1)
        (at / f"ffi/case{kind}").write_text(text, encoding="utf-8")
        text, call = "", call.replace("program(", "ffi.case.program(")
    root.write_text(text + call, encoding="utf-8")
    return root


def build(yan: Path, main: Path, module: Path) -> str:
    """What `yan build` says when it makes no module, or nothing."""
    argv = [str(yan), "build", "--release", "--target", TARGET, str(main), "-o", str(module)]
    built = subprocess.run(argv, capture_output=True, text=True, cwd=main.parent.parent)
    return "" if built.returncode == 0 else built.stdout + built.stderr or "no module"


def result(yan: Path, source: Path, at: Path) -> Ran | str | None:
    """What the program at `source` does, why it is not built, or nothing out of scope."""
    module = at / "program.wasm"
    said = build(yan, package(source, at), module)
    if "E315" in said:
        said = build(yan, package(source, at, fails=True), module)
    if OUT_OF_SCOPE.search(said):
        return None
    return said or run(module)


def run(module: Path) -> Ran:
    argv = ["node", str(HERE / "run.mjs"), str(module)]
    try:
        out = subprocess.run(argv, capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        return Ran("", -1, f"timeout after {TIMEOUT}s")
    if out.returncode != 0:
        return Ran("", -1, out.stderr)
    left = json.loads(out.stdout)
    if left["end"] == "fail":
        return Ran(left["out"], None, "")
    if left["end"] is not None:
        kind, message = left["end"].split("\n", 1)
        return Ran(left["out"], 101, f"panic({kind}): {message}")
    # No handler runs once the stack is used up (R1619).
    if left["trap"] is not None:
        return Ran(left["out"], 101, f"panic(stack): {left['trap']}")
    return Ran(left["out"], 0, "")
