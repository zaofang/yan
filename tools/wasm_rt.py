"""Build the runtime of a program with no operating system, for WebAssembly (R320, RFC 0242 D8).

uv run python -m tools.wasm_rt

It is `yan-rt` without its `hosted` feature. A module that links it imports nothing, so everything
the runtime exports is linked into one module here, and an import of that module is an error.
"""

import os
import subprocess
import sys
from pathlib import Path

from tools import llvm_probe

TARGET = "wasm32-unknown-unknown"
IMPORT = 2
EXPORT = 7


def number(b: bytes, at: int) -> tuple[int, int]:
    """The LEB128 number at `at`, and where it ends."""
    n = shift = 0
    while True:
        n |= (b[at] & 0x7F) << shift
        shift += 7
        at += 1
        if b[at - 1] < 0x80:
            return n, at


def count(module: bytes, section: int) -> int:
    """How many entries `section` of a module has."""
    if module[:8] != b"\0asm\1\0\0\0":
        raise ValueError("not a WebAssembly module")
    at = 8
    while at < len(module):
        kind = module[at]
        size, at = number(module, at + 1)
        if kind == section:
            return number(module, at)[0]
        at += size
    return 0


def build() -> Path:
    """The runtime as an archive, after the check of its imports."""
    out = llvm_probe.ROOT / "target/bare"
    env = {**os.environ, "CARGO_TARGET_DIR": str(out)}
    argv = ["cargo", "rustc", "--release", "--locked", "-p", "yan-rt", "--lib"]
    argv += [
        "--no-default-features",
        "--features",
        "bare",
        "--target",
        TARGET,
        "--crate-type",
        "staticlib,cdylib",
    ]
    subprocess.run(argv, cwd=llvm_probe.ROOT, env=env, check=True)
    made = out / TARGET / "release"
    module = (made / "yan_rt.wasm").read_bytes()
    if n := count(module, IMPORT):
        raise SystemExit(f"the runtime for {TARGET} imports {n} names")
    print(f"{count(module, EXPORT)} exports and no import, {len(module)} bytes")
    return made / "libyan_rt.a"


if __name__ == "__main__":
    build()
    sys.exit(0)
