"""Build the LLVM generator and put it beside `yan`, where `yan build --release` runs it (RFC 0242).

uv run python -m tools.llvm_gen [--yan target/release/yan]

The generator is `selfhost/llvm`, a Yan program that the given `yan` compiles. The LLVM it loads is
the one of `tools.llvm_probe`: `YAN_LLVM`, or on Linux the shared library of the Rust toolchain. A
`yan` with no generator beside it makes release builds with Cranelift.

On Linux a release build optimizes the program and the runtime together (RFC 0242 D3, D6), so the
runtime as bitcode, `libyan_rt_lto.a`, and the toolchain's `ld.lld` are put there too. So are its
`llvm-profdata` and `libyan_profile.a`, for builds that count and profiles (RFC 0277). So is
`libyan_rt_wasm32.a`, the runtime of a program with no operating system (RFC 0242 D8), once
`tools.wasm_rt` has shown that it asks the module's host for nothing, and `libyan_rt_board.a`, the
same for an x86-64 host (RFC 0256).
"""

import argparse
import os
import platform
import shutil
import subprocess
import sys
import tomllib
from pathlib import Path

from tools import board_rt, llvm_probe, wasm_rt

NAME = "yan-cg-llvm"


def put_lto_beside(at: Path) -> None:
    """Build the runtime as bitcode and put it into `at`, with the linker that reads it."""
    target = llvm_probe.ROOT / "target/lto"
    # Small modules, since the linker builds them in parallel and keeps each one for later builds.
    flags = "-Clinker-plugin-lto -Ccodegen-units=64"
    env = {**os.environ, "RUSTFLAGS": flags, "CARGO_TARGET_DIR": str(target)}
    argv = ["cargo", "build", "--release", "--locked", "-p", "yan-rt"]
    subprocess.run(argv, cwd=llvm_probe.ROOT, env=env, check=True)
    shutil.copy2(target / "release/libyan_rt.a", at / "libyan_rt_lto.a")
    told = subprocess.run(
        ["rustc", "--print", "target-libdir"],
        cwd=llvm_probe.ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    libs = Path(told.stdout.strip())
    bins = libs.parent / "bin"
    for name, tool in {"ld.lld": "rust-lld", "llvm-profdata": "llvm-profdata"}.items():
        link = at / name
        link.unlink(missing_ok=True)
        link.symlink_to(bins / tool)
    # The part of LLVM's runtime that writes a profile (RFC 0277).
    (profiler,) = libs.glob("libprofiler_builtins-*.rlib")
    shutil.copy2(profiler, at / "libyan_profile.a")


def put_beside(yan: Path) -> Path:
    """Build the generator and link its LLVM into the directory of `yan`."""
    at = yan.resolve().parent
    pin = tomllib.loads((llvm_probe.PACKAGE / "llvm.toml").read_text(encoding="utf-8"))
    lib = llvm_probe.library(pin["llvm"]["version"])
    link = at / f"libLLVM{'.dylib' if lib.suffix == '.dylib' else '.so'}"
    link.unlink(missing_ok=True)
    link.symlink_to(lib)
    if sys.platform == "linux":
        put_lto_beside(at)
        shutil.copy2(wasm_rt.build(), at / "libyan_rt_wasm32.a")
        if platform.machine() == "x86_64":
            shutil.copy2(board_rt.build(), at / board_rt.NAME)
    source = str(llvm_probe.PACKAGE / "src/llc.yn")
    subprocess.run([str(yan), "build", source, "-o", str(at / NAME)], check=True)
    return at / NAME


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=llvm_probe.ROOT / "target/release/yan")
    print(put_beside(ap.parse_args().yan))
    return 0


if __name__ == "__main__":
    sys.exit(main())
