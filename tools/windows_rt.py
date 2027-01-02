"""Build the runtime of a program for Windows, and put it and what such a program links beside
`yan`, where `yan build --release --target x86_64-pc-windows-gnu` finds them (RFC 0242 D7).

uv run python -m tools.windows_rt [--yan target/release/yan]
uv run python -m tools.windows_rt --test    # the unit tests of `yan-rt`, under Wine

The libraries are those of MinGW: its start of a program and the import libraries of the UCRT and of
the system, and GCC's unwinder, which Rust's `std` uses. On Debian and Ubuntu the package
`gcc-mingw-w64-x86-64-posix` has them, and Rust's target `x86_64-pc-windows-gnu` is needed too.
"""

import argparse
import os
import shutil
import subprocess
from pathlib import Path

from tools import llvm_probe

TARGET = "x86_64-pc-windows-gnu"
GCC = "x86_64-w64-mingw32-gcc-posix"
# Debian keeps Wine's loader out of `PATH`.
WINE = shutil.which("wine64") or shutil.which("wine") or "/usr/lib/wine/wine64"
# The start of a program, and the libraries that `link_windows` of `yan build` names.
START = "crt2.o"
LIBRARIES = [
    f"lib{name}.a"
    for name in (
        "mingw32",
        "gcc_eh",
        "gcc",
        "mingwex",
        "ucrt",
        "kernel32",
        "ntdll",
        "userenv",
        "ws2_32",
        "dbghelp",
    )
]


def found(name: str) -> Path:
    """Where MinGW's GCC has the file `name`."""
    argv = [GCC, f"-print-file-name={name}"]
    said = subprocess.run(argv, capture_output=True, text=True, check=True).stdout.strip()
    if not os.path.isabs(said):
        raise SystemExit(f"{GCC} has no {name}")
    return Path(said)


def environment() -> dict[str, str]:
    """What Wine needs of the environment. It stops at start when there is too much."""
    kept = {k: v for k, v in os.environ.items() if k in ("HOME", "PATH", "WINEPREFIX")}
    return {**kept, "WINEDEBUG": "-all"}


def put_beside(yan: Path) -> Path:
    """The directory `windows` beside `yan`, with everything in it."""
    at = yan.resolve().parent / "windows"
    at.mkdir(exist_ok=True)
    out = llvm_probe.ROOT / "target/windows"
    env = {**os.environ, "CARGO_TARGET_DIR": str(out)}
    env["CARGO_TARGET_X86_64_PC_WINDOWS_GNU_LINKER"] = GCC
    argv = ["cargo", "rustc", "--release", "--locked", "-p", "yan-rt", "--lib"]
    argv += ["--target", TARGET, "--crate-type", "staticlib"]
    subprocess.run(argv, cwd=llvm_probe.ROOT, env=env, check=True)
    shutil.copy2(out / TARGET / "release/libyan_rt.a", at)
    shutil.copy2(found(START), at)
    for name in LIBRARIES:
        shutil.copy2(found(name), at)
    return at


def test() -> int:
    """Run the unit tests of `yan-rt` for Windows."""
    named = TARGET.upper().replace("-", "_")
    kept = {k: v for k, v in os.environ.items() if k.startswith(("CARGO", "RUSTUP"))}
    env = {**kept, **environment(), f"CARGO_TARGET_{named}_RUNNER": WINE}
    env[f"CARGO_TARGET_{named}_LINKER"] = GCC
    argv = ["cargo", "test", "--locked", "-p", "yan-rt", "--lib", "--target", TARGET]
    return subprocess.run(argv, cwd=llvm_probe.ROOT, env=env).returncode


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--yan", type=Path, default=llvm_probe.ROOT / "target/release/yan")
    ap.add_argument("--test", action="store_true", help="run the unit tests of `yan-rt` instead")
    args = ap.parse_args()
    if args.test:
        return test()
    print(put_beside(args.yan))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
