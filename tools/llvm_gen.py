"""Build the LLVM generator and put it beside `yan`, where `yan build --release` runs it (RFC 0242).

uv run python -m tools.llvm_gen [--yan target/release/yan]

The generator is `selfhost/llvm`, a Yan program that the given `yan` compiles. The LLVM it loads is
the one of `tools.llvm_probe`: `YAN_LLVM`, or on Linux the shared library of the Rust toolchain. A
`yan` with no generator beside it makes release builds with Cranelift.
"""

import argparse
import subprocess
import sys
import tomllib
from pathlib import Path

from tools import llvm_probe

NAME = "yan-cg-llvm"


def put_beside(yan: Path) -> Path:
    """Build the generator and link its LLVM into the directory of `yan`."""
    at = yan.resolve().parent
    pin = tomllib.loads((llvm_probe.PACKAGE / "llvm.toml").read_text(encoding="utf-8"))
    lib = llvm_probe.library(pin["llvm"]["version"])
    link = at / f"libLLVM{'.dylib' if lib.suffix == '.dylib' else '.so'}"
    link.unlink(missing_ok=True)
    link.symlink_to(lib)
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
