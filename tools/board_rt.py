"""Build the runtime of a program that has no operating system, for an x86-64 Linux host (17.1,
RFC 0256), and put it beside `yan`, where `yan build` of the profile `embedded` links it.

uv run python -m tools.board_rt [--yan target/release/yan]

It is `yan-rt` without its `hosted` feature. Everything the runtime exports is linked into one
executable here with no library, and a symbol that is left over is an error.
"""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from tools import llvm_probe

NAME = "libyan_rt_board.a"
TARGET = "x86_64-unknown-linux-gnu"


def whole(runtime: Path, program: Path) -> None:
    """Link a program that could call everything `runtime` exports."""
    named = subprocess.run(["nm", "-gP", str(runtime)], capture_output=True, text=True, check=True)
    names = re.findall(r"^(yan_rt_\w+) T ", named.stdout, re.M)
    main = program.with_suffix(".c")
    main.write_text("int main(void) { return 0; }\n")
    roots = [f"-Wl,-u,{n}" for n in sorted(set(names))]
    flags = ["-static", "-no-pie", "-nostdlib", "-Wl,--gc-sections"]
    argv = ["cc", *flags, *roots, str(main), str(runtime), "-o", str(program)]
    linked = subprocess.run(argv, capture_output=True, text=True)
    if linked.returncode:
        raise SystemExit(f"the runtime for {TARGET} needs more:\n{linked.stderr}")


def build() -> Path:
    """The runtime as an archive, after the check that it needs nothing else."""
    out = llvm_probe.ROOT / "target/board"
    flags = "-Cpanic=abort -Crelocation-model=static"
    env = {**os.environ, "CARGO_TARGET_DIR": str(out), "RUSTFLAGS": flags}
    # CORE-MATH's C: no library checks its stack or its formats here.
    env["CFLAGS_x86_64_unknown_linux_gnu"] = "-fno-stack-protector -U_FORTIFY_SOURCE"
    argv = ["cargo", "rustc", "--release", "--locked", "-p", "yan-rt", "--lib"]
    argv += ["--no-default-features", "--features", "bare", "--target", TARGET]
    argv += ["--crate-type", "staticlib"]
    subprocess.run(argv, cwd=llvm_probe.ROOT, env=env, check=True)
    made = out / TARGET / "release/libyan_rt.a"
    with tempfile.TemporaryDirectory() as tmp:
        whole(made, Path(tmp) / "whole")
    return made


def main() -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--yan", type=Path, default=llvm_probe.ROOT / "target/release/yan")
    at = ap.parse_args().yan.resolve().parent / NAME
    shutil.copy2(build(), at)
    print(at)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
