"""Collect the names that C and the runtime have, which no `@export` may take (R1656, 12.7).

uv run python -m tools.c_names

A program or library that defines `free` or `write` puts its own in the place of the one that the
runtime, and the C program that loads it, call. So the names are one fixed list, which `yan check`
reads on every platform. The list only grows: this adds to it what the C library of the machine
defines, by `nm` on Linux, what the `libc` crate declares for Linux and macOS, through which the
runtime makes its calls, and what the built runtime (`target/debug/libyan_rt.a`) defines or needs.
Names that start with `_` are C's own, and `blake3_` and `cr_` start those of two libraries in the
runtime, which differ by processor: `yan_core::attrs` refuses these by how they start.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LIST = ROOT / "crates/yan-core/src/c_names.txt"
LIBRARIES = (
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "libdl.so.2",
    "libpthread.so.0",
    "librt.so.1",
    "libresolv.so.2",
    "libutil.so.1",
)
# What macOS has and the `libc` crate doesn't say: what Rust's std declares itself, and functions of
# the C library that a compiler may call or that a header of it makes of another.
MACOS = {
    "dispatch_release",
    "dispatch_semaphore_create",
    "dispatch_semaphore_signal",
    "dispatch_semaphore_wait",
    "dispatch_time",
    "fls",
    "flsl",
    "flsll",
    "reallocf",
    "siglongjmp",
    "sigsetjmp",
}
# The sources of the crate for the targets that Yan has.
SOURCES = ("unix/mod.rs", "unix/linux_like", "unix/bsd/mod.rs", "unix/bsd/apple")


def defined(library: str) -> set[str]:
    """The names that `library` of this machine defines."""
    said = ["cc", f"-print-file-name={library}"]
    at = subprocess.run(said, capture_output=True, text=True, check=True).stdout.strip()
    nm = ["nm", "-D", "--defined-only", at]
    lines = subprocess.run(nm, capture_output=True, text=True, check=True).stdout.splitlines()
    return {line.split()[-1].partition("@")[0] for line in lines if " A " not in line}


def declared() -> set[str]:
    """The functions and objects of the `extern "C"` blocks of the `libc` crate."""
    argv = ["cargo", "metadata", "--locked", "--format-version", "1"]
    out = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, check=True).stdout
    packages = json.loads(out)["packages"]
    source = next(Path(p["manifest_path"]).parent / "src" for p in packages if p["name"] == "libc")
    files = [
        f
        for s in SOURCES
        for f in ([source / s] if s.endswith(".rs") else (source / s).rglob("*.rs"))
    ]
    names = set()
    for f in files:
        for block in re.findall(r'^extern "C" \{\n(.*?)^\}', f.read_text(), re.M | re.S):
            names |= set(re.findall(r"^    pub (?:fn|static(?: mut)?) (\w+)", block, re.M))
    return names


def of_runtime() -> set[str]:
    """The names that the built runtime defines or needs."""
    nm = ["nm", "-g", str(ROOT / "target/debug/libyan_rt.a")]
    lines = subprocess.run(nm, capture_output=True, text=True, check=True).stdout.splitlines()
    return {line.split()[-1] for line in lines if re.search(r" [A-Za-z] \S+$", line)}


def main() -> int:
    names = set(LIST.read_text().split()) if LIST.exists() else set()
    names |= MACOS | declared() | of_runtime()
    if sys.platform == "linux":
        for library in LIBRARIES:
            names |= defined(library)
    names = {n for n in names if re.fullmatch(r"(?!yan_rt_|blake3_|cr_)[A-Za-z]\w*", n)}
    LIST.write_text("".join(f"{n}\n" for n in sorted(names)))
    print(f"{len(names)} names")
    return 0


if __name__ == "__main__":
    sys.exit(main())
