"""Yan builds LLVM modules through selfhost/llvm (RFC 0082 D7, RFC 0242 D2, #4713).

uv run python -m tools.llvm_probe [--yan target/release/yan]

`src/probe.yn` uses each builder of the package. Under `yan run` and as native code, with 1 and 4
threads, it must print the same module and write the same object, and leave nothing allocated.
`probe.c` calls the object's functions and compares what they return with values worked out by
hand. LLVM is the shared library that `YAN_LLVM` names, or on Linux the one of the Rust toolchain;
it must have the version in `llvm.toml` and export every function the package declares. Needs
`target/release/yan`, `libyan_rt.a` beside it and a C compiler.
"""

import argparse
import ctypes
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PACKAGE = ROOT / "selfhost/llvm"


def library(version: str) -> Path:
    """The LLVM to use: `YAN_LLVM`, or the shared library of the Rust toolchain."""
    if chosen := os.environ.get("YAN_LLVM"):
        return Path(chosen).resolve()
    told = subprocess.run(["rustc", "-vV"], cwd=ROOT, capture_output=True, text=True, check=True)
    m = re.search(r"^LLVM version: (.*)$", told.stdout, re.M)
    if m is None or m[1] != version:
        sys.exit(f"selfhost/llvm/llvm.toml says {version}, rustc has {m and m[1]}")
    argv = ["rustc", "--print", "sysroot"]
    root = subprocess.run(argv, cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    # A small linker script lies beside the library.
    found = max(Path(root, "lib").glob("libLLVM*"), key=lambda p: p.stat().st_size, default=None)
    if found is None:
        sys.exit(
            f"this Rust toolchain exports no LLVM ({root}/lib); set YAN_LLVM to LLVM {version}"
        )
    return found


def lacks(lib: Path) -> list[str]:
    """The functions `ffi/llvm.yn` declares that `lib` does not export."""
    source = (PACKAGE / "ffi/llvm.yn").read_text(encoding="utf-8")
    names = re.findall(r"^  (?:un)?safe `(\w+)`", source, re.M)
    loaded = ctypes.CDLL(str(lib))
    return [n for n in names if not hasattr(loaded, n)]


def linked(at: Path, lib: Path) -> dict[str, str]:
    """The environment in which `link "LLVM"` finds `lib`, through a name in `at`."""
    suffix = ".dylib" if lib.suffix == ".dylib" else ".so"
    (at / f"libLLVM{suffix}").symlink_to(lib)
    path = "DYLD_LIBRARY_PATH" if suffix == ".dylib" else "LD_LIBRARY_PATH"
    return {**os.environ, path: str(at), "YAN_REPORT_LIVE": "1"}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    yan = str(ap.parse_args().yan.resolve())
    probe = str(PACKAGE / "src/probe.yn")
    pin = tomllib.loads((PACKAGE / "llvm.toml").read_text(encoding="utf-8"))["llvm"]["version"]
    lib = library(pin)
    if missing := lacks(lib):
        sys.exit(f"{lib} does not export {', '.join(missing)}")
    with tempfile.TemporaryDirectory() as t, ThreadPoolExecutor() as pool:
        tmp = Path(t)
        env = linked(tmp, lib)
        subprocess.run([yan, "build", probe, "-o", str(tmp / "probe")], env=env, check=True)

        def made(how: tuple[bool, str]) -> tuple[str, bytes, bytes]:
            native, threads = how
            obj = tmp / f"{native}{threads}.o"
            argv = [str(tmp / "probe")] if native else [yan, "run", probe, "--"]
            r = subprocess.run(
                [*argv, str(obj)], env={**env, "YAN_THREADS": threads}, capture_output=True
            )
            live = "" if not native or r.stderr.startswith(b"live: 0") else r.stderr.decode()
            return live, r.stdout, obj.read_bytes() if obj.exists() else b""

        runs = [(native, threads) for native in (True, False) for threads in ("1", "4")]
        results = list(pool.map(made, runs))
        if results[0][0] or any(r != results[0] for r in results) or not results[0][2]:
            for how, (live, text, obj) in zip(runs, results, strict=True):
                print(f"native, threads {how}: {live}{text.decode()[-2000:]}, {len(obj)} bytes")
            return 1
        if not results[0][1].startswith(f"; LLVM {pin}\n".encode()):
            print(f"llvm.toml says {pin}: {results[0][1].decode()[:80]}")
            return 1
        exe = tmp / "called"
        cc = os.environ.get("CC", "cc")
        objs = [str(PACKAGE / "probe.c"), str(tmp / "True1.o"), "-lm", "-o", str(exe)]
        subprocess.run([cc, "-Wall", "-Werror", *objs], check=True)
        called = subprocess.run([str(exe)], capture_output=True, text=True)
    print(f"llvm_probe: {len(runs)} runs, one object, its functions are {called.stdout.strip()}")
    return called.returncode


if __name__ == "__main__":
    sys.exit(main())
