"""What link-time optimization does to a release build (RFC 0242 D3, D6, #4720).

uv run python -m tools.llvm_lto [--yan target/release/yan]

Builds a program that reads a list in a loop. The loop must call nothing to read it, and a build
that may use one processor must give the bytes of one that may use them all. So must a build that
takes the runtime's code from the cache of an earlier one, and one that has no directory to keep a
cache in. A runtime of other sources than `yan`'s must be an error. An object for macOS must not ask
for the atomics that `libgcc` has on Linux (`+outline-atomics`). `std.ct` must still select without
a branch in the linked program (R611), on x86-64 and on 64-bit ARM, and `math.fma` must be one
instruction (11.1), which is checked on x86-64. A static and a shared library must do in a C program
what the ones without `--release` do (12.7). A build for a profile must do what `tools.llvm_pgo`
says. Needs the parts that `tools.llvm_gen` puts beside `yan`, and Linux.
"""

import argparse
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from itertools import product
from pathlib import Path

from tools import llvm_pgo

ROOT = Path(__file__).resolve().parent.parent
PROGRAM = """\
main() uses io =
  var xs: List[int] = []
  for i in range(1000)
    xs.append((i * 7) % 31)
  var at = 1
  var sum = 0
  for _ in range(100)
    sum = sum + xs[at]
    at = (at * 5 + 3) % 1000
  io.print("\\(sum)")
"""

# The operands come through a loop, so no part of the selection is known before the program runs.
SECRET = """\
pick(a: int, b: int, n: int) -> int =
  if n == 0
    let x = ct.ct_select(ct.ct_lt(a, b), a, b)
    return ct.ct_select(ct.ct_eq(x, 77), 5, x ^ 3)
  pick(a: b, b: a ^ n, n: n - 1) ^ n

main() uses io, env =
  let n = len(env.args())
  io.print("\\(pick(a: n + 40, b: n + 90, n: n + 3))")
"""

# The program needs a processor with fused multiply-add (11.1, #4843).
FUSED = """\
main() uses io =
  var s = 0.0
  for i in range(1000)
    s = math.fma(float(i), 1.0000001, s)
  io.print("\\(s)")
"""


ATOMIC = ROOT / "conformance/yag/run/concurrency/atomic_ops.yag"
# What `+outline-atomics` calls, which `rustc` gives the runtime on Linux alone.
OUTLINED = {"aarch64-unknown-linux-gnu": True, "aarch64-apple-darwin": False}


def main_of(code: str) -> str:
    """The instructions of the program's `main`."""
    found = re.search(r"^\w+ <yan\.\d+\.main[^>]*>:\n(.*?)(?=^$|\Z)", code, re.M | re.S)
    if found is None:
        sys.exit("llvm_lto: the program has no `main`")
    return found[1]


def looped(code: str, called: str) -> list[str]:
    """The calls of `called` in `code` that a loop makes: one between a jump and the place before it
    that it goes to. A call for an index out of range is after the loop and does not come back."""
    lines = [(int(a, 16), i) for a, i in re.findall(r"^\s*([0-9a-f]+):\s+(.*)$", code, re.M)]
    jumps = [
        (at, re.match(r"(?:j|b|cbn?z|tbn?z)\S*\s+(?:.*,\s*)?([0-9a-f]+) <", i)) for at, i in lines
    ]
    loops = [(int(m[1], 16), at) for at, m in jumps if m and int(m[1], 16) <= at]
    calls = [(at, i) for at, i in lines if re.match(rf"(?:call|bl)\S*\s.*(?:{called})", i)]
    return [i for at, i in calls if any(start <= at <= end for start, end in loops)]


def branches(code: str, jump: str, mask: str, sign: str) -> list[str]:
    """What is wrong with the two selections in `code`, which end where their result is shown. The
    code after the last `jump` before that must hold both masks and the sign of `ct_lt`."""
    before = code.partition("yan_rt_show_i64")[0].rpartition("\n")[0]
    straight = re.split(rf"\s(?:{jump})\s", before)[-1]
    masks, signs = len(re.findall(mask, straight)), len(re.findall(sign, straight))
    if (masks, signs) == (2, 1):
        return []
    return [f"a selection branches: {masks} masks and {signs} signs without a jump\n{straight}"]


def arm_branches(yan: Path, tmp: Path) -> list[str]:
    """The same of `main.yn` for 64-bit ARM, in the code that the link makes. It is the whole
    program with no runtime, which a build for another processor does not have here: a call between
    the operands and the result would be in that code."""
    out = tmp / "arm"
    bitcode = made(yan, tmp, tmp / "main.yn", "aarch64-unknown-linux-gnu", "bc")
    argv = [str(yan.with_name("ld.lld")), "-flavor", "gnu", "-e", "main", "--lto-O3"]
    argv += ["--unresolved-symbols=ignore-all", "--lto-emit-asm", str(bitcode), "-o", str(out)]
    subprocess.run(argv, check=True)
    (asm,) = tmp.glob("arm.*.s")
    jump = r"b\.\w+|cbn?z|tbn?z|br|blr?"
    return branches(asm.read_text(), jump, r"\sneg\s", r"lsr\s.*#63")


def made(yan: Path, tmp: Path, source: Path, target: str, suffix: str) -> Path:
    """What the generator makes of `source` for `target`."""
    mir, files, out = tmp / f"{source.stem}.mir", tmp / "files", tmp / f"{target}.{suffix}"
    argv = [str(yan), "build", "--release", "--emit", "mir", str(source), "-o", str(mir)]
    subprocess.run(argv, check=True)
    files.write_text(f"{source.name}\0" + "\0" * mir.read_text().count("\nfn "))
    env = {**os.environ, "LD_LIBRARY_PATH": str(yan.parent)}
    argv = [str(yan.with_name("yan-cg-llvm")), str(mir), str(out), target, str(files)]
    subprocess.run(argv, env=env, check=True)
    return out


def outlined(yan: Path, tmp: Path) -> list[str]:
    """The targets whose object for a program with atomics calls the wrong ones."""
    bad = []
    for target, wants in OUTLINED.items():
        if (b"__aarch64_" in made(yan, tmp, ATOMIC, target, "o").read_bytes()) != wants:
            bad.append(f"{target}: outlined atomics {'missing' if wants else 'called'}")
    return bad


def refused(yan: Path, tmp: Path) -> list[str]:
    """`yan` beside a runtime without its own stamp must not link it."""
    at = tmp / "old"
    at.mkdir()
    for name in ("yan", "yan-cg-llvm", "libyan_rt.a", "libLLVM.so", "ld.lld"):
        (at / name).symlink_to(yan.parent / name)
    (at / "yan").unlink()
    shutil.copy2(yan, at / "yan")
    old = (yan.parent / "libyan_rt_lto.a").read_bytes()
    (at / "libyan_rt_lto.a").write_bytes(
        re.sub(rb"yan_rt_is_[0-9a-f]{16}", b"yan_rt_is_" + b"0" * 16, old)
    )
    argv = [str(at / "yan"), "build", "--release", "main.yn", "-o", "old.exe"]
    done = subprocess.run(argv, cwd=tmp, capture_output=True, text=True)
    if done.returncode and "was built from other sources than this yan" in done.stderr:
        return []
    return [f"an old runtime links: exit {done.returncode} {done.stderr[-500:]}"]


def libraries(yan: Path, tmp: Path) -> list[str]:
    """The libraries whose C program does not print what it should."""
    bad = []
    at = ROOT / "crates/yan-cli/tests/c_library"
    kinds = (("staticlib", "l.a"), ("cdylib", "l.so"))
    for (kind, name), (host, yn) in product(kinds, (("host", "lib"), ("values", "values"))):
        lib, exe = tmp / name, tmp / kind
        src = str(at / f"src/{yn}.yn")
        argv = [str(yan), "build", "--release", "--emit", kind, src]
        subprocess.run([*argv, "-o", str(lib)], check=True)
        bind = [str(yan), "bind", "--lang", "c", "-o", str(tmp / "lib.h"), src]
        subprocess.run(bind, check=True)
        libs = ["-lpthread", "-ldl", "-lm"]
        cc = ["cc", f"-I{tmp}", str(at / f"{host}.c"), str(lib), *libs, "-o", str(exe)]
        subprocess.run(cc, check=True)
        ran = subprocess.run([str(exe)], capture_output=True, text=True)
        if ran.stdout != (at / f"{host}.out").read_text() or ran.returncode:
            bad.append(f"{host} {kind}: exit {ran.returncode}\n{ran.stdout}{ran.stderr}")
    return bad


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    given = ap.parse_args().yan.resolve()
    yan = str(given)
    every = os.sched_getaffinity(0)
    with tempfile.TemporaryDirectory() as t:
        tmp = Path(t)
        (tmp / "main.yn").write_text(PROGRAM, encoding="utf-8")

        def built(processors: set[int], *flags: str, cache: Path = tmp / "cache") -> bytes:
            exe = tmp / "main"
            argv = [yan, "build", "--release", *flags, "main.yn", "-o", str(exe)]
            env = {**os.environ, "XDG_CACHE_HOME": str(cache)}
            os.sched_setaffinity(0, processors)
            subprocess.run(argv, cwd=tmp, env=env, check=True)
            os.sched_setaffinity(0, every)
            return exe.read_bytes()

        # `--verify` takes no code from an earlier link, and compares two builds.
        one, all_ = built({min(every)}, "--verify"), built(every, "--verify")
        first, again = built(every), built(every)
        # A file is in the way of the cache, as in a sandbox that has no home to write to.
        bare = built(every, cache=tmp / "main.yn")
        kept = list((tmp / "cache/yan/lto").glob("llvmcache-*"))

        def code() -> str:
            dump = ["objdump", "-d", "--no-show-raw-insn", str(tmp / "main")]
            return subprocess.run(dump, capture_output=True, text=True, check=True).stdout

        reads = main_of(code())
        (tmp / "main.yn").write_text(SECRET, encoding="utf-8")
        built(every)
        bad = outlined(given, tmp) + refused(given, tmp) + libraries(given, tmp)
        bad += arm_branches(given, tmp) + llvm_pgo.wrong(given, tmp)
        if platform.machine() == "x86_64":
            bad += branches(main_of(code()), r"j[a-z]+", r"\sneg\s", r"shr +\$0x3f")
            (tmp / "main.yn").write_text(FUSED, encoding="utf-8")
            built(every)
            fused = main_of(code())
            if "vfmadd" not in fused or looped(fused, "fma|rounded"):
                bad.append(f"`math.fma` in a loop is not one instruction\n{fused}")
    if one != all_:
        bad.append(f"one processor builds other bytes than {len(every)}")
    if not kept or not all_ == first == again == bare:
        bad.append(f"the cache has {len(kept)} modules, or a build with it or without differs")
    if calls := looped(reads, r"yan_rt_list_at|\*%"):
        bad.append(f"reading a list calls: {calls}")
    print(
        "\n".join(bad)
        or "llvm_lto: a read is inline, no selection branches, here or on 64-bit ARM, "
        "`math.fma` is one instruction, "
        f"C calls both libraries, and 1 processor, {len(every)} and a cache give one file; "
        "a profile is pinned and used"
    )
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
