"""A compiler-shaped Yan program of any size, and what stage 0 needs for it (#1739).

uv run python -m tools.scale_probe --modules 8 [--yan target/release/yan] [--out DIR]

The program is a package whose modules are copies of the Yan Core reader in selfhost/s0 (lexer,
parser, printer: recursive sums, index pools, maps with string keys). Each copy reads a source text,
prints it and reads what it printed. It is checked, built and run, and each step's time and peak
memory are printed with the number of lines.
"""

import argparse
import os
import re
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PARTS = ["core_lex.yn", "core_parse.yn", "core_print.yn"]
MANIFEST = """package: Package = Package(
    name="@yan/scale-probe",
    version="0.1.0",
    edition="next",
    yan="1.x",
    platform="cli",
    capabilities=["io"],
)
"""
GO = """
pkg reread(src: str) -> int uses none =
  match parse(src).module
    Some(m) ->
      let once = print_module(m)
      match parse(once).module
        Some(n) -> print_module(n).byte_len()
        None -> 0
    None -> 0
"""
SOURCE = (ROOT / "conformance/yir/run/become_constant_stack.yir").read_text(encoding="utf-8")


def variants(source: str) -> list[str]:
    """The variants that `source` declares: a package may declare each name once."""
    types = re.findall(r"^type \w+(?:\[.*?\])? =(.*?)(?=^\S|\Z)", source, re.M | re.S)
    names = {n for t in types if "|" in t for n in re.findall(r"(?:^|\|)\s*([A-Z]\w*)", t)}
    return sorted(names)


def write(at: Path, modules: int) -> int:
    """Writes the package of `modules` copies; returns its lines."""
    src = at / "src"
    src.mkdir(parents=True)
    (at / "package.yag").write_text(MANIFEST, encoding="utf-8")
    reader = "".join((ROOT / "selfhost/s0" / p).read_text(encoding="utf-8") for p in PARTS) + GO
    variant = re.compile(r"\b(" + "|".join(variants(reader)) + r")\b")
    for k in range(modules):
        copy = variant.sub(rf"\g<1>R{k}", reader)
        (src / f"reader{k}.yn").write_text(copy, encoding="utf-8")
    text = SOURCE.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
    sums = "".join(f"  n += reader{k}.reread(text)\n" for k in range(modules))
    main = f'pub main() uses io =\n  let text = "{text}"\n  var n = 0\n{sums}  io.print("\\(n)")\n'
    (src / "main.yn").write_text(main, encoding="utf-8")
    return modules * reader.count("\n") + main.count("\n")


def step(what: str, argv: list[str], cwd: Path) -> bytes:
    """Runs `argv` and prints its time and peak memory."""
    start = time.monotonic()
    read, write_end = os.pipe()
    pid = os.posix_spawn(
        argv[0],
        argv,
        os.environ,
        file_actions=[(os.POSIX_SPAWN_DUP2, write_end, 1), (os.POSIX_SPAWN_CLOSE, read)],
    )
    os.close(write_end)
    with os.fdopen(read, "rb") as f:
        out = f.read()
    _, status, usage = os.wait4(pid, 0)
    code = os.waitstatus_to_exitcode(status)
    took = time.monotonic() - start
    peak = usage.ru_maxrss / (1024 if sys.platform != "darwin" else 1024 * 1024)
    print(f"{what}: {took:.1f} s, cpu {usage.ru_utime:.1f} s, {peak:.0f} MB, exit {code}")
    if code != 0:
        sys.exit(out.decode(errors="replace"))
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--modules", type=int, default=8)
    ap.add_argument("--yan", type=Path, default=ROOT / "target/release/yan")
    ap.add_argument("--out", type=Path, help="keep the program here")
    args = ap.parse_args()
    yan = str(args.yan.resolve())
    with tempfile.TemporaryDirectory() as tmp:
        at = (args.out or Path(tmp) / "probe").resolve()
        print(f"{write(at, args.modules)} lines in {args.modules + 1} modules")
        os.chdir(at)
        main_file = "src/main.yn"
        step("check", [yan, "check", main_file], at)
        step("build", [yan, "build", main_file, "-o", "probe"], at)
        native = step("run, native", [str(at / "probe")], at)
        interp = step("run, interpreter", [yan, "run", main_file], at)
        if native != interp:
            sys.exit("the two runs differ")


if __name__ == "__main__":
    main()
