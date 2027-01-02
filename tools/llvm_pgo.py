"""What a profile does to a release build (RFC 0277, #4721), as a check of `tools.llvm_lto`.

A program that counts must do what it does without, and two runs of it must add up in one file.
`yan profile --merge` must pin what it writes in `yan.lock`. A build for that profile must do the
same as one without, be other code, and be the same bytes twice. A profile that differs from its pin
must be refused, and a function that changed since must be named.
"""

import re
import subprocess
from pathlib import Path

PROGRAM = """\
step(n: int) -> int =
  if n % 7 == 3
    return rare(n)
  if n % 2 == 0 then n // 2 else 3 * n + 1

rare(n: int) -> int =
  var s = n
  for i in range(n % 5)
    s = s ^ (i * 31)
  s

main() uses io =
  var sum = 0
  for i in range(20000)
    sum = (sum + step(i)) % 1000003
  io.print("\\(sum)")
"""
PACKAGE = 'package = Package(name="@t/hot", version="1.0.0", yan="0.1")\n'


def wrong(yan: Path, tmp: Path) -> list[str]:
    """What is not as the text above says."""
    at = tmp / "hot"
    (at / "src").mkdir(parents=True)
    source = at / "src/main.yn"
    source.write_text(PROGRAM, encoding="utf-8")
    (at / "package.yag").write_text(PACKAGE, encoding="utf-8")

    def ran(*argv: str, code: int = 0) -> str:
        done = subprocess.run(argv, cwd=at, capture_output=True, text=True)
        if done.returncode != code:
            raise RuntimeError(f"{' '.join(argv)}: exit {done.returncode}\n{done.stderr[-2000:]}")
        return done.stdout + done.stderr

    def built(name: str, *flags: str, code: int = 0) -> str:
        return ran(str(yan), "build", "--release", *flags, "src/main.yn", "-o", name, code=code)

    bad = []
    try:
        built("plain")
        built("counts", "--instrument")
        want = ran("./plain")
        sizes = []
        for _ in range(2):
            if ran("./counts") != want:
                bad.append("the program that counts prints something else")
            sizes.append([len(f.read_bytes()) for f in at.glob("yan-*.profraw")])
        if len(sizes[0]) != 1 or sizes[0] != sizes[1]:
            bad.append(f"two runs do not add up in one file: {sizes}")
        raw = [str(f) for f in at.glob("yan-*.profraw")]
        ran(str(yan), "profile", "--merge", *raw, "-o", "hot.yprof")
        pin = r'\[\[profile\]\]\npath = "hot\.yprof"\ndigest = "sha256:[0-9a-f]{64}"\n'
        if not re.search(pin, (at / "yan.lock").read_text(encoding="utf-8")):
            bad.append("`yan profile --merge` pins nothing in `yan.lock`")
        said = built("for-it", "--pgo", "hot.yprof", "--verify")
        if said or ran("./for-it") != want:
            bad.append(f"the program made for the profile prints something else\n{said}")
        # `--verify` takes nothing from the linker's cache, and this does.
        built("again", "--pgo", "hot.yprof")
        if (at / "again").read_bytes() != (at / "for-it").read_bytes():
            bad.append("the linker's cache changes a build for a profile")
        if (at / "for-it").read_bytes() == (at / "plain").read_bytes():
            bad.append("a profile changes no code")
        source.write_text(PROGRAM.replace("n % 7 == 3", "n % 7 == 3 and n > 9"), encoding="utf-8")
        said = built("changed", "--pgo", "hot.yprof")
        if "these changed since: step\n" not in said:
            bad.append(f"a function that changed since the profile is not named: {said}")
        profile = (at / "hot.yprof").read_bytes()
        (at / "hot.yprof").write_bytes(profile + b"\0")
        if "E020" not in built("other", "--pgo", "hot.yprof", code=1):
            bad.append("another profile than the pinned one is no error")
    except RuntimeError as e:
        bad.append(str(e))
    return bad
