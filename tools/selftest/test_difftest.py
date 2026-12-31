import json
import sys
from pathlib import Path

import pytest

from tools import difftest
from tools.difftest import Outcome


def test_frames_are_ignored() -> None:
    a = "panic(overflow): 9 + 1 overflows i64\n  at main x.yir:1:1\n"
    b = "panic(overflow): 9 + 1 overflows i64\n"
    assert difftest.diagnostics(a) == difftest.diagnostics(b)


def test_elided_frames_are_ignored() -> None:
    # Past 100 frames the middle is one `  ... N more frames` line (R1312).
    a = "panic(stack): the stack overflowed\n  at f x.yag:2:5\n  ... 7 more frames\n"
    b = "panic(stack): the stack overflowed\n"
    assert difftest.diagnostics(a) == difftest.diagnostics(b)


def test_panic_message_differs() -> None:
    # An `ex ... panics kind "text"` matches the message, so it is compared (#2681 item 4).
    a = "panic(bounds): index 9 is out of range for length 2\n"
    b = "panic(bounds): index out of range\n"
    assert difftest.diagnostics(a) != difftest.diagnostics(b)


def test_panic_kind_differs() -> None:
    assert difftest.diagnostics("panic(bounds): x\n") != difftest.diagnostics(
        "panic(overflow): x\n"
    )


def test_refusal_is_its_own_field() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome("", 2, "yan: not supported yet: type `X` in native code\n")
    assert [m.field for m in difftest.compare("p", "cranelift", oracle, got)] == ["refused"]


def test_e017_refusal_is_its_own_field() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome(
        "",
        1,
        "E017 m.yag:9:48 main: `[` call of `std.list.repeat` in native code: "
        "not supported by this toolchain yet\n",
    )
    assert [m.field for m in difftest.compare("p", "cranelift", oracle, got)] == ["refused"]


def test_e017_on_both_sides_is_no_refusal() -> None:
    same = Outcome("", 1, "E017 m.yag:3:1 main: `x` a thing: not supported by this toolchain yet\n")
    assert difftest.compare("p", "cranelift", same, same) == []


def test_fields_compared() -> None:
    oracle = Outcome("1\n", 0, "")
    got = Outcome("2\n", 1, "")
    assert [m.field for m in difftest.compare("p", "b", oracle, got)] == ["stdout", "exit"]


def test_differential_programs_are_run() -> None:
    # A divergence no conformance case prints is caught by a program of examples/difftest (#2868).
    progs = dict(difftest.programs())
    assert progs["examples/difftest/derived_ord.yag"] == []
    # One that needs an `ffi` module sits under ffi/ (#4079).
    assert progs["examples/difftest/ffi/show_ptr.yn"] == []


def test_no_level_adds_no_flag() -> None:
    # The run without --level is today's run (#4141).
    assert difftest.at_level(["--strict"], None) == ["--strict"]
    assert difftest.at_level(["--level", "release"], None) == ["--level", "release"]


def test_a_level_is_added_to_every_program() -> None:
    assert difftest.at_level([], "release") == ["--level", "release"]
    assert difftest.at_level(["--strict"], "check") == ["--level", "check", "--strict"]


def test_a_program_that_fixes_its_own_level() -> None:
    # Kept at its own level, left out (None) at another.
    assert difftest.at_level(["--level", "release"], "release") == ["--level", "release"]
    assert difftest.at_level(["--level", "release"], "check") is None
    assert difftest.at_level(["--level=prove"], "release") is None
    assert difftest.own_level(["--strict", "--level=release"]) == "release"


def test_an_unsupported_level_fails_loud(capsys: pytest.CaptureFixture[str]) -> None:
    with pytest.raises(SystemExit) as e:
        difftest.main(["--level", "prove"])
    assert e.value.code == 2
    assert "invalid choice: 'prove'" in capsys.readouterr().err


def fake_yan(tmp: Path) -> tuple[Path, Path]:
    """A `yan` that lists two backends, prints the same on each, and logs its arguments."""
    log = tmp / "argv.log"
    yan = tmp / "yan"
    yan.write_text(
        "#!/bin/sh\n"
        'if [ "$2" = "--help" ]; then\n'
        "  echo '      --backend <BACKEND>  x [possible values: interp, cranelift]'\n"
        "  exit 0\n"
        "fi\n"
        f'echo "$*" >> {log}\n'
        "echo 1\n"
    )
    yan.chmod(0o755)
    return yan, log


PINNED = "conformance/yir/run/release_skips_ensures.yir"


def allowlist(tmp: Path) -> Path:
    path = tmp / "allow.toml"
    path.write_text(
        f'[[allow]]\nprogram = "{PINNED}"\nbackend = "cranelift"\nissue = "#1"\n'
        'expires = "2999-01-01"\n'
    )
    return path


def test_every_executor_runs_at_the_level(tmp_path: Path) -> None:
    yan, log = fake_yan(tmp_path)
    only = "examples/difftest/derived_ord.yag"
    out = tmp_path / "r.json"
    argv = ["--yan", str(yan), "--only", only, "--level", "release", "--json", str(out)]
    assert difftest.main(argv) == 0
    runs = log.read_text().splitlines()
    assert len(runs) == 2  # the oracle and cranelift
    assert all(
        r.startswith(f"run --backend {b} --level release ")
        for r, b in zip(sorted(runs), ["cranelift", "interp"], strict=True)
    )
    report = json.loads(out.read_text())
    assert report["level"] == "release" and report["programs"] == 1


def test_a_pinned_program_is_left_out_and_its_entry_is_not_stale(tmp_path: Path) -> None:
    yan, log = fake_yan(tmp_path)
    out = tmp_path / "r.json"
    argv = ["--yan", str(yan), "--only", PINNED, "--allowlist", str(allowlist(tmp_path))]
    assert difftest.main([*argv, "--level", "check", "--json", str(out)]) == 0
    assert not log.exists()
    assert json.loads(out.read_text())["pinned"] == [PINNED]
    # At its own level it runs, matches, and the entry is stale.
    assert difftest.main([*argv, "--level", "release"]) == 1
    assert len(log.read_text().splitlines()) == 2


def test_an_oracle_that_times_out_gives_no_verdict(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    # At release a loop whose `decreases` is not checked may never end (8.5); the run says so.
    yan, _ = fake_yan(tmp_path)
    hung = Outcome("", -1, f"timeout after {difftest.TIMEOUT}s")
    assert difftest.timed_out_run(hung)
    monkeypatch.setattr(difftest, "run_one", lambda *_: hung)
    out = tmp_path / "r.json"
    only = "examples/difftest/derived_ord.yag"
    argv = ["--yan", str(yan), "--only", only, "--level", "release", "--json", str(out)]
    assert difftest.main(argv) == 0
    printed = capsys.readouterr().out
    assert f"NO VERDICT {only}: the oracle timed out" in printed
    assert "1 with no verdict (the oracle timed out)" in printed
    assert json.loads(out.read_text())["timed_out"] == [only]


FAKE = """#!/usr/bin/env python3
import pathlib, stat, sys
kind = pathlib.Path(sys.argv[-1] if sys.argv[1] == "run" else sys.argv[3]).stem.split("-")[0]
if "cranelift" in sys.argv and kind == "alone":
    print("1")
elif "interp" in sys.argv:
    print("1")
elif kind in ("both", "alone"):
    sys.stderr.write("yan: not supported yet: par in release code\\n")
    sys.exit(2)
else:
    sys.stderr.write(f"live: {3 if kind == 'generator' else 0}\\n")
    out = pathlib.Path(sys.argv[5])
    left = 1 if kind == "leaks" else 0
    out.write_text(f"#!/bin/sh\\necho {2 if kind == 'wrong' else 1}\\necho live: {left} >&2\\n")
    out.chmod(out.stat().st_mode | stat.S_IXUSR)
"""


def test_the_llvm_leg_fails_on_all_but_a_refusal_that_cranelift_shares(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    yan = tmp_path / "yan"
    yan.write_text(FAKE, encoding="utf-8")
    yan.chmod(0o755)
    kinds = ("same", "wrong", "both", "alone", "leaks", "generator")
    progs: list[tuple[str, list[str]]] = [(f"{k}.yn", []) for k in kinds]
    progs += [("both-new.yn", []), ("same-listed.yn", []), ("level.yn", ["--level", "release"])]
    progs += [("own.yn", ["--opt"]), (next(iter(difftest.LEFT_OUT)), ["--opt"])]
    listed = tmp_path / "refused.toml"
    listed.write_text('[[refused]]\nprograms = ["both.yn", "same-listed.yn"]\n', encoding="utf-8")
    monkeypatch.setattr(difftest, "REFUSED", listed)
    fails, lacks = difftest.third_leg(yan, progs, 2)
    assert {(m.program, m.field) for m in fails} == {
        ("wrong.yn", "stdout"),
        ("alone.yn", "refused by LLVM alone"),
        ("leaks.yn", "blocks"),
        ("generator.yn", "blocks"),
        ("both-new.yn", "refused, and not in the list"),
        ("same-listed.yn", "in the list of the refused, and it builds"),
        ("own.yn", "left out without a reason"),
    }
    assert [m.program for m in lacks] == ["both.yn"]
    said = capsys.readouterr().out
    assert "llvm: 11 programs, 2 agree, 7 fail, 1 refused by Cranelift too, 1 left out" in said
    assert "LLVM wrong.yn stdout: oracle='1\\n' got='2\\n'" in said


def test_a_suite_that_lost_programs_fails(monkeypatch: pytest.MonkeyPatch) -> None:
    whole = difftest.programs()
    argv = ["--yan", sys.executable, "--llvm-only"]
    monkeypatch.setattr(difftest, "backends", lambda _: ["interp"])
    for progs in (whole[: difftest.FLOOR - 1], [p for p in whole if p[0] not in difftest.LEFT_OUT]):
        monkeypatch.setattr(difftest, "programs", lambda progs=progs: progs)
        with pytest.raises(SystemExit, match=f"of at least {difftest.FLOOR}; not found"):
            difftest.main(argv)
