import importlib.util
import sys
from pathlib import Path
from types import ModuleType

import pytest

BENCH = Path(__file__).resolve().parents[2] / "bench"


def load() -> ModuleType:
    sys.path.insert(0, str(BENCH))
    spec = importlib.util.spec_from_file_location("bench_callgrind", BENCH / "callgrind.py")
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


callgrind = load()


def test_native_release_is_native_at_level_release() -> None:
    # RFC 0203 D11, #4141: the same JIT run as `native`, built `unchecked-proven`.
    cmds = callgrind.executor_commands(Path("yan"), Path("main.yir"))
    assert list(cmds) == ["interp", "native", "native-release"]
    assert cmds["interp"] == ["yan", "run", "main.yir"]
    assert cmds["native"] == ["yan", "--backend", "cranelift", "run", "main.yir"]
    assert cmds["native-release"] == [
        "yan",
        "--backend",
        "cranelift",
        "run",
        "--level",
        "release",
        "main.yir",
    ]


def test_every_executor_has_a_budget() -> None:
    for tols in (callgrind.TOLERANCE, callgrind.TOLERANCE_S5):
        assert set(tols) == set(callgrind.EXECUTORS)


def test_executors_named_keep_their_order() -> None:
    assert callgrind.executors(None) == callgrind.EXECUTORS
    assert callgrind.executors(["native-release", "native"]) == ("native", "native-release")


def test_an_unknown_executor_fails_loud() -> None:
    with pytest.raises(SystemExit, match="unknown executors: vm"):
        callgrind.executors(["vm"])


def test_the_command_line_refuses_an_unknown_executor(
    monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.setattr(sys, "argv", ["callgrind.py", "check", "--executor", "release"])
    with pytest.raises(SystemExit) as e:
        callgrind.main()
    assert e.value.code == 2
    assert "invalid choice: 'release'" in capsys.readouterr().err


def test_record_measures_every_executor(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setattr(sys, "argv", ["callgrind.py", "record", "--executor", "native"])
    with pytest.raises(SystemExit, match="record measures every executor"):
        callgrind.main()


def test_the_table_has_a_column_pair_per_executor() -> None:
    data = {
        "commit": "0" * 40,
        "date": "2026-12-24",
        "valgrind": "valgrind-3.22.0",
        "host": {"cpu": "cpu"},
        "ir": {
            "startup": {"interp": 1_000_000, "native": 2_000_000, "native-release": 2_000_000},
            "sieve": {"native": 5_000_000, "native-release": 4_000_000},
        },
    }
    lines = callgrind.table(data).splitlines()
    assert lines[2] == (
        "| program | interp Ir (M) | native Ir (M) | native-release Ir (M) | interp net (M) "
        "| native net (M) | native-release net (M) |"
    )
    assert lines[3] == "|---|---:|---:|---:|---:|---:|---:|"
    assert lines[5] == "| sieve | - | 5.0 | 4.0 |  | 3.0 | 2.0 |"


def test_a_release_figure_is_checked_against_its_own_baseline(
    capsys: pytest.CaptureFixture[str],
) -> None:
    base = {"sieve": {"native": 100, "native-release": 100}}
    fresh = {"sieve": {"native-release": 102}}
    tols = callgrind.TOLERANCE
    assert callgrind.check(fresh, base, tols, callgrind.TOLERANCE_S5) == 1
    assert "sieve/native-release" in capsys.readouterr().out
    # A baseline recorded before the executor existed names no release figure: reported, no fail.
    assert callgrind.check(fresh, {"sieve": {"native": 100}}, tols, callgrind.TOLERANCE_S5) == 0
    assert "not in the baseline" in capsys.readouterr().out
