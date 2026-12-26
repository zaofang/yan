from pathlib import Path

from tools import valgrind_sweep


def test_a_refused_build_is_not_a_finding(tmp_path: Path) -> None:
    yan = tmp_path / "yan"
    yan.write_text("#!/bin/sh\nexit 2\n")
    yan.chmod(0o755)
    assert valgrind_sweep.clean(yan, "examples/real/wordfreq.yag", [], tmp_path) is None


def report(tmp_path: Path, *kinds: str) -> list[Path]:
    errors = "".join(f"<error><kind>{k}</kind><what>{k} here</what></error>" for k in kinds)
    xml = tmp_path / "r.xml"
    xml.write_text(f"<?xml version='1.0'?><valgrindoutput>{errors}</valgrindoutput>")
    return [xml]


def test_a_leak_fails_a_normal_exit(tmp_path: Path) -> None:
    xml = report(tmp_path, "Leak_PossiblyLost", "Leak_DefinitelyLost")
    assert valgrind_sweep.finding(xml, 0) == "exit 0: Leak_DefinitelyLost: Leak_DefinitelyLost here"
    assert valgrind_sweep.finding(xml, 1) is not None


def test_a_panic_exit_may_leak(tmp_path: Path) -> None:
    assert valgrind_sweep.finding(report(tmp_path, "Leak_DefinitelyLost"), 101) is None


def test_a_memory_error_fails_every_exit(tmp_path: Path) -> None:
    xml = report(tmp_path, "Leak_DefinitelyLost", "InvalidRead")
    assert valgrind_sweep.finding(xml, 101) == "exit 101: InvalidRead: InvalidRead here"


def test_possibly_lost_blocks_never_fail(tmp_path: Path) -> None:
    assert valgrind_sweep.finding(report(tmp_path, "Leak_PossiblyLost"), 0) is None


def test_a_cut_report_fails(tmp_path: Path) -> None:
    xml = tmp_path / "cut.xml"
    xml.write_text("<valgrindoutput><error><kind>")
    assert "unreadable" in (valgrind_sweep.finding([xml], 101) or "")
