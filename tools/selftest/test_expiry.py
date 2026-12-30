"""DL5 expiry dates on exception lists (#4117)."""

from datetime import date
from pathlib import Path

import pytest

from tools import conform, difftest, expiry, lint_reports, nativelive, report, rows
from tools.selftest.test_report import STATUS

ENTRY = '[[allow]]\nprogram = "x.yag"\nbackend = "cranelift"\nissue = "#7"\n'


def write(tmp_path: Path, text: str) -> Path:
    f = tmp_path / "a_allow.toml"
    f.write_text(text, encoding="utf-8")
    return f


@pytest.mark.parametrize("load", [nativelive.load_allowlist, difftest.load_allowlist])
def test_allow_entry_without_expires_fails_the_check(tmp_path: Path, load) -> None:  # type: ignore[no-untyped-def]
    with pytest.raises(SystemExit, match="needs expires"):
        load(write(tmp_path, ENTRY))


def test_allow_entry_with_expires_loads(tmp_path: Path) -> None:
    f = write(tmp_path, ENTRY + 'expires = "2027-01-04"\n')
    assert difftest.load_allowlist(f) == {("x.yag", "cranelift"): "#7"}


def test_expected_failure_without_expires_fails_the_check(tmp_path: Path) -> None:
    f = tmp_path / "xfail.toml"
    f.write_text('[[fail]]\ncase = "c.yag"\nexecutor = "interp"\nissue = "#7"\n', encoding="utf-8")
    with pytest.raises(SystemExit, match="needs expires"):
        conform.load_expected_failures(f)


def test_case_with_row_entry_without_expires_fails_the_check(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    f = tmp_path / "case_with_row_allow.toml"
    f.write_text('[[row]]\nrows = "R1017"\nissue = "#1527"\n', encoding="utf-8")
    monkeypatch.setattr(rows, "CASE_ALLOW", f)
    errors = rows.case_with_row_errors({"R1017": 0})
    assert any("R1017 needs expires" in e for e in errors)


@pytest.mark.parametrize(
    "value",
    [
        '"2027-1-4"',  # not zero-padded
        '"2027-02-30"',  # no such day
        '"04/01/2027"',  # another layout
        '"20270104"',  # date.fromisoformat takes this; the field does not
        '"2027-01-04T00:00:00Z"',  # a timestamp, as GitHub's due_on
        "2027-01-04",  # a bare TOML date: quote it
        '"２０２７-01-04"',  # non-ASCII digits
        "20270104",  # an integer
    ],
)
def test_malformed_date_is_refused(tmp_path: Path, value: str) -> None:
    f = write(tmp_path, ENTRY + f"expires = {value}\n")
    with pytest.raises(SystemExit, match='write "YYYY-MM-DD"'):
        difftest.load_allowlist(f)


def lists(tmp_path: Path, *expires: str) -> tuple[expiry.ExceptionList, ...]:
    body = "".join(
        f'[[fail]]\ncase = "c{i}.yag"\nexecutor = "interp"\nissue = "#{100 + i}"\n'
        f'expires = "{d}"\n\n'
        for i, d in enumerate(expires)
    )
    (tmp_path / "xfail.toml").write_text(body, encoding="utf-8")
    (tmp_path / "loans.toml").write_text(
        '[[case]]\nprogram = "p.yir"\nissue = 3629\nexpires = "2027-01-03"\n', encoding="utf-8"
    )
    return (
        expiry.ExceptionList("xfail.toml", "fail", "case", "conform"),
        expiry.ExceptionList("loans.toml", "case", "program", "loans_diff"),
        expiry.ExceptionList("missing.toml", "allow", "program", "absent list"),
    )


def test_overdue_entry_appears_in_report_with_its_issue(tmp_path: Path) -> None:
    ls = lists(tmp_path, "2027-01-03", "2027-01-04", "2027-02-01")
    late = expiry.overdue(date(2027, 1, 4), tmp_path, ls)
    text = report.render(STATUS, {"Gated": 1}, None, late)
    assert "## Overdue exception entries" in text
    assert "| `xfail.toml` | `c0.yag [interp]` | #100 | 2027-01-03 |" in text
    assert "| `loans.toml` | `p.yir` | #3629 | 2027-01-03 |" in text


def test_due_today_or_later_is_not_overdue(tmp_path: Path) -> None:
    ls = lists(tmp_path, "2027-01-03", "2027-01-04", "2027-02-01")
    late = expiry.overdue(date(2027, 1, 4), tmp_path, ls)
    assert [o.issue for o in late] == ["#3629", "#100"]  # by date, then list
    text = report.render(STATUS, {"Gated": 1}, None, late)
    assert "#101" not in text and "#102" not in text


def test_no_overdue_entries_says_none(tmp_path: Path) -> None:
    ls = lists(tmp_path, "2027-02-01")
    late = expiry.overdue(date(2027, 1, 1), tmp_path, ls)
    assert late == []
    text = report.render(STATUS, {"Gated": 1}, None, late)
    assert "None at `dc53c0c`, 2026-11-12." in text
    path = tmp_path / "2026-11-12-progress.md"
    assert lint_reports.lint_report(path, text) == []


def test_overdue_refuses_a_list_with_a_missing_date(tmp_path: Path) -> None:
    (tmp_path / "x.toml").write_text('[[allow]]\nprogram = "x.yag"\nissue = "#1"\n')
    ls = (expiry.ExceptionList("x.toml", "allow", "program", "test"),)
    with pytest.raises(SystemExit, match="needs expires"):
        expiry.overdue(date(2027, 1, 1), tmp_path, ls)


def test_overdue_entries_fail_no_check(tmp_path: Path) -> None:
    f = write(tmp_path, ENTRY + 'expires = "2000-01-01"\n')
    assert nativelive.load_allowlist(f) == {"x.yag": "#7"}


def test_every_committed_list_has_expiry_dates() -> None:
    # Covers tools/loans_diff_allow.toml, whose reader is a Rust test.
    assert expiry.check() == []
    for lst in expiry.LISTS:
        assert (expiry.ROOT / lst.path).exists(), lst.path


def test_every_allow_list_is_registered() -> None:
    # A new *_allow.toml with entries is either registered or named here with the reason.
    not_entry_lists = {
        "names_allow.toml",  # permanent path allowlist for retired names, not debt
    }
    found = {p.name for p in (expiry.ROOT / "tools").glob("*_allow.toml")} - not_entry_lists
    assert found <= {Path(lst.path).name for lst in expiry.LISTS}


def test_a_mapped_list_takes_its_entries_from_the_table_values(tmp_path: Path) -> None:
    (tmp_path / "m.toml").write_text(
        '[codes]\nE1 = "crates/a.rs"\nE2 = { unimplemented = "#5", expires = "2000-01-01" }\n'
        'E3 = { unimplemented = "#6" }\n'
    )
    ls = (expiry.ExceptionList("m.toml", "codes", "code", "test", "unimplemented", mapped=True),)
    assert expiry.check(tmp_path, ls) == [
        'm.toml: entry E3 needs expires = "YYYY-MM-DD", the due date of its issue\'s milestone'
    ]
    (tmp_path / "m.toml").write_text(
        '[codes]\nE2 = { unimplemented = "#5", expires = "2000-01-01" }\n'
    )
    late = expiry.overdue(date(2027, 1, 1), tmp_path, ls)
    assert [(o.entry, o.issue) for o in late] == [("E2", "#5")]


def test_the_code_map_and_the_drt_lists_are_registered() -> None:
    paths = {lst.path for lst in expiry.LISTS}
    assert {"spec/code-map.toml", "formal/drt_allow.toml", "formal/premise_allow.toml"} <= paths
