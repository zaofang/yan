import urllib.error

import pytest

from tools import ci_triage


def test_log_tail_keeps_the_end() -> None:
    assert ci_triage.tail("abcdef", 3) == "def"
    assert ci_triage.tail("ab", 3) == "ab"


def test_request_body_shape() -> None:
    body = ci_triage.request_body("x" * 30_000)
    assert body["model"] == "jev-latest"
    assert len(body["state"]["failed_job_log_tail"]) == ci_triage.LOG_CHARS
    assert {q["type"] for q in body["questions"].values()} == {"noul"}


def test_probabilities_reads_noul_answers() -> None:
    resp = {
        "answers": {"infra": {"type": "noul", "noul": 0.93}, "flaky": {"type": "noul", "noul": 0.1}}
    }
    assert ci_triage.probabilities(resp) == {"infra": 0.93, "flaky": 0.1}


def test_regex_matches_rerun_infra_signature() -> None:
    assert ci_triage.INFRA_RE.search("curl: (22) The requested URL returned error: 503")
    assert not ci_triage.INFRA_RE.search("assertion failed: left == right")


def test_missing_key_records_and_skips() -> None:
    rec = ci_triage.record({"run_id": "1"}, "HTTP/2 502", None)
    assert rec["regex_infra"] is True
    assert rec["error"] == "TYPESAFE_API_KEY not set"
    assert "p" not in rec


def test_api_error_never_raises(monkeypatch: pytest.MonkeyPatch) -> None:
    def boom(body: ci_triage.Json, key: str) -> ci_triage.Json:
        raise urllib.error.URLError("down")

    monkeypatch.setattr(ci_triage, "ask", boom)
    rec = ci_triage.record({"run_id": "1"}, "log", "k")
    assert rec["error"].startswith("URLError")


def test_summary_row() -> None:
    rec = {"run_id": "9", "attempt": "1", "regex_infra": False, "p": {"infra": 0.25, "flaky": 0.5}}
    assert "| 9 | 1 | False | 0.25 | 0.50 |  |" in ci_triage.summary(rec)
