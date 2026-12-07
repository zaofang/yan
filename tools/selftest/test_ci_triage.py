import json
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

import pytest

from tools import ci_triage


def run(attempt: int, conclusion: str, head: str = "o/r") -> dict[str, Any]:
    return {
        "run_attempt": attempt,
        "conclusion": conclusion,
        "head_repository": {"full_name": head},
        "repository": {"full_name": "o/r"},
    }


def test_log_tail_keeps_the_end() -> None:
    assert ci_triage.tail("abcdef", 3) == "def"
    assert ci_triage.tail("ab", 3) == "ab"


def test_joined_tails_share_the_limit() -> None:
    text = ci_triage.joined_tails({"a": "x" * 50, "b": "y" * 50}, 20)
    assert "## job: a\n" + "x" * 10 in text and "## job: b\n" + "y" * 10 in text
    assert "x" * 11 not in text


def test_request_body_shape() -> None:
    body = ci_triage.request_body("jev-latest", "x" * 30_000)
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


def test_parse_owners_skips_comments_and_blanks() -> None:
    text = "# owner ref\nzaofang op://Automation/GitHub zaofang/credential\n\nbad\n"
    assert ci_triage.parse_owners(text) == {"zaofang": "op://Automation/GitHub zaofang/credential"}


def test_parse_judges() -> None:
    text = "# name endpoint model key\njev https://e/v1/systemone jev-latest op://V/TypeSafe/k"
    assert ci_triage.parse_judges(text) == [
        ("jev", "https://e/v1/systemone", "jev-latest", "op://V/TypeSafe/k")
    ]


def test_wanted_repo_skips_forks_archived_and_unlisted_private() -> None:
    base = {"full_name": "o/r", "archived": False, "fork": False, "private": False}
    assert ci_triage.wanted_repo(base, set())
    assert not ci_triage.wanted_repo(base | {"fork": True}, set())
    assert not ci_triage.wanted_repo(base | {"archived": True}, set())
    assert not ci_triage.wanted_repo(base | {"private": True}, set())
    assert ci_triage.wanted_repo(base | {"private": True}, {"o/r"})


def test_attempts_to_score() -> None:
    assert ci_triage.attempts_to_score(run(1, "failure")) == [1]
    assert ci_triage.attempts_to_score(run(1, "success")) == []
    assert ci_triage.attempts_to_score(run(3, "success")) == [1, 2]
    assert ci_triage.attempts_to_score(run(2, "failure")) == [1, 2]
    assert ci_triage.attempts_to_score(run(1, "failure", head="fork/r")) == []


def test_scored_reads_verdicts(tmp_path: Path) -> None:
    out = tmp_path / "v.jsonl"
    assert ci_triage.scored(out) == set()
    out.write_text(json.dumps({"repo": "o/r", "run_id": 5, "attempt": 2}) + "\n")
    assert ci_triage.scored(out) == {("o/r", 5, 2)}


def test_redirect_to_another_host_drops_the_token() -> None:
    req = urllib.request.Request("https://api.github.com/x", headers={"Authorization": "Bearer t"})
    handler = ci_triage._DropAuthOnHostChange()
    new = handler.redirect_request(req, None, 302, "Found", {}, "https://blob.example/log")
    assert new is not None and not new.has_header("Authorization")
    same = handler.redirect_request(req, None, 302, "Found", {}, "https://api.github.com/y")
    assert same is not None and same.has_header("Authorization")


def test_poll_scores_each_attempt_once(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    run1 = run(1, "failure") | {
        "id": 7,
        "name": "ci",
        "event": "push",
        "head_branch": "main",
        "head_sha": "s",
    }
    monkeypatch.setattr(ci_triage, "op_read", lambda ref: "t")
    monkeypatch.setattr(ci_triage, "repos", lambda owner, token, private: ["o/r"])
    monkeypatch.setattr(ci_triage, "gh", lambda path, token: {"workflow_runs": [run1]})
    monkeypatch.setattr(ci_triage, "failed_logs", lambda *a: {"test": "HTTP/2 502"})

    def ask(judge: ci_triage.Judge, body: ci_triage.Json) -> ci_triage.Json:
        if judge.name == "b":
            raise urllib.error.URLError("down")
        return {"model": body["model"], "answers": {"infra": {"noul": 0.9}}}

    monkeypatch.setattr(ci_triage, "ask", ask)
    out = tmp_path / "v.jsonl"
    judges = [
        ci_triage.Judge("a", "https://e", "m", "k"),
        ci_triage.Judge("b", "https://e", "m", "k"),
    ]
    assert ci_triage.poll({"o": "ref"}, set(), judges, out, 10) == (1, 0)
    assert ci_triage.poll({"o": "ref"}, set(), judges, out, 10) == (0, 0)
    rec = json.loads(out.read_text())
    assert rec["regex_infra"] is True and rec["jobs"] == ["test"]
    assert rec["judges"]["a"]["p"] == {"infra": 0.9} and rec["judges"]["a"]["model"] == "m"
    assert rec["judges"]["b"]["error"].startswith("URLError")


def test_all_judges_failing_is_not_recorded(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    def boom(judge: ci_triage.Judge, body: ci_triage.Json) -> ci_triage.Json:
        raise urllib.error.URLError("down")

    run1 = run(1, "failure") | {
        "id": 7,
        "name": "ci",
        "event": "push",
        "head_branch": "main",
        "head_sha": "s",
    }
    monkeypatch.setattr(ci_triage, "op_read", lambda ref: "t")
    monkeypatch.setattr(ci_triage, "repos", lambda owner, token, private: ["o/r"])
    monkeypatch.setattr(ci_triage, "gh", lambda path, token: {"workflow_runs": [run1]})
    monkeypatch.setattr(ci_triage, "failed_logs", lambda *a: {"test": "log"})
    monkeypatch.setattr(ci_triage, "ask", boom)
    out = tmp_path / "v.jsonl"
    ci_triage.poll({"o": "ref"}, set(), [ci_triage.Judge("a", "https://e", "m", "k")], out, 10)
    assert not out.exists()


def test_repos_pages_and_adds_listed_private(monkeypatch: pytest.MonkeyPatch) -> None:
    def repo(n: int) -> dict[str, Any]:
        return {"full_name": f"o/r{n}", "archived": False, "fork": False, "private": False}

    pages = {1: [repo(n) for n in range(100)], 2: [repo(100) | {"fork": True}, repo(101)]}
    paths: list[str] = []

    def gh(path: str, token: str) -> Any:
        paths.append(path)
        return pages[int(path.rsplit("=", 1)[1])]

    monkeypatch.setattr(ci_triage, "gh", gh)
    found = ci_triage.repos("o", "t", {"o/secret", "x/other"})
    assert all(p.startswith("/users/o/repos?") for p in paths) and len(paths) == 2
    assert len(found) == 102 and "o/r100" not in found and found[-1] == "o/secret"


def test_one_owner_failing_does_not_stop_the_others(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    def repos(owner: str, token: str, private: set[str]) -> list[str]:
        if owner == "bad":
            raise urllib.error.HTTPError("u", 403, "Forbidden", {}, None)  # type: ignore[arg-type]
        return ["good/r"]

    monkeypatch.setattr(ci_triage, "op_read", lambda ref: "t")
    monkeypatch.setattr(ci_triage, "repos", repos)
    monkeypatch.setattr(ci_triage, "poll_repo", lambda *a: 1)
    out = tmp_path / "v.jsonl"
    assert ci_triage.poll({"bad": "r", "good": "r"}, set(), [], out, 10) == (1, 1)
    assert "bad: listing repos failed: HTTP 403" in capsys.readouterr().err
