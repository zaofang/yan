"""Shadow triage of failed GitHub Actions runs (#3052), run on quant-dev by a systemd user timer.

Every tick it lists the completed runs of the last few hours in each owner's repositories, and for
each failed attempt not yet scored asks Jev, a decision model, whether the failure is infrastructure
or a flaky test rather than the change under test. Each judge listed in ~/.config/ci-triage/judges
gets the same log and the same questions, so judges compare on the same failures; dropping one is
deleting its line. One JSON line per attempt goes to ~/.local/state/ci-triage/verdicts.jsonl, beside
the rerun-infra regex verdict. It posts, reruns and changes nothing on GitHub.

Secrets stay in 1Password and are read at run time with `op read`, which uses the
OP_SERVICE_ACCOUNT_TOKEN that systemd loads from ~/.config/ci-triage/op.env:
  ~/.config/ci-triage/owners   one line per owner: `<owner> <op:// reference to a read-only PAT>`
  ~/.config/ci-triage/judges   `<name> <System One endpoint> <model> <op:// key>` per judge
  ~/.config/ci-triage/private  optional, one `owner/repo` per line: private repos to score too
Forks, fork-head runs and private repos not listed are skipped: their logs would go to the judges.
Stdlib only, Python 3.9 or later (AlmaLinux 9's python3).
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path
from typing import Any

Json = dict[str, Any]

GITHUB = "https://api.github.com"
LOG_CHARS = 24_000
WINDOW_HOURS = 3
MAX_CALLS = 40

CONFIG = Path.home() / ".config" / "ci-triage"
STATE = Path.home() / ".local" / "state" / "ci-triage"

# Same pattern as yan's .github/workflows/rerun-infra.yml (practice 7).
INFRA_RE = re.compile(
    r"(HTTP/[0-9.]+ 5[0-9]{2}|error: 5[0-9]{2}|returned error: 5[0-9]{2}|status code 5[0-9]{2}"
    r"| 50[234] (Bad Gateway|Service Unavailable|Gateway Time-?out))",
    re.IGNORECASE,
)

QUESTIONS = {
    "infra": {
        "type": "noul",
        "instructions": (
            "The CI job failed because of the CI infrastructure or the network, "
            "not the code under test. Infrastructure: HTTP 5xx or 429 fetching a toolchain, "
            "package, crate or action; DNS or connection resets; the runner lost, shut down or out "
            "of disk; cache or artifact service errors; a job cancelled for time with no test "
            "failure printed. Not infrastructure: compile errors, test or assertion failures, "
            "conformance, golden or differential mismatches, fmt, clippy or lint findings, path, "
            "rows or catalogue check failures, a panic in the program under test."
        ),
    },
    "flaky": {
        "type": "noul",
        "instructions": (
            "The failure is a flaky test: a test that timed out or failed on timing, ordering, "
            "concurrency or a resource limit, where the same code could pass on a rerun. "
            "A deterministic assertion, a compile error or a check failure is not flaky."
        ),
    },
}


def tail(log: str, limit: int = LOG_CHARS) -> str:
    return log if len(log) <= limit else log[-limit:]


def joined_tails(logs: dict[str, str], limit: int = LOG_CHARS) -> str:
    each = limit // max(len(logs), 1)
    return "\n".join(f"## job: {name}\n{tail(log, each)}" for name, log in logs.items())


def request_body(model: str, log: str) -> Json:
    return {"model": model, "state": {"failed_job_log_tail": tail(log)}, "questions": QUESTIONS}


def probabilities(response: Json) -> dict[str, float]:
    return {q: float(a["noul"]) for q, a in response.get("answers", {}).items() if "noul" in a}


class _DropAuthOnHostChange(urllib.request.HTTPRedirectHandler):
    # Job logs redirect to a signed blob URL; the GitHub token must not follow it there.
    def redirect_request(
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> urllib.request.Request | None:
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl).netloc != req.host:
            new.remove_header("Authorization")
        return new


_opener = urllib.request.build_opener(_DropAuthOnHostChange)


def http(url: str, token: str, body: Json | None = None) -> bytes:
    headers = {"Authorization": f"Bearer {token}", "User-Agent": "ci-triage"}
    if body is not None:
        headers["Content-Type"] = "application/json"
    data = json.dumps(body).encode() if body is not None else None
    with _opener.open(urllib.request.Request(url, data=data, headers=headers), timeout=60) as r:
        out: bytes = r.read()
        return out


def gh(path: str, token: str) -> Any:
    return json.loads(http(f"{GITHUB}{path}", token))


class Judge:
    def __init__(self, name: str, endpoint: str, model: str, key: str) -> None:
        self.name, self.endpoint, self.model, self.key = name, endpoint, model, key


def ask(judge: Judge, body: Json) -> Json:
    out: Json = json.loads(http(judge.endpoint, judge.key, body))
    return out


def op_read(ref: str) -> str:
    out = subprocess.run(["op", "read", ref], capture_output=True, text=True, check=True)
    return out.stdout.strip()


def parse_owners(text: str) -> dict[str, str]:
    owners = {}
    for line in text.splitlines():
        parts = line.split(None, 1)
        if len(parts) == 2 and not line.lstrip().startswith("#"):
            owners[parts[0]] = parts[1].strip()
    return owners


def parse_judges(text: str) -> list[tuple[str, str, str, str]]:
    judges = []
    for line in text.splitlines():
        parts = line.split(None, 3)
        if len(parts) == 4 and not line.lstrip().startswith("#"):
            judges.append((parts[0], parts[1], parts[2], parts[3].strip()))
    return judges


def scored(path: Path) -> set[tuple[str, int, int]]:
    if not path.exists():
        return set()
    recs = (json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line)
    return {(r["repo"], r["run_id"], r["attempt"]) for r in recs}


def repos(owner: str, token: str, private: set[str]) -> list[str]:
    # /users/{owner}/repos lists the public repos of a user or an org alike; private ones come only
    # from the opt-in list.
    found: list[str] = []
    page = 1
    while True:
        listing = gh(f"/users/{owner}/repos?type=owner&per_page=100&page={page}", token)
        found += [r["full_name"] for r in listing if wanted_repo(r, private)]
        if len(listing) < 100:
            break
        page += 1
    return found + sorted(r for r in private if r.split("/")[0] == owner and r not in found)


def github_error(e: Exception) -> str:
    if isinstance(e, urllib.error.HTTPError):
        try:
            message = json.loads(e.read()).get("message", "")
        except ValueError:
            message = ""
        return f"HTTP {e.code} {message}".strip()
    return f"{type(e).__name__}: {e}"


def wanted_repo(repo: Json, private: set[str]) -> bool:
    if repo["archived"] or repo["fork"]:
        return False
    return not repo["private"] or repo["full_name"] in private


def attempts_to_score(run: Json) -> list[int]:
    # A rerun hides earlier attempts from the list, so every attempt before the last is checked.
    if (
        run["head_repository"] is None
        or run["head_repository"]["full_name"] != run["repository"]["full_name"]
    ):
        return []
    last = run["run_attempt"]
    earlier = list(range(1, last))
    return earlier + [last] if run["conclusion"] == "failure" else earlier


def failed_logs(repo: str, run: int, attempt: int, token: str) -> dict[str, str]:
    jobs = gh(f"/repos/{repo}/actions/runs/{run}/attempts/{attempt}/jobs?per_page=100", token)
    return {
        j["name"]: http(f"{GITHUB}/repos/{repo}/actions/jobs/{j['id']}/logs", token).decode(
            "utf-8", "replace"
        )
        for j in jobs["jobs"]
        if j["conclusion"] == "failure"
    }


def verdict(judge: Judge, log: str) -> Json:
    try:
        resp = ask(judge, request_body(judge.model, log))
    except (urllib.error.URLError, TimeoutError, ValueError) as e:
        return {"error": f"{type(e).__name__}: {e}"[:300]}
    return {"model": resp.get("model"), "p": probabilities(resp), "usage": resp.get("usage")}


def record(meta: Json, log: str, judges: list[Judge]) -> Json | None:
    verdicts = {j.name: verdict(j, log) for j in judges}
    if all("error" in v for v in verdicts.values()):
        return None
    return {
        **meta,
        "log_chars": len(log),
        "regex_infra": bool(INFRA_RE.search(log)),
        "judges": verdicts,
    }


def poll_repo(
    repo: str,
    token: str,
    since: str,
    done: set[tuple[str, int, int]],
    judges: list[Judge],
    out: Path,
    budget: int,
) -> int:
    calls = 0
    runs = gh(f"/repos/{repo}/actions/runs?status=completed&created=>={since}&per_page=100", token)
    for run in runs["workflow_runs"]:
        for attempt in attempts_to_score(run):
            if (repo, run["id"], attempt) in done or calls >= budget:
                continue
            logs = failed_logs(repo, run["id"], attempt, token)
            if not logs:
                continue
            meta = {
                "repo": repo,
                "run_id": run["id"],
                "attempt": attempt,
                "workflow": run["name"],
                "event": run["event"],
                "branch": run["head_branch"],
                "head_sha": run["head_sha"],
                "latest_attempt": run["run_attempt"],
                "latest_conclusion": run["conclusion"],
                "jobs": sorted(logs),
                "scored_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            }
            calls += 1
            rec = record(meta, joined_tails(logs), judges)
            if rec is None:
                print(f"{repo} {run['id']}/{attempt}: every judge failed", file=sys.stderr)
                continue
            with out.open("a", encoding="utf-8") as f:
                f.write(json.dumps(rec) + "\n")
            done.add((repo, run["id"], attempt))
    return calls


def poll(
    owners: dict[str, str], private: set[str], judges: list[Judge], out: Path, max_calls: int
) -> tuple[int, int]:
    since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - WINDOW_HOURS * 3600))
    done = scored(out)
    calls = 0
    failures = 0
    for owner, ref in owners.items():
        token = op_read(ref)
        try:
            owned = repos(owner, token, private)
        except (urllib.error.URLError, TimeoutError) as e:
            print(f"{owner}: listing repos failed: {github_error(e)}", file=sys.stderr)
            failures += 1
            continue
        for repo in owned:
            try:
                calls += poll_repo(repo, token, since, done, judges, out, max_calls - calls)
            except (urllib.error.URLError, TimeoutError) as e:
                print(f"{repo}: {github_error(e)}", file=sys.stderr)
                failures += 1
    print(f"scored {calls} attempts since {since}, {failures} owners or repos failed")
    return calls, failures


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--max-calls", type=int, default=MAX_CALLS, help="attempts scored per tick")
    ap.add_argument("--out", type=Path, default=STATE / "verdicts.jsonl")
    args = ap.parse_args(argv)

    owners = parse_owners((CONFIG / "owners").read_text(encoding="utf-8"))
    private_file = CONFIG / "private"
    private = (
        set(private_file.read_text(encoding="utf-8").split()) if private_file.exists() else set()
    )
    judges = [
        Judge(name, endpoint, model, op_read(ref))
        for name, endpoint, model, ref in parse_judges(
            (CONFIG / "judges").read_text(encoding="utf-8")
        )
    ]
    args.out.parent.mkdir(parents=True, exist_ok=True)
    _, failures = poll(owners, private, judges, args.out, args.max_calls)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
