"""Shadow triage of a failed ci run (#3052): ask Jev, a decision model, whether the failure is
infrastructure or a flaky test rather than the change under test, and write one JSON record.

Posts, reruns and changes nothing. The record sits beside the rerun-infra regex verdict so the two
can be compared against what the run's later attempts show. Without TYPESAFE_API_KEY, or on any API
error, it records why and exits 0, so the pilot can never turn a run red.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

Json = dict[str, Any]

ENDPOINT = "https://api.typesafe.ai/v1/systemone"
MODEL = "jev-latest"
LOG_CHARS = 24_000

# Same pattern as .github/workflows/rerun-infra.yml (practice 7).
INFRA_RE = re.compile(
    r"(HTTP/[0-9.]+ 5[0-9]{2}|error: 5[0-9]{2}|returned error: 5[0-9]{2}|status code 5[0-9]{2}"
    r"| 50[234] (Bad Gateway|Service Unavailable|Gateway Time-?out))",
    re.IGNORECASE,
)

QUESTIONS = {
    "infra": {
        "type": "noul",
        "instructions": (
            "The ci job failed because of the CI infrastructure or the network, "
            "not the code under test. Infrastructure: HTTP 5xx or 429 fetching a toolchain, "
            "crate or action; DNS or connection resets; the runner lost, shut down or out of disk; "
            "cache or artifact service errors; a job cancelled for time with no test failure "
            "printed. Not infrastructure: compile errors, test or assertion failures, conformance "
            "or differential mismatches, fmt, clippy or lint findings, path-guard, rows or "
            "catalogue check failures, a panic in yan itself."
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


def request_body(log: str) -> Json:
    return {"model": MODEL, "state": {"failed_job_log_tail": tail(log)}, "questions": QUESTIONS}


def probabilities(response: Json) -> dict[str, float]:
    return {q: float(a["noul"]) for q, a in response.get("answers", {}).items() if "noul" in a}


def ask(body: Json, key: str) -> Json:
    req = urllib.request.Request(
        ENDPOINT,
        data=json.dumps(body).encode(),
        headers={"Authorization": f"Bearer {key}", "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=60) as resp:
        out: Json = json.load(resp)
        return out


def failed_log(run: str, repo: str) -> str:
    out = subprocess.run(
        ["gh", "run", "view", run, "--repo", repo, "--log-failed"], capture_output=True, text=True
    )
    return out.stdout


def record(meta: Json, log: str, key: str | None) -> Json:
    rec = {**meta, "log_chars": len(log), "regex_infra": bool(INFRA_RE.search(log))}
    if not key:
        return rec | {"error": "TYPESAFE_API_KEY not set"}
    try:
        resp = ask(request_body(log), key)
    except (urllib.error.URLError, TimeoutError, ValueError) as e:
        return rec | {"error": f"{type(e).__name__}: {e}"[:300]}
    return rec | {"model": resp.get("model"), "p": probabilities(resp), "usage": resp.get("usage")}


def summary(rec: Json) -> str:
    p = rec.get("p", {})
    cells = [
        str(rec.get("run_id")),
        str(rec.get("attempt")),
        str(rec["regex_infra"]),
        f"{p['infra']:.2f}" if "infra" in p else "-",
        f"{p['flaky']:.2f}" if "flaky" in p else "-",
        rec.get("error", ""),
    ]
    return (
        "### ci triage (shadow)\n\n| run | attempt | regex infra | p infra | p flaky | error |\n"
        "| --- | --- | --- | --- | --- | --- |\n| " + " | ".join(cells) + " |\n"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--run", required=True, help="failed ci run id")
    ap.add_argument("--attempt", default="1")
    ap.add_argument("--sha", default="")
    ap.add_argument("--branch", default="")
    ap.add_argument("--event", default="")
    ap.add_argument("--repo", default=os.environ.get("GITHUB_REPOSITORY", "zaofang/yan"))
    ap.add_argument("--out", type=Path, default=Path("ci-triage.json"))
    args = ap.parse_args(argv)

    meta = {
        "run_id": args.run,
        "attempt": args.attempt,
        "head_sha": args.sha,
        "branch": args.branch,
        "event": args.event,
    }
    rec = record(meta, failed_log(args.run, args.repo), os.environ.get("TYPESAFE_API_KEY"))
    args.out.write_text(json.dumps(rec) + "\n", encoding="utf-8")
    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a", encoding="utf-8") as f:
            f.write(summary(rec))
    print(json.dumps(rec))
    return 0


if __name__ == "__main__":
    sys.exit(main())
