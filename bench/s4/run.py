"""S4: can models write the syntax each Python floor would admit?

pass@1, one repair round, and whether the first draft used the feature.

usage: uv run python bench/s4/run.py OUT.jsonl MODEL[,MODEL...] [reps] [workers]
MODEL is a bench/r567/model.py spec: claude:M, openrouter:M, fireworks:M. Needs CPython 3.11 to 3.15
(`uv python install 3.11 3.12 3.13 3.14 3.15`).
"""

import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
sys.path.append(str(Path(__file__).resolve().parents[1] / "r567"))
import model  # noqa: E402
from python_worker import OutputOverflow, run_python  # noqa: E402
from s4tasks import GROUPS, TASKS  # noqa: E402

S = Path(__file__).resolve().parent


def find(v: str) -> str:
    return subprocess.run(
        ["uv", "python", "find", "--no-project", v], capture_output=True, text=True, check=True
    ).stdout.strip()


PY = {v: find(v) for v in ("3.11", "3.12", "3.13", "3.14", "3.15")}
PREV = {"3.12": "3.11", "3.13": "3.12", "3.14": "3.13", "3.15": "3.14"}
SYSTEM = (
    "You write Python modules. Reply with exactly one ```python fenced block holding the whole "
    "module, and nothing else."
)
PRELUDE = (
    "import sol\nglobals().update({k: v for k, v in vars(sol).items() if not k.startswith('__')})\n"
)
LOCK = threading.Lock()
CHECK_TIMEOUT = 30
MAX_TOKENS = int(os.environ.get("S4_MAX_TOKENS", "4000"))  # thinking-only models need more


def code_of(text: str) -> str:
    m = re.findall(r"```(?:python|py)?\n(.*?)```", text, re.S)
    return m[-1] if m else text


def check(group: str, code: str, test: str) -> tuple[bool, bool, str]:
    try:
        return check_worker(group, code, test)
    except OutputOverflow as e:
        return False, False, str(e)


def check_worker(group: str, code: str, test: str) -> tuple[bool, bool, str]:
    target = GROUPS[group][0]
    with tempfile.TemporaryDirectory(prefix="s4-") as work:
        d = Path(work)
        (d / "sol.py").write_text(code)
        (d / "t.py").write_text(PRELUDE + test + "\n")
        try:
            p = run_python(PY[target], ["-E", "-s", "t.py"], d, CHECK_TIMEOUT)
            ok, err = p.returncode == 0, p.stderr.strip()[-1500:]
        except subprocess.TimeoutExpired:
            ok, err = False, "timeout"
        deadline = time.monotonic() + CHECK_TIMEOUT
        try:
            f = run_python(
                PY["3.15"],
                ["-c", (S / "feature.py").read_text(), group, "sol.py"],
                d,
                CHECK_TIMEOUT,
            )
            feature = f.stdout.strip() if f.returncode == 0 else ""
            used = feature == "1"
            if feature in {"NameError", "SyntaxError"}:
                p = run_python(
                    PY[PREV[target]],
                    ["-E", "-s", "-c", "import sol"],
                    d,
                    deadline - time.monotonic(),
                )
                used = p.returncode != 0 and feature in p.stderr
        except subprocess.TimeoutExpired:
            print("S4 feature detection timed out", file=sys.stderr)
            used = False
    return ok, used, err


def kind(err: str) -> str:
    if not err:
        return ""
    last = err.strip().splitlines()[-1]
    return last.split(":")[0][:40]


def one(m: str, cond: str, rep: int, task: tuple) -> dict:
    group, tid, text, test = task
    target, era, feature = GROUPS[group]
    prompt = f"Target CPython {target}.\n\n{text}"
    if cond == "named":
        prompt += f"\n\nUse {feature}."
    c = model.make(m)
    msgs = [{"role": "user", "content": prompt}]
    r = c(SYSTEM, msgs, MAX_TOKENS)
    code1 = code_of(r["text"])
    ok1, used1, err1 = check(group, code1, test)
    rec = {
        "model": m,
        "cond": cond,
        "rep": rep,
        "task": tid,
        "group": group,
        "era": era,
        "pass1": ok1,
        "used1": used1,
        "err1": kind(err1),
        "code1": code1,
    }
    if ok1:
        rec |= {"pass2": True, "used2": used1, "err2": ""}
    else:
        msgs += [
            {"role": "assistant", "content": r["text"]},
            {
                "role": "user",
                "content": f"Running it under CPython {target} failed:\n\n{err1}\n\n"
                "Reply with the whole corrected module.",
            },
        ]
        r2 = c(SYSTEM, msgs, MAX_TOKENS)
        code2 = code_of(r2["text"])
        ok2, used2, err2 = check(group, code2, test)
        rec |= {"pass2": ok2, "used2": used2, "err2": kind(err2), "code2": code2}
    return rec


def main() -> None:
    out = Path(sys.argv[1])
    models = sys.argv[2].split(",")
    reps = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    done = set()
    if out.exists():
        for line in out.read_text().splitlines():
            r = json.loads(line)
            done.add((r["model"], r["cond"], r["rep"], r["task"]))
    jobs = [
        (m, c, rep, t)
        for rep in range(reps)
        for t in TASKS
        for c in ("plain", "named")
        for m in models
        if (m, c, rep, t[1]) not in done
    ]

    def go(j):
        try:
            rec = one(*j)
        except Exception as e:
            print("ERR", j[0], j[1], j[3][1], e, flush=True)
            return
        with LOCK, out.open("a") as fh:
            fh.write(json.dumps(rec) + "\n")
        print(
            rec["model"],
            rec["cond"],
            rec["task"],
            rec["pass1"],
            rec["used1"],
            rec["pass2"],
            flush=True,
        )

    with cf.ThreadPoolExecutor(workers) as ex:
        list(ex.map(go, jobs))


if __name__ == "__main__":
    main()
