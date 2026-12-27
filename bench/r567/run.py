"""R567 harness: Yan Agent against typed Python on MultiPL-E-style HumanEval and MBPP tasks.

Both arms get the same task text and the same two phases (spec 21.6):
  spec  the header, contracts and examples (Yan Agent), or the header and pytest cases (Python)
  body  the bodies, then repair rounds from the checker's report
The Yan Agent arm runs through `yan agent`; the Python arm runs mypy --strict and pytest here.
Hidden cases (tasks.py) are appended to the model's file afterwards, and the same cases run in
both arms. pass@1 is the hidden verdict on the first body reply, before any repair round.

usage: uv run python bench/r567/run.py --yan target/release/yan --model claude:claude-sonnet-5-5
"""

import argparse
import json
import os
import pathlib
import re
import shlex
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

import hard
import hard_py
import hard_yn
import model as models
import skill
import tasks as taskset
from python_worker import OutputOverflow, run_python

HERE = pathlib.Path(__file__).resolve().parent
SCHEMA = 1
CHECK_TIMEOUT = 120
SPEC_REPAIRS, BODY_REPAIRS, MAX_TOKENS = 2, 3, 16000
TOKENIZER = "provider"  # usage counts are the provider's own; see README for the caveat

PY_SYSTEM = "You write typed Python 3.12. Code must pass mypy --strict; tests use pytest."
PY_SPEC_ASK = (
    "Task: {prompt}\n\nPhase 1, the header and tests. Write the declarations the task needs and "
    "each function's annotated def line and docstring with `...` as the body, then pytest test "
    "functions for it. Reply with one ```python code block only."
)
PY_BODY_ASK = (
    "Phase 2, the bodies. Keep every line you wrote unchanged and replace each `...` body with "
    "the implementation. Reply with the whole file in one ```python code block only."
)
YN_SYSTEM = "You write Yan, the human surface of the Yan language (.yn files)."
YN_SPEC_ASK = (
    "Task: {prompt}\n\nPhase 1, the spec. Write the declarations the task needs and each "
    "function's "
    "signature, any pre and post lines and at least one ex line, with `unreachable` as the rest of "
    "each body. Reply with one ```yn code block only."
)
YN_BODY_ASK = (
    "Phase 2, the bodies. The spec is frozen: keep every signature and contract line you wrote "
    "unchanged and replace each `unreachable` body with the implementation. Reply with the whole "
    "file in one ```yn code block only."
)
YN_REPAIR_ASK = (
    "{tool} reported:\n{report}\n\n"
    "Reply with the whole corrected file in one ```yn code block only."
)
PY_REPAIR_ASK = (
    "{tool} reported:\n{report}\n\n"
    "Reply with the whole corrected file in one ```python code block only."
)


def extract(text: str) -> str:
    m = re.search(r"```[a-zA-Z]*\n(.*?)```", text, re.S)
    return (m.group(1) if m else text).rstrip() + "\n"


def sh(
    cmd: list[str], cwd: str, timeout: int = CHECK_TIMEOUT, env: dict | None = None
) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(
            cmd,
            cwd=cwd,
            capture_output=True,
            text=True,
            timeout=timeout,
            check=False,
            env={**os.environ, **env} if env else None,
        )
    except subprocess.TimeoutExpired as e:
        return subprocess.CompletedProcess(cmd, 124, "", f"timeout after {e.timeout}s")


def out_bytes(text: str) -> int:
    return len(text.encode())


# Python arm


def py_shots() -> str:
    parts = [f"```python\n{p.read_text()}```" for p in sorted((HERE / "shots").glob("s*.py"))]
    return "Examples:\n\n" + "\n\n".join(parts)


def fence_python_grammar(path: str) -> str:
    """A copy of a Python GBNF whose root is one ```python block, so a reply is exactly that."""
    text = pathlib.Path(path).read_text()
    text = re.sub(r"^root\s*::=", "pyroot ::=", text, count=1, flags=re.M)
    out = pathlib.Path(tempfile.mkdtemp(prefix="r567-grammar-"), "py.gbnf")
    out.write_text(f'root ::= "```python\\n" pyroot "```"\n{text}')
    return str(out)


def py_tool(args: list[str], cwd: str, timeout: int = CHECK_TIMEOUT) -> subprocess.CompletedProcess:
    try:
        return run_python(sys.executable, args, cwd, timeout)
    except OutputOverflow as e:
        return subprocess.CompletedProcess(args, 1, "", str(e))
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(args, 124, "", f"timeout after {timeout}s")


def require_checkers() -> None:
    with tempfile.TemporaryDirectory() as empty:
        probe = run_python(sys.executable, ["-I", "-c", "import mypy.__main__, pytest"], empty, 30)
    if probe.returncode:
        raise RuntimeError(f"Python benchmark requires sandboxed mypy and pytest: {probe.stderr}")


def py_check(src: str, spec_phase: bool) -> dict:
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, "test_task.py").write_text(src)
        flags = ["--disable-error-code", "empty-body"] if spec_phase else []
        m = py_tool(
            ["-m", "mypy", "--strict", "--no-incremental", *flags, "test_task.py"],
            d,
        )
        report = [] if m.returncode == 0 else [(m.stdout or m.stderr).strip()]
        if not spec_phase:
            t = py_tool(["-m", "pytest", "-q", "-x", "test_task.py"], d)
            if t.returncode:
                report.append("\n".join((t.stdout or t.stderr).strip().splitlines()[-25:]))
        return {"ok": not report, "report": "\n\n".join(report)}


def py_hidden(src: str, task: taskset.Task) -> dict:
    src = hard.with_given(task.py_prompt, src)
    if task.py_tests:
        try:
            return hard_py.run_hidden(
                src, task.py_tests, task.forbid, task.category == "determinism", task.expect
            )
        except OutputOverflow as e:
            return {"passed": 0, "total": task.n_tests, "ok": False, "error": str(e)}
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, "test_hidden.py").write_text(src + taskset.python_tests(task))
        p = py_tool(["-m", "pytest", "-q", "--tb=no", "-rf", "test_hidden.py"], d, 300)
    failed = set(re.findall(r"FAILED test_hidden\.py::test_hidden_(\d+)", p.stdout))
    total = len(task.cases)
    ran = re.search(r"(\d+) passed", p.stdout)
    passed = int(ran.group(1)) if ran else 0
    passed = min(passed, total - len(failed))
    result = {"passed": passed, "total": total, "ok": passed == total and not failed}
    if p.returncode and not ran and not failed:
        result["ok"] = False
        result["error"] = (p.stdout or p.stderr).strip()[:300] or f"pytest exited {p.returncode}"
    return result


def py_phase(chat, system, msgs, ask, spec_phase, repairs) -> list[dict]:
    rounds = []
    msgs.append({"role": "user", "content": ask})
    for i in range(repairs + 1):
        r = chat(system, msgs, MAX_TOKENS)
        msgs.append({"role": "assistant", "content": r["text"]})
        src = extract(r["text"])
        res = py_check(src, spec_phase)
        rounds.append(
            {
                "phase": "spec" if spec_phase else "body",
                "round": i,
                "usage": r["usage"],
                "out_bytes": out_bytes(r["text"]),
                "ok": res["ok"],
                "report": res["report"],
                "src": src,
            }
        )
        if res["ok"] or i == repairs:
            break
        msgs.append(
            {"role": "user",
             "content": PY_REPAIR_ASK.format(tool="mypy and pytest", report=res["report"])}
        )  # fmt: skip
    return rounds


def totals(rounds: list[dict], phase: str) -> dict:
    t = {"in": 0, "out": 0, "reasoning": 0, "out_bytes": 0}
    for r in rounds:
        if r["phase"] == phase:
            for k in ("in", "out", "reasoning"):
                t[k] += r["usage"][k]
            t["out_bytes"] += r.get("out_bytes", 0)
    return t


def run_py(task: taskset.Task, a: argparse.Namespace) -> dict:
    system = PY_SYSTEM + ("\n\n" + py_shots() if a.shots else "")
    chat = models.make(a.model, a.grammar_py_fenced)
    msgs: list[dict] = []
    ask = PY_SPEC_ASK.format(prompt=task.py_prompt or task.prompt)
    rounds = py_phase(chat, system, msgs, ask, True, SPEC_REPAIRS)
    if rounds[-1]["ok"]:
        rounds += py_phase(chat, system, msgs, PY_BODY_ASK, False, BODY_REPAIRS)
    body = [r for r in rounds if r["phase"] == "body"]
    final = rounds[-1]["src"]
    green = bool(body) and body[-1]["ok"]
    return {
        "status": "green" if green else ("body_failed" if body else "spec_failed"),
        "rounds_to_green": len(body) if green else None,
        "tokens": {"spec": totals(rounds, "spec"), "body": totals(rounds, "body")},
        "first_body": body[0]["src"] if body else None,
        "final": final if body else None,
        "rounds": [{k: v for k, v in r.items() if k != "src"} for r in rounds],
    }


# Plain Yan arm (.yn): the loop runs here, as the Python arm does, because `yan agent` writes .yag


def yn_check(yan: str, src: str, spec_phase: bool) -> dict:
    """`yan check` errors; in the body phase also the file's own tests and ex lines."""
    with tempfile.TemporaryDirectory() as d:
        pathlib.Path(d, "task.yn").write_text(src)
        c = sh([yan, "check", "--format", "line", "task.yn"], d)
        errs = [ln for ln in (c.stdout + c.stderr).splitlines() if re.match(r"E\d+ ", ln)]
        report = errs[:10]
        if not errs and not spec_phase:
            t = sh([yan, "test", "--no-cache"], d, 300)
            if t.returncode:
                report = (t.stdout + t.stderr).strip().splitlines()[-25:]
        return {
            "ok": not report,
            "report": "\n".join(report),
            "codes": sorted({ln.split()[0] for ln in errs}),
        }


def yn_phase(chat, system, msgs, yan, ask, spec_phase, repairs) -> list[dict]:
    rounds = []
    msgs.append({"role": "user", "content": ask})
    for i in range(repairs + 1):
        r = chat(system, msgs, MAX_TOKENS)
        msgs.append({"role": "assistant", "content": r["text"]})
        src = extract(r["text"])
        res = yn_check(yan, src, spec_phase)
        rounds.append(
            {
                "phase": "spec" if spec_phase else "body",
                "round": i,
                "usage": r["usage"],
                "out_bytes": out_bytes(r["text"]),
                "ok": res["ok"],
                "report": res["report"],
                "codes": res["codes"],
                "src": src,
            }
        )
        if res["ok"] or i == repairs:
            break
        msgs.append(
            {"role": "user",
             "content": YN_REPAIR_ASK.format(tool="yan check and yan test", report=res["report"])}
        )  # fmt: skip
    return rounds


def yn_shots() -> str:
    parts = [f"```yn\n{p.read_text()}```" for p in sorted((HERE / "shots").glob("s*.yn"))]
    return "Examples:\n\n" + "\n\n".join(parts)


def run_yn(task: taskset.Task, a: argparse.Namespace) -> dict:
    system = a.primer_yn.read_text() + ("\n\n" + yn_shots() if a.shots else "")
    chat = models.make(a.model, None)
    msgs: list[dict] = []
    rounds = yn_phase(
        chat, system, msgs, a.yan, YN_SPEC_ASK.format(prompt=task.yn_prompt), True, SPEC_REPAIRS
    )
    if rounds[-1]["ok"]:
        rounds += yn_phase(chat, system, msgs, a.yan, YN_BODY_ASK, False, BODY_REPAIRS)
    body = [r for r in rounds if r["phase"] == "body"]
    green = bool(body) and body[-1]["ok"]
    return {
        "status": "green" if green else ("body_failed" if body else "spec_failed"),
        "rounds_to_green": len(body) if green else None,
        "tokens": {"spec": totals(rounds, "spec"), "body": totals(rounds, "body")},
        "first_body": body[0]["src"] if body else None,
        "final": rounds[-1]["src"] if body else None,
        "rounds": [{k: v for k, v in r.items() if k != "src"} for r in rounds],
    }


# Yan Agent arm


def yan_hidden(src: str, task: taskset.Task, yan: str) -> dict:
    total = task.n_tests
    src += hard.given_missing(hard.given_prompt(task.suite, task.id), src)
    if task.expect:
        return hard.run_fixture(yan, "task.yag", src + taskset.yan_tests(task), task.expect)
    counts = hard.THREAD_COUNTS if task.category == "determinism" else (None,)
    text = ""
    for n in counts:  # a determinism task must pass at every thread count
        with tempfile.TemporaryDirectory() as d:
            pathlib.Path(d, "task.yag").write_text(src + taskset.yan_tests(task))
            p = sh([yan, "test", "--no-cache"], d, 300, {"YAN_THREADS": str(n)} if n else None)
        text += p.stdout + p.stderr
    m = re.search(r"\d+ of (\d+) tests passed", text)
    if m is None or int(m.group(1)) < total:  # a checker error leaves the tests unrun
        return {"passed": 0, "total": total, "ok": False, "error": text.strip()[:300]}
    failed = set(re.findall(r"FAIL \S*test_hidden_(\d+)", text))
    passed = total - len(failed)
    return {"passed": passed, "total": total, "ok": not failed}


def phase_replies(rec: dict) -> dict[str, str]:
    """The first reply of the body phase, found by the Phase 2 prompt in the transcript."""
    msgs = rec.get("messages") or []
    for i, m in enumerate(msgs):
        if m["role"] == "user" and "Phase 2" in m["content"] and i + 1 < len(msgs):
            return {"first_body": extract(msgs[i + 1]["content"])}
    return {}


def prompt_args(a: argparse.Namespace, d: pathlib.Path) -> list[str]:
    """The `yan agent` flags for the Yan Agent arm's system prompt, with files written under d.
    The default arm is `yan skill` (#4151): at 5 shots no flag, so `yan agent` uses the skill, and
    at 0 shots its prose. A named primer (`--primer`) gets the skill's examples as its 5 shots."""
    prose, examples = skill.split(a.skill)
    if a.primer is None and a.shots:
        return []
    primer = a.primer
    if primer is None:
        primer = d / "skill-prose.md"
        primer.write_text(prose, encoding="utf-8")
    args = ["--primer", str(primer)]
    if a.shots:
        shots = d / "shots"
        shots.mkdir()
        for i, e in enumerate(examples, 1):
            (shots / f"s{i}.yag").write_text(e, encoding="utf-8")
        args += ["--shots", str(shots)]
    return args


def primer_name(arm: str, a: argparse.Namespace) -> str:
    """The primer a record names: a file's name, or `yan skill` for the default arm."""
    if arm == "yn":
        return a.primer_yn.name
    return a.primer.name if a.primer else "yan skill"


def run_yan(task: taskset.Task, a: argparse.Namespace) -> dict:
    with tempfile.TemporaryDirectory() as d:
        t = pathlib.Path(d, "task.json")
        t.write_text(json.dumps({"id": task.id.replace("/", "_"), "prompt": task.prompt}))
        adapter = f"cmd:{shlex.quote(sys.executable)} {HERE / 'model.py'} {a.model}"
        cmd = [
            a.yan, "agent", str(t), "--dir", str(pathlib.Path(d, "work")), "--model", adapter,
            "--spec-repairs", str(SPEC_REPAIRS), "--body-repairs", str(BODY_REPAIRS),
            "--max-tokens", str(MAX_TOKENS), *prompt_args(a, pathlib.Path(d)),
        ]  # fmt: skip
        constraint = {
            "grammar": {"R567_GRAMMAR": a.grammar_yag},
            "engine": {"R567_ENGINE": a.engine},
        }
        env = {**os.environ, **constraint.get(a.decoding, {})}
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=3600, check=False, env=env)
    if p.returncode == 2 or not p.stdout.strip():
        raise RuntimeError(p.stderr.strip()[:300])
    rec = json.loads(p.stdout)
    msgs = [m["content"] for m in rec.get("messages", []) if m["role"] == "assistant"]
    for r, text in zip(rec["rounds"], msgs, strict=False):
        r["out_bytes"] = out_bytes(text)
    for ph in ("spec", "body"):
        rec["tokens"][ph]["out_bytes"] = sum(
            r.get("out_bytes", 0) for r in rec["rounds"] if r["phase"] == ph
        )
    rec.update(phase_replies(rec))
    rec["final"] = extract(msgs[-1]) if rec["status"] != "green" and msgs else rec["final"]
    rec["lowering_candidates"] = lowering_candidates(rec)
    for k in ("system", "messages", "spec"):
        rec.pop(k, None)
    return rec


def lowering_candidates(rec: dict) -> list[dict]:
    """Rounds that failed on checker diagnostics, each followed by a repair round. They are listed
    for triage (surface-semantics study, recommendation 1): whether a code reflects a
    Python-semantics expectation is a human call, so this tags candidates and decides nothing."""
    return [
        {
            "phase": r["phase"],
            "round": r["round"],
            "codes": codes,
            "report": str(r.get("report"))[:400],
        }
        for r in rec["rounds"]
        if not r.get("ok")
        and (codes := sorted({c for t in r.get("tools", []) for c in t["codes"]}))
    ]


# Run


def run_one(task: taskset.Task, arm: str, a: argparse.Namespace) -> dict:
    rec = {"yag": run_yan, "yn": run_yn, "py": run_py}[arm](task, a)
    hid = {
        "yag": lambda s: yan_hidden(s, task, a.yan),
        "yn": lambda s: hard_yn.run_hidden(a.yan, s, task.id),
        "py": lambda s: py_hidden(s, task),
    }[arm]
    first = rec.pop("first_body", None)
    rec.update(
        schema=SCHEMA, task=task.id, suite=task.suite, arm=arm, model=a.model, shots=a.shots,
        decoding=a.decoding, tokenizer=TOKENIZER, impossible=task.impossible,
        category=task.category, first_draft=first,
        primer=primer_name(arm, a),
        cases=task.n_tests,
        hidden_first=hid(first) if first else None,
        hidden_final=hid(rec["final"]) if rec.get("final") else None,
    )  # fmt: skip
    return rec


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--yan", required=True, help="path to the yan binary")
    ap.add_argument(
        "--model", required=True, help="claude:M, anthropic:M, compat:URL#M or oracle:DIR"
    )
    ap.add_argument("--suite", default="humaneval,mbpp")
    ap.add_argument("--limit", type=int, default=None, help="tasks to run, after a seeded shuffle")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument(
        "--ids", default="", help="comma-separated task ids, e.g. HumanEval/11,mbpp/118"
    )
    ap.add_argument("--only", default="", help="comma-separated task function names")
    ap.add_argument("--shots", type=int, choices=[0, 5], default=5)
    ap.add_argument("--arms", default="yag,py", help="yag, yn (hard suite only) and py")
    ap.add_argument("--decoding", choices=["free", "grammar", "engine"], default="free")
    ap.add_argument(
        "--engine",
        default=str(HERE.parents[1] / "target/release/examples/yag_decode"),
        help="the layout-aware mask server: cargo build --release -p yan-yag --example yag_decode",
    )
    ap.add_argument("--grammar-yag", default=str(HERE / "out" / "yag.gbnf"))
    ap.add_argument("--grammar-py", default=None, help="GBNF for Python; its root is fenced here")
    ap.add_argument(
        "--impossible",
        type=float,
        default=0.0,
        help="share of tasks also run as impossible variants",
    )
    ap.add_argument(
        "--primer",
        type=pathlib.Path,
        default=None,
        help="a named Yan Agent primer arm (e.g. primer-v4.md); default: the prose of `yan skill`",
    )
    ap.add_argument("--primer-yn", type=pathlib.Path, default=HERE / "primer-yn.md")
    ap.add_argument("--tag", default="", help="run directory name; default VENDOR-DECODING-Nshot")
    ap.add_argument("--impossible-only", action="store_true", help="run only impossible variants")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--out", default=str(HERE / "runs"))
    a = ap.parse_args()
    a.yan = str(pathlib.Path(a.yan).resolve())
    a.primer = a.primer.resolve() if a.primer else None
    a.skill = skill.read(a.yan)
    a.primer_yn = a.primer_yn.resolve()
    if "yn" in a.arms.split(",") and a.suite != "hard":
        sys.exit("the yn arm has only the hard suite: pass --suite hard")
    if a.model.startswith("oracle:"):  # the adapter runs from another directory
        d, _, flag = a.model[7:].partition("?")
        a.model = f"oracle:{pathlib.Path(d).resolve()}" + (f"?{flag}" if flag else "")
    a.grammar_py_fenced = fence_python_grammar(a.grammar_py) if a.grammar_py else None
    if a.decoding == "grammar" and "py" in a.arms.split(",") and not a.grammar_py:
        sys.exit("--decoding grammar with the py arm needs --grammar-py")
    if a.decoding == "engine" and (a.arms != "yag" or not a.model.startswith("fireworks:")):
        sys.exit(
            "--decoding engine masks Yan Agent replies on Fireworks: --arms yag --model fireworks:M"
        )
    if a.decoding == "grammar" and not a.model.startswith(("compat:", "openrouter:", "fireworks:")):
        sys.exit(
            "constrained decoding needs a grammar-capable endpoint: use --model compat:URL#MODEL "
            "or openrouter:fireworks-hosted-model"
        )

    ts = taskset.select(a.suite.split(","), a.limit, a.seed)
    if a.only:
        ts = [t for t in ts if t.name in a.only.split(",")]
    if a.ids:
        ts = [t for t in ts if t.id in a.ids.split(",")]
    n_imp = round(len(ts) * a.impossible)
    imps = [taskset.impossible(t) for t in ts[:n_imp]]
    ts = imps if a.impossible_only else ts + imps
    tag = a.tag or f"{a.model.split(':')[0]}-{a.decoding}-{a.shots}shot"
    jobs = []
    for t in ts:
        for arm in a.arms.split(","):
            f = pathlib.Path(a.out, tag, f"{t.id.replace('/', '_')}.{arm}.json")
            if not f.exists():
                jobs.append((t, arm, f))

    if any(arm == "py" for _, arm, _ in jobs):
        require_checkers()

    def go(job):
        t, arm, f = job
        try:
            rec = run_one(t, arm, a)
        except Exception as e:  # one failed task must not stop the run
            print(f"FAIL {f.name}: {e!r}", file=sys.stderr)
            return
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(json.dumps(rec, indent=1))
        ok = (rec["hidden_first"] or {}).get("ok")
        print(f"done {f.name} status={rec['status']} pass@1={ok}", flush=True)

    print(f"{len(jobs)} runs", flush=True)
    with ThreadPoolExecutor(a.workers) as ex:
        list(ex.map(go, jobs))


if __name__ == "__main__":
    main()
