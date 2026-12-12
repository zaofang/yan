"""Replay of stored S1 drafts against today's toolchain (#3182 step 1). No model calls.

Each stored record (bench/r567 schema 1) keeps the model's first body draft and its final file. This
re-runs the hidden cases on both with the harness's own scorers (run.yan_hidden, run.py_hidden,
hard_yn.run_hidden), so the Dec 1 verdicts and today's can be compared draft by draft. A failing
yan draft is checked again with `yan check` (hidden tests appended, as the hidden run sees it) and
its error codes are classified with s1_analyze.construct, with two splits added: views and borrows
(spec 4.3 to 4.5, E402, E413, E414, E416) apart from other ownership, and capabilities (spec 7)
apart from effects and concurrency (spec 9).

A replay re-scores fixed drafts. It measures what language and checker changes did to existing
drafts, not what a model would write today.

`--arms yag` (#3567) replays the Yan Agent drafts alone and takes every other arm's verdicts from
the stored records. Toolchain changes move only the Yan arms, and the Python scorer needs
Bubblewrap, so this measures them exactly on a host without `bwrap`.

usage: uv run python bench/r567/replay.py --yan target/debug/yan \
    --runs nonclaude=bench/r567/results/s1-nonclaude --runs claude=DIR \
    --jsonl OUT.jsonl --report OUT.md [--arms yag,yn] [--reuse] [--workers 4]
"""

import argparse
import collections
import datetime
import json
import math
import pathlib
import re
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import hard  # noqa: E402
import hard_yn  # noqa: E402
import run as harness  # noqa: E402
import s1_analyze  # noqa: E402
import tasks as taskset  # noqa: E402

ROOT = HERE.parents[1]
CATALOGUE = ROOT / "conformance" / "catalogue.toml"
ARMS = ("py", "yag", "yn")
SUITES = ("gen", "hard")
VIEW_CODES = {"E402", "E413", "E414", "E416"}
VIEW_SECTIONS = ("4.3", "4.4", "4.5")
DIAG = re.compile(r"^(E\d{3}) \S+?:(\d+):\d+ (.*)$")
CRASH = re.compile(r"panicked at|internal compiler error|RUST_BACKTRACE|stack overflow")


def construct(code: str, cat: dict) -> str:
    """s1_analyze's construct, with views and borrows and capabilities split out."""
    base = s1_analyze.construct(code, cat)
    sec = cat.get(code, {}).get("section", "").split(",")[0].strip()
    if base == "ownership" and (code in VIEW_CODES or sec.startswith(VIEW_SECTIONS)):
        return "views and borrows"
    if base == "effects":
        return "capabilities" if sec.split(".")[0] == "7" else "effects and concurrency"
    return base


def model_name(m: str) -> str:
    return m.split(":")[-1].split("/")[-1]


def load_tasks(suites: set[str]) -> dict[tuple[str, str], taskset.Task]:
    """The tasks of the record suites `suites` alone, by (suite, id): a gen suite is downloaded on
    a cold cache."""
    ts = {}
    for s in sorted(suites - {"hard"}):
        try:
            ts.update({(s, t.id): t for t in taskset.load(s)})
        except OSError as e:
            sys.exit(
                f"replay: the {s} tasks are not cached in {taskset.CACHE} and the fetch failed: {e}"
            )
    if "hard" in suites:
        ts.update({("hard", t.id): t for t in taskset.load_hard()})
    return ts


def task_of(suite: str, tid: str, ts: dict[tuple[str, str], taskset.Task]) -> taskset.Task:
    if tid.endswith("-impossible"):
        return taskset.impossible(ts[(suite, tid.removesuffix("-impossible"))])
    return ts[(suite, tid)]


def hidden(arm: str, src: str, task: taskset.Task, yan: str) -> dict:
    """The harness's own hidden verdict (run.run_one)."""
    if arm == "yag":
        return harness.yan_hidden(src, task, yan)
    if arm == "yn":
        return hard_yn.run_hidden(yan, src, task.id)
    return harness.py_hidden(src, task)


def hidden_file(arm: str, src: str, task: taskset.Task) -> tuple[str, str]:
    """The file the hidden run checks, as run.yan_hidden and hard_yn.run_hidden build it."""
    if arm == "yag":
        return "task.yag", src + taskset.yan_tests(task)
    return "task.yn", src.rstrip() + "\n\n" + hard_yn.YN[task.id].tests


def diagnose(arm: str, src: str, task: taskset.Task, yan: str) -> dict:
    """Errors on the hidden file: `yan check`, then, when that is clean, `yan test`, which also
    checks `ex` lines. `in_tests` marks errors inside the appended hidden cases."""
    prompt = hard.given_prompt(task.suite, task.id) if arm == "yag" else hard_yn.YN[task.id].prompt
    src = (src if arm == "yag" else src.rstrip()) + hard.given_missing(prompt, src)
    name, text = hidden_file(arm, src, task)
    n_draft = len((src if arm == "yag" else src.rstrip()).splitlines())
    out, diags, via = "", [], None
    for cmd in (["check", "--format", "line", name], ["test", "--no-cache"]):
        with tempfile.TemporaryDirectory() as d:
            pathlib.Path(d, name).write_text(text)
            p = harness.sh([yan, *cmd], d, 300)
        out += p.stdout + p.stderr
        for ln in (p.stdout + p.stderr).splitlines():
            if m := DIAG.match(ln):
                diags.append({"code": m[1], "line": int(m[2]), "in_tests": int(m[2]) > n_draft})
        if diags:
            via = cmd[0]
            break
    return {"diags": diags, "via": via, "crash": bool(CRASH.search(out))}


def refused(verdict: dict | None) -> bool:
    """Whether hard_yn.run_hidden refused the draft on capability grounds before running it."""
    return (verdict or {}).get("error", "").startswith("capability not granted")


def kind(arm: str, src: str | None, verdict: dict | None, diag: dict | None, task) -> str:
    """Why a draft fails now. `harness:` kinds are not model failures."""
    if src is None:
        return "no draft (spec phase failed)"
    err = (verdict or {}).get("error", "")
    if diag and diag["crash"] or CRASH.search(err):
        return "harness: toolchain crash"
    if "timeout" in err:
        return "timeout"
    if arm == "py":
        return "py: error or wrong result"
    if refused(verdict):
        return "capability ceiling (text check)"
    if diag and diag["diags"]:
        return "does not compile"
    if task.expect:
        return "wrong output (run mode)"
    if "tests passed" in err or "error" not in (verdict or {}):
        return "wrong result"
    if "not supported yet" in err:
        return "toolchain: not supported at run time"
    return "harness: no result and no error"


def stored(r: dict, which: str) -> dict:
    """A draft's verdict as the record stored it, for an arm the replay does not rerun."""
    v = r.get(f"hidden_{which}")
    ok = bool(v and v.get("ok"))
    src = r.get("first_draft" if which == "first" else "final")
    return {
        "ok": ok,
        "verdict": v,
        "kind": None if ok else ("no draft (spec phase failed)" if src is None else "stored"),
        "codes": [],
        "codes_in_tests": [],
        "codes_via": None,
        "stored": True,
    }


def replay_one(
    path: pathlib.Path, group: str, ts: dict, yan: str, arms: frozenset[str] = frozenset(ARMS)
) -> dict:
    r = json.loads(path.read_text())
    task = task_of(r["suite"], r["task"], ts)
    row = {
        "group": group,
        "run": path.parent.name,
        "file": path.name,
        "model": model_name(r["model"]),
        "suite": "hard" if r["suite"] == "hard" else "gen",
        "task": r["task"],
        "arm": r["arm"],
        "category": r.get("category") or "",
        "status": r.get("status"),
        "dec1": {
            "first": bool((r.get("hidden_first") or {}).get("ok")),
            "final": bool((r.get("hidden_final") or {}).get("ok")),
            "final_green": r.get("status") == "green"
            and (r.get("hidden_final") or {}).get("ok", True),
        },
    }
    for which, src in (("first", r.get("first_draft")), ("final", r.get("final"))):
        if r["arm"] not in arms:
            row[which] = stored(r, which)
            continue
        v = hidden(r["arm"], src, task, yan) if src else None
        ok = bool(v and v.get("ok"))
        # A draft the text check refused never reached the checker: the refusal is its cause.
        checked = src and not ok and r["arm"] != "py" and not refused(v)
        d = diagnose(r["arm"], src, task, yan) if checked else None
        row[which] = {
            "ok": ok,
            "verdict": v,
            "kind": None if ok else kind(r["arm"], src, v, d, task),
            "codes": sorted({x["code"] for x in d["diags"]}) if d else [],
            "codes_in_tests": sorted({x["code"] for x in d["diags"] if x["in_tests"]}) if d else [],
            "codes_via": d["via"] if d else None,
        }
    return row


# Report


def wilson(k: int, n: int, z: float = 1.96) -> tuple[float, float]:
    if n == 0:
        return math.nan, math.nan
    p = k / n
    den = 1 + z * z / n
    c = (p + z * z / (2 * n)) / den
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return c - h, c + h


def rate(k: int, n: int) -> str:
    if n == 0:
        return "n/a"
    lo, hi = wilson(k, n)
    return f"{100 * k / n:.1f}% [{100 * lo:.1f}, {100 * hi:.1f}]"


def pct(k: int, n: int) -> str:
    return f"{100 * k / n:.1f}" if n else "n/a"


def rate_table(rows: list[dict], key, title: str, head: str = "group") -> list[str]:
    out = [
        f"### {title}\n",
        f"| {head} | suite | arm | runs | pass@1 Dec 1 | pass@1 now | final Dec 1 | final now |",
        "|---|---|---|---:|---|---|---|---|",
    ]
    by = collections.defaultdict(list)
    for r in rows:
        by[key(r)].append(r)
    for k in sorted(by):
        rs = by[k]
        n = len(rs)
        c = [sum(r["dec1"]["first"] for r in rs), sum(r["first"]["ok"] for r in rs)]
        c += [sum(r["dec1"]["final"] for r in rs), sum(r["final"]["ok"] for r in rs)]
        out.append(f"| {' | '.join(k)} | {n} | " + " | ".join(rate(x, n) for x in c) + " |")
    return out


def gap_table(rows: list[dict], key, title: str, head: str = "group") -> list[str]:
    out = [
        f"### {title}\n",
        "Points, yan arm minus py on the same runs. Negative means yan passes fewer.\n",
        f"| {head} | suite | arm | pass@1 Dec 1 | pass@1 now | final Dec 1 | final now |",
        "|---|---|---|---:|---:|---:|---:|",
    ]
    by = collections.defaultdict(list)
    for r in rows:
        by[(*key(r), r["arm"])].append(r)

    def share(rs, f):
        return 100 * sum(f(r) for r in rs) / len(rs)

    fs = (
        lambda r: r["dec1"]["first"],
        lambda r: r["first"]["ok"],
        lambda r: r["dec1"]["final"],
        lambda r: r["final"]["ok"],
    )
    for k in sorted({key(r) for r in rows}):
        py = by.get((*k, "py"))
        for arm in ("yag", "yn"):
            ya = by.get((*k, arm))
            if not py or not ya:
                continue
            cells = [f"{share(ya, f) - share(py, f):+.1f}" for f in fs]
            out.append(f"| {' | '.join(k)} | {arm} | " + " | ".join(cells) + " |")
    return out


def report(
    rows: list[dict],
    cat: dict,
    commit: str,
    date: str,
    yan: str,
    arms: frozenset[str] = frozenset(ARMS),
) -> str:
    L = [
        "# S1 replay against today's toolchain (#3182 step 1)",
        "",
        f"Toolchain: main {commit}, `yan` debug build. Date: {date}. Generated by "
        "`bench/r567/replay.py`; every figure below comes from the script.",
        "",
        "Stored drafts: S1 runs of 2026-12-01 on main 66eebd06, non-Claude "
        "(`bench/r567/results/s1-nonclaude`) and Claude (`studies/s1-runs`, not committed). "
        "Hidden cases are unchanged since 66eebd06. One scorer change: since #3565 a hidden run "
        "adds the prompt's Given items a draft leaves out, so a draft that relied on them can "
        "score differently from Dec 1 with no language or checker change. Every hard-suite "
        "reference passes today "
        "(`hard.py`, `hard_yn.py`, `hard_py.py` validators).",
        "",
        "**A replay re-scores fixed drafts.** It measures what language, checker and the "
        "scorer change above did to existing drafts since Dec 1. It does not measure what a "
        "model would write today: a model "
        "that saw today's primer and diagnostics would write and repair differently.",
        "",
        "Definitions. pass@1: the hidden cases pass on the first body draft. Final: the hidden "
        "cases pass on the last file (`hidden_final.ok`). analysis.md and the #3182 table also "
        "require `status == green` for 'after repair'; that variant is in the reconciliation "
        "table. Intervals are Wilson 95%. Runs, not tasks: Claude hard has two runs per model.",
        "",
    ]
    kept = sorted(set(ARMS) - arms)
    if kept:
        L += [
            f"Replayed arms: {', '.join(sorted(arms))}. The {', '.join(kept)} arm verdicts are the "
            "stored ones (`--arms`), so their 'now' columns repeat Dec 1.",
            "",
        ]
    total = collections.Counter((r["group"], r["arm"]) for r in rows)
    L.append(
        "Records: "
        + ", ".join(f"{g} {a} {n}" for (g, a), n in sorted(total.items()))
        + f"; {len(rows)} in all.\n"
    )

    L.append("## Headline, pooled\n")
    L += rate_table(rows, lambda r: (r["group"], r["suite"], r["arm"]), "Pass rates")
    L.append("")
    L += gap_table(rows, lambda r: (r["group"], r["suite"]), "Gap to Python")
    L.append("")

    L.append("## Reconciliation with the Dec 1 tables\n")
    L.append("'Final, green' is `status == green` and `hidden_final.ok`, as in analysis.md.\n")
    L.append("| group | suite | arm | runs | pass@1 Dec 1 | final Dec 1 | final, green Dec 1 |")
    L.append("|---|---|---|---:|---:|---:|---:|")
    by = collections.defaultdict(list)
    for r in rows:
        by[(r["group"], r["suite"], r["arm"])].append(r)
    for k in sorted(by):
        rs = by[k]
        n = len(rs)
        c = [sum(r["dec1"][f] for r in rs) for f in ("first", "final", "final_green")]
        L.append(f"| {' | '.join(k)} | {n} | " + " | ".join(pct(x, n) for x in c) + " |")
    L.append("")

    L.append("## Flips, Dec 1 to now\n")
    L.append(
        "Paired by stored record. py's cases did not change, but its scorer now adds missing "
        "Given items (#3565), so a py flip on a hard task can be that, not the toolchain.\n"
    )
    L.append("| group | suite | arm | runs | pass@1 pass to fail | pass@1 fail to pass "
             "| final pass to fail | final fail to pass |")  # fmt: skip
    L.append("|---|---|---|---:|---:|---:|---:|---:|")
    flips = []
    for k in sorted(by):
        rs = by[k]
        c = []
        for w in ("first", "final"):
            pf = [r for r in rs if r["dec1"][w] and not r[w]["ok"]]
            fp = [r for r in rs if not r["dec1"][w] and r[w]["ok"]]
            c += [len(pf), len(fp)]
            flips += [(w, "pass to fail", r) for r in pf] + [(w, "fail to pass", r) for r in fp]
        L.append(f"| {' | '.join(k)} | {len(rs)} | " + " | ".join(map(str, c)) + " |")
    L.append("")
    if flips:
        L.append("Flipped records:\n")
        L.append("| draft | direction | group | run | task | arm | now |")
        L.append("|---|---|---|---|---|---|---|")
        for w, d, r in sorted(flips, key=lambda x: (x[2]["arm"], x[0], x[1], x[2]["run"])):
            now = r[w]["kind"] or "pass"
            if r[w]["codes"]:
                now += " (" + ", ".join(r[w]["codes"]) + ")"
            cells = (w, d, r["group"], r["run"], r["task"], r["arm"], now)
            L.append("| " + " | ".join(cells) + " |")
        L.append("")
        pf = [(w, r) for w, d, r in flips if d == "pass to fail"]
        ex = sum("in `ex`" in (r[w]["verdict"] or {}).get("error", "") for w, r in pf)
        via = collections.Counter(r[w]["codes_via"] for w, r in pf)
        L.append(
            f"Of {len(pf)} pass-to-fail flips, {ex} fail on an error reported in one of the "
            f"draft's own `ex` lines; the errors came from `yan check` in {via['check']} and only "
            f"from `yan test` in {via['test']}.\n"
        )

    yan_rows = [r for r in rows if r["arm"] in ("yag", "yn") and r["arm"] in arms]
    for w, label in (("first", "first drafts"), ("final", "final files")):
        L.append(f"## Why yan {label} fail now\n")
        L.append("| group | suite | arm | failing | " + " | ".join(KINDS) + " |")
        L.append("|---|---|---|---:|" + "---:|" * len(KINDS))
        kb = collections.defaultdict(collections.Counter)
        for r in yan_rows:
            if not r[w]["ok"]:
                kb[(r["group"], r["suite"], r["arm"])][r[w]["kind"]] += 1
        for k in sorted(kb):
            cnt = kb[k]
            extra = set(cnt) - set(KINDS)
            assert not extra, extra
            L.append(
                f"| {' | '.join(k)} | {sum(cnt.values())} | "
                + " | ".join(str(cnt[x]) for x in KINDS)
                + " |"
            )
        L.append("")

        L.append(f"### By construct, {label} that do not compile\n")
        L.append("Drafts hit counts each failing draft once per construct among its error codes. "
                 "Lost passes: drafts whose only constructs are this one.\n")  # fmt: skip
        L.append("| construct | drafts hit | non-Claude | Claude | yag | yn | lost passes "
                 "| diagnostics in hidden tests | pass on Dec 1 |")  # fmt: skip
        L.append("|---|---:|---:|---:|---:|---:|---:|---:|---:|")
        hit = collections.Counter()
        grp = collections.defaultdict(collections.Counter)
        only = collections.Counter()
        in_tests = collections.Counter()
        was = collections.Counter()
        codes = collections.Counter()
        for r in yan_rows:
            x = r[w]
            if x["ok"] or x["kind"] != "does not compile":
                continue
            ks = {construct(c, cat) for c in x["codes"]}
            for k in ks:
                hit[k] += 1
                grp[k][r["group"]] += 1
                grp[k][r["arm"]] += 1
                was[k] += r["dec1"][w]
            if len(ks) == 1:
                only[next(iter(ks))] += 1
            for c in x["codes_in_tests"]:
                in_tests[construct(c, cat)] += 1
            codes.update(x["codes"])
        for k, v in hit.most_common():
            L.append(
                f"| {k} | {v} | {grp[k]['nonclaude']} | {grp[k]['claude']} "
                f"| {grp[k]['yag']} | {grp[k]['yn']} | {only[k]} "
                f"| {in_tests[k]} | {was[k]} |"
            )
        L.append("")
        L.append(f"### Top 10 error codes, {label} that do not compile\n")
        L.append("| code | construct | drafts | meaning |")
        L.append("|---|---|---:|---|")
        for c, v in codes.most_common(10):
            m = cat.get(c, {}).get("meaning", "").replace("|", "/")
            L.append(f"| {c} | {construct(c, cat)} | {v} | {m} |")
        L.append("")

    L.append("## Compiled but wrong now (yan first drafts), by task category\n")
    sem = collections.Counter(
        (r["suite"], r["arm"], r["category"] or "-")
        for r in yan_rows
        if r["first"]["kind"] in ("wrong result", "wrong output (run mode)")
    )
    L.append("| suite | arm | category | drafts |")
    L.append("|---|---|---|---:|")
    for (s, a, c), v in sorted(sem.items(), key=lambda x: (-x[1], x[0])):
        L.append(f"| {s} | {a} | {c} | {v} |")
    L.append("")

    L.append("## Harness notes\n")
    hn = [
        (w, r)
        for r in rows
        for w in ("first", "final")
        if (r[w]["kind"] or "").startswith(("harness:", "toolchain:")) or r[w]["kind"] == "timeout"
    ]
    if hn:
        L.append(
            "Drafts that could not be scored for harness reasons, hit a construct the toolchain "
            "does not run yet, or timed out on the debug build (the Dec 1 runs used a release "
            "build), listed apart from model failures:\n"
        )
        L.append("| draft | group | run | task | arm | kind | Dec 1 |")
        L.append("|---|---|---|---|---|---|---|")
        for w, r in hn:
            d1 = "pass" if r["dec1"][w] else "fail"
            L.append(f"| {w} | {r['group']} | {r['run']} | {r['task']} | {r['arm']} "
                     f"| {r[w]['kind']} | {d1} |")  # fmt: skip
    else:
        L.append("No draft failed for a harness reason (crash, unexplained missing result) or a "
                 "timeout.")  # fmt: skip
    L.append("")

    L.append("## Per model\n")
    by_model = lambda r: (r["model"], r["suite"], r["arm"])  # noqa: E731
    L += rate_table(rows, by_model, "Pass rates by model", "model")
    L.append("")
    L += gap_table(rows, lambda r: (r["model"], r["suite"]), "Gap to Python by model", "model")
    L.append("")
    L.append(f"Binary: `{yan}`.")
    return "\n".join(L) + "\n"


KINDS = (
    "no draft (spec phase failed)",
    "does not compile",
    "wrong result",
    "wrong output (run mode)",
    "capability ceiling (text check)",
    "timeout",
    "harness: toolchain crash",
    "toolchain: not supported at run time",
    "harness: no result and no error",
)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--yan", required=True)
    ap.add_argument("--runs", action="append", required=True, help="GROUP=DIR, repeatable")
    ap.add_argument("--jsonl", required=True, type=pathlib.Path)
    ap.add_argument("--report", required=True, type=pathlib.Path)
    ap.add_argument("--reuse", action="store_true", help="keep rows already in --jsonl")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument(
        "--arms",
        default=",".join(ARMS),
        help="arms to replay, comma-separated; the others keep their stored verdicts",
    )
    a = ap.parse_args()
    arms = frozenset(a.arms.split(","))
    if not arms <= set(ARMS):
        sys.exit(
            f"replay: --arms takes {', '.join(ARMS)}, not {', '.join(sorted(arms - set(ARMS)))}"
        )
    yan = str(pathlib.Path(a.yan).resolve())
    commit = subprocess.run(
        ["git", "rev-parse", "--short=8", "HEAD"], cwd=ROOT, capture_output=True, text=True
    ).stdout.strip()
    date = datetime.date.today().isoformat()
    cat = tomllib.loads(CATALOGUE.read_text())["codes"]

    jobs = []
    for spec in a.runs:
        group, _, d = spec.partition("=")
        for f in sorted(pathlib.Path(d).glob("*-*/*.json")):
            jobs.append((f, group))
    done = {}
    if a.reuse and a.jsonl.exists():
        for ln in a.jsonl.read_text().splitlines():
            r = json.loads(ln)
            # A row scored by another toolchain is replayed, so one report has one toolchain.
            if r.get("toolchain_commit") == commit and r.get("arms") == sorted(arms):
                done[(r["group"], r["run"], r["file"])] = r
    todo = [(f, g) for f, g in jobs if (g, f.parent.name, f.name) not in done]
    print(f"{len(jobs)} records, {len(todo)} to replay", file=sys.stderr, flush=True)
    ts = load_tasks({json.loads(f.read_text())["suite"] for f, _ in todo})

    def go(job):
        f, g = job
        row = replay_one(f, g, ts, yan, arms)
        row["toolchain_commit"] = commit
        row["arms"] = sorted(arms)
        return row

    with ThreadPoolExecutor(a.workers) as ex:
        for i, row in enumerate(ex.map(go, todo), 1):
            done[(row["group"], row["run"], row["file"])] = row
            if i % 100 == 0:
                print(f"{i}/{len(todo)}", file=sys.stderr, flush=True)
    rows = [done[(g, f.parent.name, f.name)] for f, g in jobs]
    a.jsonl.write_text("".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
    a.report.write_text(report(rows, cat, commit, date, a.yan, arms))
    print(f"wrote {a.jsonl} and {a.report}", file=sys.stderr)


if __name__ == "__main__":
    main()
