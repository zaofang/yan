"""S1: classify LLM authoring errors in yan by construct.

usage: python analyze.py RUNS_DIR CATALOGUE
Reads hard-*/ and gen-*/ run records (bench/r567 schema 1).
"""

import collections
import json
import re
import sys
import tomllib
from pathlib import Path

CODE = re.compile(r"\b([EWP]\d{3})\b")
SKIP = {"P003"}
OVERRIDE = {
    "E200": "names and std API",
    "E203": "names and std API",
    "E315": "failure handling",
    "E101": "syntax",
    "E110": "syntax",
    "W806": "agent rules",
}  # "the patch introduces N errors": a wrapper, not a cause


def construct(code: str, cat: dict) -> str:
    e = cat.get(code)
    if not e:
        return "toolchain" if code.startswith("P") else "unknown"
    sec = e["section"].split(",")[0].strip()
    top = sec.split(".")[0]
    m = e["meaning"].lower()
    if code in OVERRIDE:
        return OVERRIDE[code]
    if re.search(r"\b(match|pattern|patterns|exhaustive|variant|case)\b", m):
        return "patterns"
    if top in {"13", "14", "15", "16"}:
        return "syntax"
    if top in {"4", "5", "6"}:
        return "ownership"
    if top in {"7", "9"}:
        return "effects"
    if top == "8":
        return "contracts"
    if top in {"3", "10"}:
        return "types"
    if top == "11":
        return "numbers"
    if top == "17":
        return "names and std API"
    if top in {"18", "21"}:
        return "agent rules"
    return f"other ({top})"


def rounds(r: dict) -> list[dict]:
    rs = r.get("rounds") or []
    return rs if isinstance(rs, list) else []


def codes_of(rd: dict) -> list[str]:
    out = []
    for t in rd.get("tools") or []:
        out += t.get("codes") or []
    if not out and rd.get("report"):
        out = CODE.findall(str(rd["report"]))
    return [c for c in out if c not in SKIP]


def main() -> None:
    runs, cat = Path(sys.argv[1]), tomllib.loads(Path(sys.argv[2]).read_text())["codes"]
    recs = []
    for f in sorted(runs.glob("*-*/*.json")):
        r = json.loads(f.read_text())
        r["_run"] = f.parent.name
        recs.append(r)
    by = collections.defaultdict(list)
    for r in recs:
        by[(r["_run"].split("-r")[0].split("-")[0], r["model"].split(":")[-1], r["arm"])].append(r)

    print("## Pass rates\n")
    print("| suite | model | arm | tasks | pass@1 | after repair | first draft compiles |")
    print("|---|---|---|---:|---:|---:|---:|")
    for (suite, model, arm), rs in sorted(by.items()):
        n = len(rs)
        p1 = sum(1 for r in rs if (r.get("hidden_first") or {}).get("ok"))
        pf = sum(
            1
            for r in rs
            if r.get("status") == "green" and (r.get("hidden_final") or {}).get("ok", True)
        )
        fc = sum(1 for r in rs if rounds(r) and rounds(r)[0].get("ok") in (True, "True"))
        print(f"| {suite} | {model} | {arm} | {n} | {p1 / n:.0%} | {pf / n:.0%} | {fc / n:.0%} |")

    print("\n## Diagnostics in failed rounds, yan arms, by construct\n")
    cons = collections.Counter()
    tasks = collections.defaultdict(set)
    codes = collections.Counter()
    firsts = collections.Counter()
    for r in recs:
        if r["arm"] not in ("yag", "yn"):
            continue
        for i, rd in enumerate(rounds(r)):
            if rd.get("ok") in (True, "True"):
                continue
            for c in set(codes_of(rd)):
                k = construct(c, cat)
                cons[k] += 1
                codes[c] += 1
                tasks[k].add((r["_run"], r["task"], r["arm"]))
                if i == 0:
                    firsts[k] += 1
    total = sum(cons.values())
    print("| construct | diagnostics | share | first-round | task runs hit |")
    print("|---|---:|---:|---:|---:|")
    for k, v in cons.most_common():
        print(f"| {k} | {v} | {v / total:.0%} | {firsts[k]} | {len(tasks[k])} |")
    print("\n## Top codes\n")
    print("| code | construct | count | meaning |")
    print("|---|---|---:|---|")
    for c, v in codes.most_common(25):
        print(f"| {c} | {construct(c, cat)} | {v} | {cat.get(c, {}).get('meaning', '')} |")

    print("\n## Compiled but wrong at first draft (hidden tests), by task category\n")
    sem = collections.Counter()
    for r in recs:
        hf = r.get("hidden_first") or {}
        if hf and not hf.get("ok") and r["arm"] in ("yag", "yn"):
            sem[(r["arm"], r.get("category"))] += 1
    for (arm, cat_), v in sem.most_common():
        print(f"- {arm} {cat_}: {v}")


if __name__ == "__main__":
    main()
