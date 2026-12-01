"""S1: how often each known authoring-error class recurs, per model.

usage: python s1_recur.py RUNS_DIR
Counts task runs (yan arms) whose repair reports match each class. Patterns are the classes of
docs/research/2026-12-01-llm-authoring-errors.md.
"""

import collections
import json
import re
import sys
from pathlib import Path

CLASSES = {
    "W806 (#2421)": r"\bW806\b",
    "tuple/set built-ins (#2423)": (
        r"(?i)(E203|E200|E201|E504)[^\n]*\b(tuple|set|frozenset)\b"
        r"|\b(tuple|set)\b[^\n]*(E203|E200)"
    ),
    "ex failures (#2427)": r"(?i)\bex\b[^\n]*\b(Err|fail)\b|\b(Err|fail)\b[^\n]*\bex\b",
    "empty literals (#2424)": r"\bE241\b",
    "match in contracts (#2426)": r"(?i)E100[^\n]*\bmatch\b|\bmatch\b[^\n]*E100",
    "bigint (#2425)": r"(?i)bigint",
    "E101 (#2281)": r"\bE101\b",
}


def texts(r: dict) -> list[str]:
    out = [c.get("report") or "" for c in r.get("lowering_candidates") or []]
    out += [(x.get("report") or "") for x in r.get("rounds") or [] if isinstance(x, dict)]
    out += [(r.get("hidden_first") or {}).get("error") or ""]
    return out


def main() -> None:
    hits: dict[str, dict[str, set]] = collections.defaultdict(lambda: collections.defaultdict(set))
    runs: dict[str, set] = collections.defaultdict(set)
    for f in sorted(Path(sys.argv[1]).glob("*/*.json")):
        r = json.loads(f.read_text())
        if r.get("arm") == "py":
            continue
        m = r["model"].split("/")[-1]
        key = f"{f.parent.name}/{f.name}"
        runs[m].add(key)
        blob = "\n".join(texts(r))
        for name, pat in CLASSES.items():
            if re.search(pat, blob):
                hits[name][m].add(key)
    models = sorted(runs)
    print("| class | " + " | ".join(models) + " | all |")
    print("|---|" + "---:|" * (len(models) + 1))
    total = sum(len(v) for v in runs.values())
    print("| yan task runs | " + " | ".join(str(len(runs[m])) for m in models) + f" | {total} |")
    for name in CLASSES:
        row = [len(hits[name][m]) for m in models]
        print(f"| {name} | " + " | ".join(map(str, row)) + f" | {sum(row)} |")


if __name__ == "__main__":
    main()
