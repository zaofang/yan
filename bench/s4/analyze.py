"""Summarize S4 results: pass rates and feature use by group, era and model.

usage: uv run python bench/s4/analyze.py OUT.jsonl
"""

import collections
import json
import sys
from pathlib import Path

GROUPS = ["G695", "TA", "F701", "D696", "T750", "F649", "L810", "U798", "FD814"]
ERAS = ["3.12", "3.13", "3.14", "3.15"]


def pct(a: int, b: int) -> str:
    return f"{100 * a / b:.0f}%" if b else "-"


def row(label: list[str], xs: list[dict]) -> str:
    n = len(xs)
    cells = [
        str(n),
        pct(sum(r["pass1"] for r in xs), n),
        pct(sum(r["pass2"] for r in xs), n),
        pct(sum(r["used1"] for r in xs), n),
        pct(sum(r["pass1"] and r["used1"] for r in xs), n),
    ]
    return "| " + " | ".join(label + cells) + " |"


def main() -> None:
    recs = [json.loads(line) for line in Path(sys.argv[1]).read_text().splitlines()]
    head = "n | pass@1 | after repair | first draft uses feature | pass and uses"
    print(f"| group | era | cond | {head} |\n|---|---|---|---:|---:|---:|---:|---:|")
    for g in GROUPS:
        for c in ("plain", "named"):
            xs = [r for r in recs if r["group"] == g and r["cond"] == c]
            if xs:
                print(row([g, xs[0]["era"], c], xs))
    print(f"\n| era | cond | {head} |\n|---|---|---:|---:|---:|---:|---:|")
    for e in ERAS:
        for c in ("plain", "named"):
            print(row([e, c], [r for r in recs if r["era"] == e and r["cond"] == c]))
    print("\nnamed condition, pass and uses, by model and era\n")
    print("| model | " + " | ".join(ERAS) + " |\n|---|" + "---:|" * len(ERAS))
    for m in sorted({r["model"] for r in recs}):
        cells = []
        for e in ERAS:
            xs = [r for r in recs if r["era"] == e and r["cond"] == "named" and r["model"] == m]
            cells.append(pct(sum(r["pass1"] and r["used1"] for r in xs), len(xs)))
        print(f"| {m} | " + " | ".join(cells) + " |")
    print("\nfirst-draft failures (group, error):")
    errs = collections.Counter((r["group"], r["err1"]) for r in recs if not r["pass1"])
    for k, v in errs.most_common():
        print(f"- {k[0]} {k[1]}: {v}")


if __name__ == "__main__":
    main()
