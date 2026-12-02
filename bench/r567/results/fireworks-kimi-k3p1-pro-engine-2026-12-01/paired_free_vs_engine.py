import json
import sys
from pathlib import Path

sys.path.insert(0, "bench/r567")
from paired import sign_p


def load(d):
    out = {}
    for f in Path(d).glob("*.yag.json"):
        r = json.loads(f.read_text())
        if r.get("impossible"):
            continue
        out[r["task"]] = (
            (r.get("hidden_first") or {}).get("ok", False),
            bool((r.get("hidden_final") or {}).get("ok", False)),
        )
    return out


for name, free, eng in [("kimi", sys.argv[1], sys.argv[2]), ("deepseek", sys.argv[3], sys.argv[4])]:
    a, b = load(free), load(eng)
    tasks = sorted(a)  # free has all 50; a task with no engine record failed
    for k, lab in [(0, "first"), (1, "after repair")]:
        eo = sum(b.get(t, (False, False))[k] and not a[t][k] for t in tasks)
        fo = sum(a[t][k] and not b.get(t, (False, False))[k] for t in tasks)
        both = sum(a[t][k] and b.get(t, (False, False))[k] for t in tasks)
        neither = len(tasks) - both - eo - fo
        counts = f"both={both} engine_only={eo} free_only={fo} neither={neither}"
        print(name, lab, f"n={len(tasks)} {counts} p={sign_p(eo, fo):.4f}")
