"""S5: cost of second-class views. Runs each program on every executor and writes results.json.

Executors: yan interpreter (`yan run`), the checked machine (`yan run --backend machine`), a
Cranelift executable (`yan build --release --backend cranelift`) and Rust (rustc -C opt-level=3
-C overflow-checks=on, the repo's bench convention). Each run's stdout must equal Rust's.
Figures: callgrind instructions, wall median of 5, dhat allocations, source lines, binary size.

    uv run python bench/s5/run.py                  # everything
    uv run python bench/s5/run.py lexer csv        # a subset
    uv run python bench/s5/run.py table            # results.json as a markdown table
    S5_YAN=/path/to/yan uv run python bench/s5/run.py   # libyan_rt.a must sit beside yan
"""

import json
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

import gen

S = Path(__file__).resolve().parent
REPO = S.parent.parent
YAN = os.environ.get("S5_YAN", "yan")
WORK = Path(os.environ.get("S5_WORK", S / "work"))
DATA = S / "data"
RUNS = 5
SLOW_WALL = 60.0  # one wall run only above this
VALGRIND_MAX_WALL = 30.0  # no callgrind or dhat above this wall time
VALGRIND_JOBS = 3

PROGRAMS: dict[str, dict[str, Any]] = {
    "lexer": {"input": "lex.txt", "yan": ["idx.yn", "copy.yn"]},
    "csv": {"input": "data.csv", "yan": ["split.yn", "idx.yn"]},
    "iter": {"input": None, "yan": ["viewfield.yn", "idx.yn"]},
    "graph": {"input": None, "yan": ["arena.yn", "idx.yn"]},
}

# The interpreter deep-copies every `let` list argument (std `len` included), which makes these
# programs quadratic there; they get a scaling series at reduced sizes instead of a full run.
INTERP_FULL = {"lexer": True, "csv": True, "iter": False, "graph": False}
SCALING: dict[str, list[tuple[int, list[tuple[str, str]]]]] = {
    "iter": [(n, [("i < 400000", f"i < {n}")]) for n in (2000, 4000, 8000)],
    "graph": [
        (
            n,
            [
                ("let n = 40000", f"let n = {n}"),
                ("e < 200000", f"e < {5 * n}"),
                ("s * 1000", "s * 100"),
            ],
        )
        for n in (1000, 2000, 4000)
    ],
}


def sh(
    cmd: list[str], stdin: Path | None = None, timeout: float = 3600
) -> subprocess.CompletedProcess[str]:
    with open(stdin) if stdin else open(os.devnull) as f:
        return subprocess.run(cmd, stdin=f, capture_output=True, text=True, timeout=timeout)


def loc(path: Path) -> int:
    marks = ("//",) if path.suffix == ".rs" else ("--",)
    return sum(
        1 for ln in path.read_text().splitlines() if ln.strip() and not ln.strip().startswith(marks)
    )


def sizes(exe: Path) -> dict[str, int]:
    stripped = exe.with_suffix(".stripped")
    shutil.copy(exe, stripped)
    subprocess.run(["strip", str(stripped)], check=True)
    return {"bytes": exe.stat().st_size, "stripped_bytes": stripped.stat().st_size}


def yir_counts(src: Path) -> dict[str, int]:
    """Static counts in the elaborated Yan Core: inserted deep copies, slice copies, Ref reads."""
    text = sh([YAN, "view", "--as", "yir", str(src)]).stdout
    return {
        "copy": len(re.findall(r"= copy ", text)) + len(re.findall(r"\(copy ", text)),
        "slice": text.count("slice_clamped") + text.count("slice_exact"),
        "ref_get": text.count("std.arena.ref.get"),
        "ref_set": text.count("std.arena.ref.set"),
    }


def wall(cmd: list[str], stdin: Path | None) -> dict[str, Any]:
    ts: list[float] = []
    for _ in range(RUNS):
        t = time.perf_counter()
        sh(cmd, stdin)
        ts.append(time.perf_counter() - t)
        if ts[0] > SLOW_WALL:
            break
    return {"wall_s": statistics.median(ts), "wall_runs": len(ts), "wall_all_s": ts}


def callgrind(cmd: list[str], stdin: Path | None, tag: str) -> int | None:
    out = WORK / f"cg.{tag}.out"
    r = sh(["valgrind", "--tool=callgrind", f"--callgrind-out-file={out}", *cmd], stdin)
    m = re.search(r"Collected : (\d+)", r.stderr)
    return int(m.group(1)) if m else None


def dhat(cmd: list[str], stdin: Path | None, tag: str) -> dict[str, int] | None:
    out = WORK / f"dhat.{tag}.json"
    r = sh(["valgrind", "--tool=dhat", f"--dhat-out-file={out}", *cmd], stdin)
    tot = re.search(r"Total:\s+([\d,]+) bytes in ([\d,]+) blocks", r.stderr)
    peak = re.search(r"At t-gmax:\s+([\d,]+) bytes", r.stderr)
    if not tot:
        return None
    n = lambda s: int(s.replace(",", ""))  # noqa: E731
    return {
        "alloc_bytes": n(tot.group(1)),
        "alloc_blocks": n(tot.group(2)),
        "peak_bytes": n(peak.group(1)) if peak else -1,
    }


def first_line(r: subprocess.CompletedProcess[str]) -> str:
    lines = (r.stderr or r.stdout).strip().splitlines()
    return lines[0] if lines else f"exit {r.returncode}"


def main(names: list[str]) -> None:
    WORK.mkdir(parents=True, exist_ok=True)
    gen.main(DATA)
    commit = sh(["git", "-C", str(REPO), "rev-parse", "origin/main"]).stdout.strip()
    meta = {
        "main_commit": commit,
        "date": "2026-12-01",
        "yan": YAN,
        "rustc": sh(["rustc", "--version"]).stdout.strip(),
        "valgrind": sh(["valgrind", "--version"]).stdout.strip(),
        "host": f"{os.uname().sysname} {os.uname().machine}, {os.cpu_count()} vCPU",
        "rust_flags": "-C opt-level=3 -C overflow-checks=on",
        "yan_build": "yan build --release --backend cranelift",
    }
    hello = WORK / "hello.yn"
    hello.write_text('main() uses io =\n  io.print("x")\n')
    meta["interp_baseline_instructions"] = callgrind([YAN, "run", str(hello)], None, "hello")
    rows: list[dict[str, Any]] = []
    jobs: list[tuple[dict[str, Any], list[str], Path | None, str]] = []
    for name in names:
        p = PROGRAMS[name]
        d = S / "programs" / name
        stdin = DATA / p["input"] if p["input"] else None
        rexe = WORK / f"{name}.rust"
        subprocess.run(
            [
                "rustc",
                "-C",
                "opt-level=3",
                "-C",
                "overflow-checks=on",
                "-o",
                str(rexe),
                str(d / "main.rs"),
            ],
            check=True,
        )
        expect = sh([str(rexe)], stdin).stdout
        (WORK / f"{name}.expected").write_text(expect)
        cases: list[tuple[str, str, list[str], dict[str, Any]]] = [
            ("rust", "main.rs", [str(rexe)], {"loc": loc(d / "main.rs"), "binary": sizes(rexe)})
        ]
        for src in p["yan"]:
            f = d / src
            info: dict[str, Any] = {"loc": loc(f), "yir": yir_counts(f)}
            exe = WORK / f"{name}.{f.stem}.cranelift"
            b = sh([YAN, "build", "--release", "--backend", "cranelift", "-o", str(exe), str(f)])
            cases.append(
                (
                    "cranelift",
                    src,
                    [str(exe)],
                    {**info, "binary": sizes(exe)}
                    if b.returncode == 0
                    else {**info, "build_error": first_line(b)},
                )
            )
            cases.append(("machine", src, [YAN, "run", "--backend", "machine", str(f)], dict(info)))
            cases.append(("interp", src, [YAN, "run", str(f)], dict(info)))
        for executor, src, cmd, info in cases:
            row: dict[str, Any] = {
                "program": name,
                "variant": src,
                "executor": executor,
                "main_commit": commit,
                "date": "2026-12-01",
                **info,
            }
            rows.append(row)
            if "build_error" in info:
                row["status"] = "build-failed"
                continue
            if executor == "interp" and not INTERP_FULL[name]:
                row["status"] = "not-run"
                row["reason"] = (
                    "quadratic on the interpreter: every `let` list argument is deep-copied"
                )
                row["scaling"] = scaling(name, d / src)
                continue
            r = sh(cmd, stdin)
            if r.returncode != 0:
                row["status"] = "failed"
                row["diagnostic"] = first_line(r)
                continue
            row["status"] = "ok" if r.stdout == expect else "mismatch"
            row.update(wall(cmd, stdin))
            print(
                f"{name:6} {src:13} {executor:9} {row['status']} {row['wall_s']:.3f}s", flush=True
            )
            if row["wall_s"] <= VALGRIND_MAX_WALL:
                jobs.append((row, cmd, stdin, f"{name}.{Path(src).stem}.{executor}"))
            else:
                row["valgrind"] = f"skipped: wall above {VALGRIND_MAX_WALL:.0f} s"

    def measure(job: tuple[dict[str, Any], list[str], Path | None, str]) -> None:
        row, cmd, stdin, tag = job
        row["instructions"] = callgrind(cmd, stdin, tag)
        row["alloc"] = dhat(cmd, stdin, tag)
        print(f"valgrind {tag}: {row['instructions']}", flush=True)

    with ThreadPoolExecutor(VALGRIND_JOBS) as pool:
        list(pool.map(measure, jobs))
    (S / "results.json").write_text(json.dumps({"meta": meta, "rows": rows}, indent=1) + "\n")


def scaling(name: str, src: Path) -> list[dict[str, Any]]:
    out: list[dict[str, Any]] = []
    for n, subs in SCALING[name]:
        text = src.read_text()
        for a, b in subs:
            text = text.replace(a, b)
        f = WORK / f"{name}.{src.stem}.n{n}.yn"
        f.write_text(text)
        t = time.perf_counter()
        try:
            r = sh([YAN, "run", str(f)], timeout=600)
            out.append({"n": n, "wall_s": time.perf_counter() - t, "ok": r.returncode == 0})
        except subprocess.TimeoutExpired:
            out.append({"n": n, "wall_s": None, "ok": False, "timeout_s": 600})
    return out


def table() -> None:
    """Print results.json as the README's markdown table."""
    rows = json.loads((S / "results.json").read_text())["rows"]
    head = "program variant executor status instructions wall_ms allocs alloc_MB LOC stripped_KB"
    print("| " + " | ".join(h.replace("_", " ") for h in head.split()) + " |")
    print("|---|---|---|---|---:|---:|---:|---:|---:|---:|")
    for r in rows:
        ins = f"{r['instructions'] / 1e6:,.0f}M" if r.get("instructions") else "-"
        w = f"{r['wall_s'] * 1000:,.0f}" if r.get("wall_s") is not None else "-"
        a = r.get("alloc") or {}
        blocks = f"{a['alloc_blocks']:,}" if a else "-"
        mb = f"{a['alloc_bytes'] / 1e6:,.1f}" if a else "-"
        kb = (
            f"{r['binary']['stripped_bytes'] // 1024:,}"
            if r.get("binary") and r["executor"] in ("rust", "cranelift")
            else "-"
        )
        cells = [r["program"], r["variant"], r["executor"], r["status"], ins, w, blocks, mb]
        print("| " + " | ".join(str(c) for c in [*cells, r["loc"], kb]) + " |")


if __name__ == "__main__":
    if sys.argv[1:] == ["table"]:
        table()
    else:
        main(sys.argv[1:] or list(PROGRAMS))
