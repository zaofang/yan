"""Ownership grid (#2161, #1500 matrix item 4): one program per consuming position, source kind
and later use of the source, each run through the oracle of #1500.

A cell passes when `yan check` rejects it with E401 or E413 only, or when it runs with the same
stdout and exit status on the interpreter, on native with `live: 0` and on the machine under
`--ub=deny-leaks`. A cell whose source is used once (later use `none`) must be accepted, except
that moving a list element out is E413 (spec 4.2, `let` of a projection). A cell
listed in tools/ownergrid_allow.toml is expected to fail (its issue owns the fix); an entry that
passes is stale and fails the run.

`--emit DIR` writes every passing cell as a conformance case: a run case with the interpreter's
stdout, or a fail case with the first diagnostic's code and position.
"""

import argparse
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from tools import difftest, nativelive

ROOT = difftest.ROOT
ALLOWLIST = ROOT / "tools" / "ownergrid_allow.toml"
MOVE_CODES = {"E401", "E413"}
DIAG = re.compile(r"^([EWN]\d{2,4}) \S+?:(\d+):(\d+) ", re.M)
LIVE = re.compile(r"^live: (\d+)$", re.M)

PRELUDE = """\
class H:
    s: str

type T = A(s: str) | B()

def sink(take s: str) -> int:
    return s.char_count()

def nothing(k: int) -> str | None:
    if k > 9:
        return "n".upper()
    return None
"""

# Each source: the parameter of `cell`, the setup lines, the expression that names the value,
# and the argument `main` passes. The binder source runs the cell inside a match arm.
SOURCES: dict[str, tuple[str, list[str], str, str]] = {
    "owned": ("", ['v = "x".upper()'], "v", ""),
    "borrowed": ("p: str, ", [], "p", '"x".upper(), '),
    "sink": ("take p: str, ", [], "p", '"x".upper(), '),
    "field": ("", ['h0 = H(s="x".upper())'], "h0.s", ""),
    "element": ("", ['v0 = ["x".upper()]'], "v0[0]", ""),
    "binder": ("", ['t0 = A(s="x".upper())'], "b", ""),
    "temp": ("", [], '"x".upper()', ""),
}

LATER = ("none", "same", "outer", "loop")


def position(pos: str, e: str) -> tuple[list[str], str]:
    """Lines that move `e` into position `pos`, and an int expression observing the result."""
    match pos:
        case "bind":
            return [f"y = {e}"], 'f"{y}".char_count()'
        case "assign":
            return ['y = "o".upper()', f"y = {e}"], 'f"{y}".char_count()'
        case "field_store":
            return ['h = H(s="o".upper())', f"h.s = {e}"], 'f"{h.s}".char_count()'
        case "element_store":
            return ['ys = ["o".upper()]', f"ys[0] = {e}"], 'f"{ys}".char_count()'
        case "dict_store":
            return ["d: dict[str, str] = {}", f'd["k"] = {e}'], 'f"{d}".char_count()'
        case "ctor_field":
            return [f"h = H(s={e})"], 'f"{h.s}".char_count()'
        case "tuple":
            return [f"t = ({e}, 1)"], 'f"{t}".char_count()'
        case "ok":
            return [f"r: Result[str, str] = Ok({e})"], 'f"{r}".char_count()'
        case "some":
            return [f"o: str | None = {e}"], 'f"{o}".char_count()'
        case "list":
            return [f"ys = [{e}]"], 'f"{ys}".char_count()'
        case "sink_arg":
            return [f"m = sink({e})"], "m"
        case "return":
            return ["if k > 0:", f"    return {e}"], "0"
        case "cond_arm":
            return [f'y = {e} if k > 0 else "o".upper()'], 'f"{y}".char_count()'
        case "else_value":
            return [f"y = nothing(k) else {e}"], 'f"{y}".char_count()'
        case "capture":
            return [f"g = lambda: {e}"], "g().char_count()"
    raise ValueError(pos)


POSITIONS = (
    "bind",
    "assign",
    "field_store",
    "element_store",
    "dict_store",
    "ctor_field",
    "tuple",
    "ok",
    "some",
    "list",
    "sink_arg",
    "return",
    "cond_arm",
    "else_value",
    "capture",
)


@dataclass(frozen=True)
class Cell:
    pos: str
    src: str
    later: str

    @property
    def name(self) -> str:
        return f"{self.pos}__{self.src}__{self.later}"


def cells() -> list[Cell]:
    """Every cell; a temporary has no later use, and a binder lives only in its arm."""
    return [
        Cell(p, s, u)
        for p in POSITIONS
        for s in SOURCES
        for u in LATER
        if not (s == "temp" and u != "none") and not (s == "binder" and u == "outer")
    ]


def program(c: Cell) -> str:
    param, setup, e, arg = SOURCES[c.src]
    moves, observe = position(c.pos, e)
    use = [f'n += f"{{{e}}}".char_count()']
    match c.later:
        case "none":
            body = [*moves, f"n += {observe}"]
        case "same":
            body = [*moves, f"n += {observe}", *use]
        case "outer":
            body = ["if k > 0:", *(f"    {x}" for x in [*moves, f"n += {observe}"]), *use]
        case "loop":
            body = ["for i in range(2):", *(f"    {x}" for x in [*moves, f"n += {observe}"])]
    if c.src == "binder":
        body = [
            "match t0:",
            "    case A(s=b):",
            *(f"        {x}" for x in body),
            "    case B():",
            "        pass",
        ]
    lines = [f"def cell({param}k: int) -> str:", *setup, "n = 0", *body, 'return f"{n}"']
    fn = "\n".join([lines[0], *(f"    {x}" for x in lines[1:])])
    main = f"def main() uses io:\n    io.print(cell({arg}1))\n"
    return f"{PRELUDE}\n{fn}\n\n{main}"


@dataclass(frozen=True)
class Result:
    cell: Cell
    verdict: str  # "rejected", "ran" or a finding
    detail: str
    diags: tuple[tuple[str, str, str], ...] = ()


def run(yan: Path, args: list[str], file: Path) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(yan), *args, str(file)],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        timeout=difftest.TIMEOUT,
        cwd=ROOT,
    )


def judge(yan: Path, dir: Path, c: Cell) -> Result:
    file = dir / f"{c.name}.yag"
    file.write_text(program(c), encoding="utf-8")
    try:
        check = run(yan, ["check"], file)
        diags = DIAG.findall(check.stdout + check.stderr)
        codes = [d for d in diags if d[0].startswith("E")]
        if codes:
            code, line, col = codes[0]
            if c.later == "none" and not (c.src == "element" and code == "E413"):
                return Result(c, "finding", f"single use rejected: {code} at {line}:{col}")
            if {k for k, _, _ in codes} - MOVE_CODES:
                return Result(c, "finding", f"rejected with {code} at {line}:{col}")
            return Result(c, "rejected", f"{code} at {line}:{col}", tuple(diags))
        interp = run(yan, ["run"], file)
        native = run(yan, ["run", "--backend", "cranelift", "--report-live"], file)
        ub = run(yan, ["run", "--ub=deny-leaks"], file)
    except subprocess.TimeoutExpired:
        return Result(c, "finding", "timeout")
    if interp.returncode != 0:
        return Result(c, "finding", f"interpreter exit {interp.returncode}: {interp.stderr[-120:]}")
    live = LIVE.search(native.stderr)
    for what, out in (("native", native), ("--ub", ub)):
        if (out.stdout, out.returncode) != (interp.stdout, interp.returncode):
            return Result(
                c, "finding", f"{what} differs: exit {out.returncode}: {out.stderr[-120:]}"
            )
    if not live or live.group(1) != "0":
        return Result(c, "finding", f"native {live.group(0) if live else 'no live line'}")
    if ub.stderr.strip():
        return Result(c, "finding", f"--ub: {ub.stderr.strip()[:120]}")
    return Result(c, "ran", interp.stdout)


def case(r: Result) -> str:
    """The cell as a case. Expected positions move down by the header and its blank line."""
    c = r.cell
    note = f"# note: ownership grid (#2161): {c.pos} of a {c.src} source, later use {c.later}\n"
    if r.verdict == "rejected":
        shift = 4 + len(r.diags)
        expect = "".join(f"# expect: {k} at {int(ln) + shift}:{col}\n" for k, ln, col in r.diags)
        head = f"# spec: 4.2\n# rows: R1\n{expect}{note}"
    else:
        out = "".join(f"# {x}\n" for x in r.detail.splitlines())
        head = f"# spec: 4.1, 4.2\n# rows: R1\n{note}# stdout:\n{out}"
    return f"{head}\n{program(c)}"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--yan", type=Path, default=ROOT / "target" / "release" / "yan")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--allowlist", type=Path, default=ALLOWLIST)
    ap.add_argument("--only", help="substring filter on cell names")
    ap.add_argument("--emit", type=Path, help="write passing cells as conformance cases here")
    ap.add_argument("--report-only", action="store_true", help="always exit 0")
    args = ap.parse_args(argv)

    todo = [c for c in cells() if args.only is None or args.only in c.name]
    allow = nativelive.load_allowlist(args.allowlist) if args.allowlist.exists() else {}
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        results = list(pool.map(lambda c: judge(args.yan, Path(tmp), c), todo))

    found = {r.cell.name: r for r in results if r.verdict == "finding"}
    unexplained = {n: r for n, r in found.items() if n not in allow}
    names = {c.name for c in todo}
    stale = sorted(n for n in allow if n in names and n not in found)
    for n, r in sorted(unexplained.items()):
        print(f"FINDING {n}: {r.detail}")
    for n in stale:
        print(f"STALE allowlist entry {n} ({allow[n]})")
    if args.emit:
        for r in results:
            if r.verdict in ("rejected", "ran"):
                kind = "fail" if r.verdict == "rejected" else "run"
                out = args.emit / kind / f"{r.cell.name}.yag"
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_text(case(r), encoding="utf-8")
    counts = {v: sum(r.verdict == v for r in results) for v in ("ran", "rejected", "finding")}
    print(
        f"ownergrid: {len(results)} cells: {counts['ran']} ran, {counts['rejected']} rejected, "
        f"{len(unexplained)} findings, {len(found) - len(unexplained)} allowlisted, "
        f"{len(stale)} stale"
    )
    return 0 if args.report_only or not (unexplained or stale) else 1


if __name__ == "__main__":
    sys.exit(main())
