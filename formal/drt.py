"""Differential testing of the Lean model of Yan-K against a Yan executor (formal core, phase 0).

    uv run python formal/drt.py cases [--yan CMD] [--yancore CMD]
    uv run python formal/drt.py gen --count N [--seed S] [--keep DIR] [--yan CMD] [--yancore CMD]
    uv run python formal/drt.py {cases,gen} --typecheck [--count N] [--seed S]

`cases` runs every conformance/yir/run case on both, then the borrow probes: small programs that
write a view's source before or after the view's last use, each run on both and checked with
`yancore check` and `yan check`, which must each report E402 exactly for those that write it while
the view is in use (4.5 with 4.3); `run` checks first on both sides. The probes that write a
source only after its view's last use, outside a loop, must also meet T2's premise
(`yancore clean`), and those that read a copy of a view after its source is written must not.
The scope probes read a name a `par` whose branches jump out bound, which both checkers reject
(`yan check` by E200), and both reject the outlive probes, whose view outlives its source.
The mutable probes write a binding that is or is not mutable; each checker reports E403 exactly on
those that write one that is not (4.1).
The list probes hold a view in a `List[StrView]` (or a list of records holding views): both
checkers report E402 where its source is written while the list or an item read from it is in use,
and E414 (outlive probes) where a list holding a view of a local is returned or stored through an
`inout` parameter, or a view another parameter lends is stored in an `inout` list or record
(#3162, #3833). The model-strict probes are the stores `yan check` accepts and the model does not:
a `sink` view or a closure's `let` view stored in an `inout` list (#3833).
A case listed in `formal/drt_allow.toml` with its issue may differ; one that no longer differs
fails the run as stale.
`cases` then sorts every conformance `pass` and `run` program `yan check` accepts by T2's
premise (#4336): `yancore clean` on its Yan Core form (the file itself, or `yan view --as yir` of a
surface program) exits 0 (it meets the premise), 2 (outside the model) or 1 (it breaks it). It
prints the counts and the programs that break it; each must be listed in
`formal/premise_allow.toml` with its issue, and a new one or a stale entry fails the run, as does
any other exit status of `yan` or `yancore`.
`gen` writes N random Yan-K programs and runs each on both. A run is compared on stdout, exit
status and panic kind. Exit status 2 from either side means "not supported yet" and skips the
program. Any other difference is a bug in one implementation or a gap in the spec; the program is
kept for a report.
`gen` also reports how many of its programs meet T2's premise (`yancore clean`).
`--typecheck` runs only the model's checker (`yancore check`: T1's checker, the view rules and the
caller's borrow) and counts the programs it accepts.
"""

import argparse
import os
import random
import re
import shlex
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))  # run as a script, where `tools` is not importable
from tools import conform, expiry  # noqa: E402

YAN = str(ROOT / "target/release/yan")
YANCORE = str(ROOT / "formal/.lake/build/bin/yancore")
ALLOW = ROOT / "formal/drt_allow.toml"
PREMISE_ALLOW = ROOT / "formal/premise_allow.toml"


@dataclass(frozen=True)
class Run:
    exit: int
    stdout: str
    panic: str

    def key(self) -> tuple[int, str, str]:
        return (self.exit, self.stdout, self.panic)

    def outcome(self) -> str:
        return f"panic {self.panic}" if self.panic else f"exit {self.exit}"


@dataclass(frozen=True)
class Allow:
    """A known difference: its issue and the whole result each side must still give."""

    issue: str
    yan: Run
    yancore: Run


def run(cmd: str, file: Path) -> Run:
    try:
        p = subprocess.run(
            [*shlex.split(cmd), "run", str(file)], capture_output=True, text=True, timeout=120
        )
    except subprocess.TimeoutExpired:
        return Run(2, "", "timeout")
    panic = ""
    for ln in p.stderr.splitlines():
        # `panic(kind): message` since 8.3; the interpreter used to print `panic: kind`
        if m := re.match(r"panic(?:\((\w+)\))?: ?(\w*)", ln):
            panic = m.group(1) or m.group(2)
            break
    return Run(p.returncode, p.stdout, panic)


def pinned(e: dict) -> Run:
    return Run(e["exit"], e["stdout"], e["panic"])


def allowed() -> dict[Path, Allow]:
    """Known differences, each with its issue and both pinned results."""
    with ALLOW.open("rb") as fh:
        entries = tomllib.load(fh).get("allow", [])
    bad = expiry.errors(entries, ALLOW.name, "case")
    if bad:
        sys.exit("\n".join(bad))
    return {
        ROOT / e["case"]: Allow(e["issue"], pinned(e["yan"]), pinned(e["yancore"])) for e in entries
    }


def compare(
    files: list[Path],
    yan: str,
    yancore: str,
    keep: Path | None,
    allow: dict[Path, Allow] | None = None,
) -> int:
    allow = allow or {}
    agree = skipped = 0
    outcomes: dict[str, int] = {}
    differ: list[tuple[Path, Run, Run]] = []
    stale: list[Path] = [f for f in allow if f not in files]
    for f in files:
        a, b = run(yan, f), run(yancore, f)
        known = f in allow and (allow[f].yan.key(), allow[f].yancore.key()) == (a.key(), b.key())
        if f in allow and (a.exit == 2 or b.exit == 2 or a.key() == b.key()):
            stale.append(f)
        elif a.exit == 2 or b.exit == 2:
            skipped += 1
        elif a.key() == b.key():
            agree += 1
            o = a.outcome()
            outcomes[o] = outcomes.get(o, 0) + 1
        elif known:
            print(f"KNOWN {f.name} ({allow[f].issue})")
        else:
            differ.append((f, a, b))
            if keep:
                keep.mkdir(parents=True, exist_ok=True)
                (keep / f.name).write_text(f.read_text())
    for f, a, b in differ:
        print(
            f"DIFFER {f.name}: yan exit={a.exit} panic={a.panic or '-'}"
            f" | yancore exit={b.exit} panic={b.panic or '-'}"
        )
        if a.stdout != b.stdout:
            print(f"  yan stdout:  {a.stdout[:200]!r}")
            print(f"  yancore stdout: {b.stdout[:200]!r}")
    for f in stale:
        print(
            f"STALE {f.name}: listed in {ALLOW.name} ({allow[f].issue}) but no longer differs"
            " or is no longer a case"
        )
    print(f"{agree} agree, {len(differ)} differ, {skipped} skipped (unsupported on one side)")
    print("agreed outcomes: " + ", ".join(f"{k} {v}" for k, v in sorted(outcomes.items())))
    return 1 if differ or stale else 0


BORROW_FNS = """\
fn whole(let t: Str) -> StrView from t {
    let v: StrView = std.text.view(let t)
    ret v
}

fn pick(let s: StrView, let u: StrView, let b: bool) -> StrView from s, u {
    if b { ret s }
    ret u
}

fn show(cap io: Io, let v: StrView) -> Unit {
    let o: Str = std.text.of_view(let v)
    std.io.print(cap io, let o)
    ret ()
}

fn put(let v: StrView, inout t: Str) -> Unit {
    t = std.text.of_view(let v)
    ret ()
}

fn hold(let v: StrView, inout t: StrView) -> Unit {
    t = v
    ret ()
}

fn eat(sink t: Str) -> Unit {
    ret ()
}

fn grab(inout t: Str) -> StrView from t {
    let v: StrView = std.text.view(let t)
    ret v
}

fn grabv(inout t: StrView) -> StrView from t {
    ret t
}

fn pass(inout a: StrView, inout b: StrView) -> Unit {
    a = b
    ret ()
}

fn pair(let t: Str) -> Tuple(StrView, i64) from t {
    let v: StrView = std.text.view(let t)
    let p: Tuple(StrView, i64) = (v, 1)
    ret p
}

record Held { value: StrView }

fn held(let t: Str) -> Held from t {
    let v: StrView = std.text.view(let t)
    let h: Held = Held { value: v }
    ret h
}

record Counter { count: i64 }

record Tally { count: i64, name: StrView }

record Nest { inner: Held, n: i64 }

record Twin { a: StrView, b: StrView }

fn tally(let counter: Counter, let v: StrView) -> Tally from v {
    var h: Tally = Tally { count: 0, name: v }
    h.count = counter.count
    ret h
}

fn tally_named(let other: StrView, let v: StrView) -> Tally from v {
    let counter: Tally = Tally { count: 3, name: other }
    var h: Tally = Tally { count: 0, name: v }
    h.count = counter.count
    ret h
}

fn adder(let s: StrView) -> Fn(let i64) -> i64 from s {
    let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {
        let n: i64 = std.str_slices.char_count(let s)
        let a: i64 = add_checked_i64(let n, let i)
        ret a
    }
    ret f
}

fn keep(let g: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {
    ret g
}

record Slot { value: Fn(let i64) -> i64 }

fn stow(let g: Fn(let i64) -> i64, inout b: Slot) -> Unit {
    b.value = g
    ret ()
}

fn apply(let g: Fn(let i64) -> i64, let i: i64) -> i64 {
    let r: i64 = g(let i)
    ret r
}

fn say(cap io: Io, let n: i64) -> Unit {
    let c: bool = ge_i64(let n, let 4)
    if c {
        std.io.print(cap io, let "long")
    } else {
        std.io.print(cap io, let "short")
    }
    ret ()
}

fn listof(let t: Str) -> List[StrView] from t {
    let v: StrView = std.text.view(let t)
    var xs: List[StrView] = std.list.new[StrView]()
    std.list.append[StrView](inout xs, sink v)
    ret xs
}

fn head(let xs: List[StrView]) -> StrView from xs {
    let u: StrView = xs[0]
    ret u
}

fn dup(inout ys: List[StrView]) -> Unit {
    let w: StrView = ys[0]
    std.list.append[StrView](inout ys, sink w)
    ret ()
}

fn keepnone(inout ys: List[StrView], let v: StrView) -> Unit {
    ret ()
}

fn heldlist(let t: Str) -> List[Held] from t {
    let v: StrView = std.text.view(let t)
    let h: Held = Held { value: v }
    var hs: List[Held] = std.list.new[Held]()
    std.list.append[Held](inout hs, sink h)
    ret hs
}
"""

# (name, E402 expected, body of `main`): writes of a view's source before or after the view's
# last use (4.5 with 4.3)
BORROW = [
    (
        "closure_view_capture_written",
        True,
        """var t: Str = "ab"
let c: StrView = std.text.view(let t)
let f: Fn(let i64) -> StrView = fn [let c](let i: i64) -> StrView {
    ret c
}
let w: StrView = f(let 1)
t = "cd"
show(cap io, let w)""",
    ),
    (
        "closure_view_arg_written",
        True,
        """var t: Str = "ab"
let v: StrView = std.text.view(let t)
let f: Fn(let StrView) -> StrView = fn [](let s: StrView) -> StrView {
    ret s
}
let w: StrView = f(let v)
t = "cd"
show(cap io, let w)""",
    ),
    (
        "closure_view_written_after_last_use",
        False,
        """var t: Str = "ab"
let c: StrView = std.text.view(let t)
let f: Fn(let StrView) -> StrView = fn [let c](let s: StrView) -> StrView {
    ret c
}
let w: StrView = f(let c)
show(cap io, let w)
t = "cd"
std.io.print(cap io, let t)""",
    ),
    (
        "from_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = whole(let t)
show(cap io, let v)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "from_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
t = "bye"
show(cap io, let v)""",
    ),
    (
        "view_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
t = "bye"
show(cap io, let v)""",
    ),
    (
        "copy_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let w: StrView = v
t = "bye"
show(cap io, let w)""",
    ),
    # A `let` copy of a view shares its entry (#3134), so its source may be written once the copy
    # and the view are read for the last time.
    (
        "copy_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let w: StrView = v
show(cap io, let w)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "pick_in_use",
        True,
        """var t: Str = "hello"
let s: Str = "x"
let v: StrView = whole(let t)
let k: StrView = whole(let s)
let u: StrView = pick(let v, let k, let true)
t = "bye"
show(cap io, let u)""",
    ),
    (
        "pick_after_last_use",
        False,
        """var t: Str = "hello"
var s: Str = "x"
let v: StrView = whole(let t)
let k: StrView = whole(let s)
let u: StrView = pick(let v, let k, let false)
show(cap io, let u)
t = "bye"
s = "y"
std.io.print(cap io, let t)""",
    ),
    (
        "assign_from_last_read",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
t = std.text.of_view(let v)
std.io.print(cap io, let t)""",
    ),
    (
        "inout_with_view",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
put(let v, inout t)
std.io.print(cap io, let t)""",
    ),
    (
        "sink_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
eat(sink t)
show(cap io, let v)""",
    ),
    (
        "branch_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let c: bool = true
if c {
    show(cap io, let v)
    t = "x"
} else {
    t = "y"
}
std.io.print(cap io, let t)""",
    ),
    (
        "of_view_in_branch",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
var o: Str = ""
let c: bool = true
if c {
    o = std.text.of_view(let v)
}
t = "bye"
std.io.print(cap io, let o)""",
    ),
    (
        "branch_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let c: bool = true
if c {
    t = "x"
} else {
    t = "y"
}
show(cap io, let v)""",
    ),
    (
        "loop_view_per_iteration",
        False,
        """var t: Str = "a"
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    let v: StrView = std.text.view(let t)
    show(cap io, let v)
    t = "b"
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "loop_branch_per_iteration",
        False,
        """var t: Str = "a"
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    let d: bool = true
    if d {
        let v: StrView = std.text.view(let t)
        show(cap io, let v)
        t = "b"
    }
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "loop_repoint_kept_source",
        False,
        """var t: Str = "a"
let u: Str = "b"
var d: StrView = std.text.view(let t)
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    d = std.text.view(let u)
    show(cap io, let d)
    i = add_checked_i64(let i, let 1)
}
show(cap io, let d)
t = "c"
std.io.print(cap io, let t)""",
    ),
    # A body that leaves on every path runs once: nothing it binds reaches its top again (#3448).
    (
        "loop_body_never_ends",
        False,
        """let xs: Str = "a"
var ys: Str = "b"
var v: StrView = std.text.view(let xs)
var w: StrView = std.text.view(let xs)
loop 'l {
    w = v
    v = std.text.view(let ys)
    break 'l
}
ys = "c"
show(cap io, let w)""",
    ),
    # A view copied and then re-pointed inside an `if` only carries the entry it copies (#3134).
    (
        "if_copy_then_repoint",
        False,
        """let xs: Str = "a"
var ys: Str = "b"
var v: StrView = std.text.view(let xs)
var w: StrView = std.text.view(let xs)
let c: bool = true
if c {
    w = v
    v = std.text.view(let ys)
}
ys = "c"
show(cap io, let w)""",
    ),
    # The copy still borrows the old source: writing it and then reading the copy is caught (#3134).
    (
        "if_copy_then_repoint_old_source_written",
        True,
        """var xs: Str = "a"
var ys: Str = "b"
var v: StrView = std.text.view(let xs)
var w: StrView = std.text.view(let xs)
let c: bool = true
if c {
    w = v
    v = std.text.view(let ys)
}
xs = "c"
show(cap io, let w)""",
    ),
    # So does a later `par` branch's re-point past a branch that cannot `jump` (#3928).
    (
        "par_copy_then_later_branch_repoint_old_source_written",
        True,
        """var xs: Str = "a"
var ys: Str = "b"
var v: StrView = std.text.view(let xs)
var w: StrView = std.text.view(let xs)
let c: bool = true
if c {
    w = v
    par {
        { }
        { v = std.text.view(let ys) }
    }
}
xs = "c"
show(cap io, let w)""",
    ),
    # A `continue` is a back edge: the next run copies the view of `ys` into `w` (#3448).
    (
        "loop_continue_carries",
        True,
        """let xs: Str = "a"
var ys: Str = "b"
var v: StrView = std.text.view(let xs)
var w: StrView = std.text.view(let xs)
var i: i64 = 0
loop 'l {
    w = v
    v = std.text.view(let ys)
    let c: bool = ge_i64(let i, let 1)
    if c { break 'l }
    i = add_checked_i64(let i, let 1)
    continue 'l
}
ys = "c"
show(cap io, let w)""",
    ),
    # The branches of a `par` run in source order (R1072): a view a branch leaves in a variable
    # read after the `par` keeps its source through the later branches (#3761).
    (
        "par_view_source_written_in_later_branch",
        True,
        """var s: Str = "a"
let z: Str = "z"
var t: StrView = std.text.view(let z)
par {
    { let v: StrView = std.text.view(let s)
      t = v }
    { s = "new" }
}
show(cap io, let t)""",
    ),
    (
        "par_option_source_written_in_later_branch",
        True,
        """var s: Str = "a"
let z: Str = "z"
let w: StrView = std.text.view(let z)
var t: Option[StrView] = Some { value: w }
par {
    { let v: StrView = std.text.view(let s)
      t = Some { value: v } }
    { s = "new" }
}
match t {
    Some { value: q } => { show(cap io, let q) }
    None => { }
}""",
    ),
    (
        "par_view_source_written_after_last_use",
        False,
        """var s: Str = "a"
let z: Str = "z"
var t: StrView = std.text.view(let z)
par {
    { let v: StrView = std.text.view(let s)
      t = v }
    { std.io.print(cap io, let z) }
}
show(cap io, let t)
s = "new"
std.io.print(cap io, let s)""",
    ),
    (
        "par_repoint_kept_source",
        False,
        """var t: Str = "a"
let u: Str = "b"
let x: Str = "x"
var d: StrView = std.text.view(let t)
par {
    { d = std.text.view(let u)
      show(cap io, let d) }
    { std.io.print(cap io, let x) }
}
show(cap io, let d)
t = "c"
std.io.print(cap io, let t)""",
    ),
    (
        "loop_read_before_remade",
        False,
        """var t: Str = "a"
let s: Str = "z"
let v: StrView = std.text.view(let s)
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    show(cap io, let v)
    let v: StrView = std.text.view(let t)
    t = "b"
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "branch_let_ends_with_block",
        False,
        """let s: Str = "outer"
let c: bool = true
if c {
    let s: Str = "inner"
    std.io.print(cap io, let s)
}
std.io.print(cap io, let s)""",
    ),
    (
        "jp_in_use",
        True,
        """var t: Str = "a"
let v: StrView = std.text.view(let t)
jp k(let r: i64) {
    t = "b"
}
let c: bool = true
if c { jump k(1) } else { jump k(2) }
show(cap io, let v)""",
    ),
    (
        "jp_in_branch_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let c: bool = true
if c {
    jp k(let r: i64) {
        show(cap io, let v)
        ret ()
    }
    t = "bye"
    jump k(1)
}""",
    ),
    (
        "jp_in_else_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let c: bool = false
if c {
    show(cap io, let v)
} else {
    jp k(let r: i64) {
        show(cap io, let v)
        ret ()
    }
    t = "bye"
    jump k(1)
}""",
    ),
    (
        "jp_in_branch_write_after",
        False,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let c: bool = true
if c {
    jp k(let r: i64) {
        show(cap io, let v)
    }
    jump k(1)
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    # A join point body may make views of the variables it binds: it keeps their sources to its
    # end, and `YanCore.Ref` takes their entries off when the body ends or jumps (`Block.jpOk`,
    # #3806 item 6). A body that writes a source while a view it made is in use stays E402.
    (
        "jp_body_view_copy",
        False,
        """let s: Str = "hello"
let v: StrView = std.text.view(let s)
jp k(let r: i64) {
    let w: StrView = v
    show(cap io, let w)
}
let c: bool = true
if c { jump k(1) } else { jump k(2) }""",
    ),
    (
        "jp_body_view_tuple",
        False,
        """let s: Str = "hello"
let v: StrView = std.text.view(let s)
jp k(let r: i64) {
    let q: Tuple(StrView, i64) = (v, r)
    let (a, n): Tuple(StrView, i64) = q
    show(cap io, let a)
}
let c: bool = true
if c { jump k(1) } else { jump k(2) }""",
    ),
    (
        "jp_body_view_match",
        False,
        """let s: Str = "hello"
let v: StrView = std.text.view(let s)
jp k(let r: i64) {
    let q: Tuple(StrView, i64) = (v, r)
    match q {
        (a, _) => { show(cap io, let a) }
    }
}
let c: bool = true
if c { jump k(1) } else { jump k(2) }""",
    ),
    (
        "jp_body_view_source_written",
        True,
        """var s: Str = "hello"
jp k(let r: i64) {
    let w: StrView = std.text.view(let s)
    s = "bye"
    show(cap io, let w)
}
let c: bool = true
if c { jump k(1) } else { jump k(2) }""",
    ),
    (
        "loop_view_before",
        True,
        """var t: Str = "a"
let v: StrView = std.text.view(let t)
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    show(cap io, let v)
    t = "b"
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "copy_out_of_branch_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let c: bool = true
if c {
    let v: StrView = std.text.view(let y)
    d = v
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "copy_in_branch_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let v: StrView = std.text.view(let y)
let c: bool = true
if c {
    d = v
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "copy_out_of_loop_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 1)
    if c { break 'l }
    let v: StrView = std.text.view(let y)
    d = v
    i = add_checked_i64(let i, let 1)
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "copy_out_of_match_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let v: StrView = std.text.view(let y)
match v {
    c => {
        d = c
    }
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "assign_from_call_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
d = whole(let y)
y = "bye"
show(cap io, let d)""",
    ),
    (
        "assign_view_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
d = std.text.view(let y)
y = "bye"
show(cap io, let d)""",
    ),
    (
        "assign_from_call_after_last_use",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
d = whole(let y)
show(cap io, let d)
y = "bye"
std.io.print(cap io, let y)""",
    ),
    (
        "repoint_frees_old_source",
        False,
        """var a: Str = "aa"
var b: Str = "bb"
var d: StrView = std.text.view(let a)
d = std.text.view(let b)
a = "new"
show(cap io, let d)
std.io.print(cap io, let a)""",
    ),
    (
        # The old value of `d` is not read again once it is assigned anew, so writing its source
        # before then breaks no borrow (#3146).
        "write_old_source_before_repoint",
        False,
        """var a: Str = "aa"
var b: Str = "bb"
var d: StrView = std.text.view(let a)
a = "new"
d = std.text.view(let b)
show(cap io, let d)
std.io.print(cap io, let a)""",
    ),
    (
        "repoint_new_source_in_use",
        True,
        """var a: Str = "aa"
var b: Str = "bb"
var d: StrView = std.text.view(let a)
d = std.text.view(let b)
b = "new"
show(cap io, let d)""",
    ),
    (
        "self_slice_literal",
        False,
        """var d: StrView = std.text.view(let "ab")
let b: Option[i64] = Some { value: 1 }
d = std.str_slices.slice_clamped(let d, let b, let None)
show(cap io, let d)""",
    ),
    (
        "self_slice_local",
        False,
        """let s: Str = "abc"
var d: StrView = std.text.view(let s)
let b: Option[i64] = Some { value: 1 }
d = std.str_slices.slice_clamped(let d, let b, let None)
show(cap io, let d)""",
    ),
    (
        "self_slice_twice",
        False,
        """let s: Str = "abc"
var d: StrView = std.text.view(let s)
let b: Option[i64] = Some { value: 1 }
d = std.str_slices.slice_clamped(let d, let b, let None)
d = std.str_slices.slice_clamped(let d, let b, let None)
show(cap io, let d)""",
    ),
    # 25 re-points of one view at a slice of itself in an `if` arm: the arm's summary
    # (`Block.vsum`) keeps each pair once, where it once doubled per statement (#3804).
    (
        "self_slice_many_in_branch",
        False,
        """let s: Str = "abcdef"
var d: StrView = std.text.view(let s)
let b: Option[i64] = Some { value: 1 }
let c: bool = true
if c {
"""
        + "    d = std.str_slices.slice_clamped(let d, let b, let None)\n" * 25
        + """}
show(cap io, let d)""",
    ),
    (
        "self_slice_source_written_after",
        False,
        """var t: Str = "hello"
var d: StrView = std.text.view(let t)
let b: Option[i64] = Some { value: 1 }
d = std.str_slices.slice_clamped(let d, let b, let None)
show(cap io, let d)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "self_slice_source_written",
        True,
        """var t: Str = "hello"
var d: StrView = std.text.view(let t)
let b: Option[i64] = Some { value: 1 }
d = std.str_slices.slice_clamped(let d, let b, let None)
t = "bye"
show(cap io, let d)""",
    ),
    (
        "copy_out_of_branch_after_last_use",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let c: bool = true
if c {
    let v: StrView = std.text.view(let y)
    d = v
}
show(cap io, let d)
y = "bye"
std.io.print(cap io, let y)""",
    ),
    (
        "loop_copy_of_copy_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var a: StrView = w
var b: StrView = w
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    b = a
    let v: StrView = std.text.view(let y)
    a = v
    i = add_checked_i64(let i, let 1)
}
y = "bye"
show(cap io, let b)""",
    ),
    (
        "copy_out_past_arm_binder",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let c: bool = true
if c {
    let v: StrView = std.text.view(let y)
    d = v
    match w {
        d => {
            show(cap io, let d)
        }
    }
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "copy_out_past_inner_let",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let v: StrView = std.text.view(let y)
let c: bool = true
if c {
    d = v
    let f: bool = false
    if f {
        let d: StrView = w
    }
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "par_exports_view",
        True,
        """var y: Str = "hello"
par {
    { let v: StrView = std.text.view(let y) }
}
y = "bye"
show(cap io, let v)""",
    ),
    (
        "par_jump_exports_nothing",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k() {
    ret ()
}
par {
    { let v: StrView = std.text.view(let y)
      jump k() }
}
y = "bye"
let v: StrView = w
show(cap io, let v)""",
    ),
    (
        "if_let_name_bound_again",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 1, let 0)
if c {
    let v: StrView = std.text.view(let y)
}
y = "bye"
let v: StrView = w
show(cap io, let v)""",
    ),
    (
        "par_export_bound_in_branch",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let d: StrView = w
let c: bool = ge_i64(let 0, let 1)
if c {
    par {
        { let d: StrView = std.text.view(let y) }
    }
}
y = "bye"
show(cap io, let d)""",
    ),
    # `par` runs its branches in order: a later branch reads what an earlier one carried (#3849).
    (
        "par_later_branch_reads_carry",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
var b: StrView = std.text.view(let z)
par { { a = v } { b = a } }
y = "bye"
show(cap io, let b)""",
    ),
    (
        "par_later_branch_jumps_with_carry",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
par { { a = v } { jump k(a) } }""",
    ),
    # A whole reassignment ends what the block carried to the name (#3853); one of a name the
    # block rebound first does not.
    (
        "if_branch_overwrites_shadowed_carry",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       var a: StrView = std.text.view(let z)
       a = std.text.view(let z) } else { }
y = "bye"
show(cap io, let a)""",
    ),
    (
        "if_branch_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       a = std.text.view(let z) } else { }
y = "bye"
show(cap io, let a)""",
    ),
    # The block's own later read of the name it overwrote reads the new value, not the carried
    # one (#3856).
    (
        "if_branch_overwrites_carry_then_reads_it",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       a = std.text.view(let z)
       a = a } else { }
y = "bye"
show(cap io, let a)""",
    ),
    # An `if` re-points what both blocks do, and a `match` what every arm does, so the copy before
    # it is gone after it.
    (
        "if_every_branch_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       if c { a = std.text.view(let z) } else { a = std.text.view(let z) } } else { }
y = "bye"
show(cap io, let a)""",
    ),
    (
        "match_every_arm_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let o: Option[i64] = None
let c: bool = true
if c { a = v
       match o {
           Some { value: n } => { a = std.text.view(let z) }
           None => { a = std.text.view(let z) }
       } } else { }
y = "bye"
show(cap io, let a)""",
    ),
    # A `par` re-points what any branch does: a run that goes on past it ran every branch.
    (
        "par_first_branch_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       par {
           { a = std.text.view(let z) }
           { }
       } } else { }
y = "bye"
show(cap io, let a)""",
    ),
    (
        "par_later_branch_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
let c: bool = true
if c { a = v
       par {
           { }
           { a = std.text.view(let z) }
       } } else { }
y = "bye"
show(cap io, let a)""",
    ),
    # A reassignment after a `jump` out of a branch does not count: the jump resumes after the
    # `if` with the copy still in `a` (#3929 review).
    (
        "jump_skips_branch_overwrite",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
let w: StrView = std.text.view(let z)
var a: StrView = w
var b: StrView = w
let c: bool = true
if c {
    jp k() {}
    a = v
    if c {
        jump k()
        a = w
    } else {
        jump k()
        a = w
    }
    b = a
} else { }
y = "bye"
show(cap io, let b)""",
    ),
    # A name a `par` exports is the block's own after it: reassigning it leaves the outer one.
    (
        "par_export_shadows_overwrite",
        True,
        """var s: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let s)
var x: StrView = w
let c: bool = true
if c { x = v
       if c {
           par {
               { var x: StrView = w }
               { }
           }
           x = w
       } else { x = w } } else { }
s = "bye"
show(cap io, let x)""",
    ),
    (
        "loop_body_overwrites_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 1)
    if c { break 'l }
    a = v
    a = std.text.view(let z)
    i = add_checked_i64(let i, let 1)
}
y = "bye"
show(cap io, let a)""",
    ),
    # A branch that overwrites a carried view hands on its last value, not the one it replaced.
    (
        "par_later_branch_reads_overwritten_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
var b: StrView = std.text.view(let z)
par { { a = v
        a = std.text.view(let z) } { b = a } }
y = "bye"
show(cap io, let b)""",
    ),
    (
        "par_later_branch_jumps_with_overwritten_carry",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var a: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
par { { a = v
        a = std.text.view(let z) } { jump k(a) } }""",
    ),
    (
        "arm_binder_shadows_carried_view",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let y)
var d: StrView = w
match w {
    v => { d = v }
}
y = "bye"
show(cap io, let d)""",
    ),
    # A `let` that rebinds a name a block carried a loan to starts a new binding: a read of it does
    # not read the old loan (#3154).
    (
        "outer_let_shadows_carried_view",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 0, let 1)
var d: StrView = w
if c {
    let v: StrView = std.text.view(let y)
    d = v
}
let d: StrView = w
y = "bye"
show(cap io, let d)""",
    ),
    (
        "inner_let_shadows_carried_view",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let d: StrView = std.text.view(let y)
var e: StrView = w
let t: bool = ge_i64(let 1, let 0)
if t {
    let d: StrView = w
    e = d
}
y = "bye"
show(cap io, let e)""",
    ),
    (
        "arm_binder_copies_view",
        False,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
match v {
    u => { show(cap io, let u) }
}
y = "bye"
""",
    ),
    (
        "arm_binder_read_after_write",
        True,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
match v {
    u => {
        y = "bye"
        show(cap io, let u)
    }
}""",
    ),
    # The binder keeps the entry it copied when the matched view is re-pointed inside the arm.
    (
        "arm_binder_kept_past_matched_repoint",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
var v: StrView = std.text.view(let y)
match v {
    u => {
        v = std.text.view(let z)
        show(cap io, let u)
    }
}
show(cap io, let v)""",
    ),
    (
        "arm_binder_read_after_write_past_repoint",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
var v: StrView = std.text.view(let y)
match v {
    u => {
        v = std.text.view(let z)
        y = "bye"
        show(cap io, let u)
    }
}""",
    ),
    (
        "copy_in_one_branch_write_in_other",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let v: StrView = std.text.view(let y)
let c: bool = true
if c {
    d = v
} else {
    y = "bye"
}
show(cap io, let d)""",
    ),
    (
        "loop_top_copy_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var a: StrView = w
var d: StrView = w
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    d = a
    y = "bye"
    show(cap io, let d)
    a = whole(let y)
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "loop_copy_read_next_iteration",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    y = "bye"
    show(cap io, let d)
    let v: StrView = std.text.view(let y)
    d = v
    i = add_checked_i64(let i, let 1)
}""",
    ),
    (
        "loop_view_left_unread_after_write",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    show(cap io, let d)
    d = whole(let y)
    i = add_checked_i64(let i, let 1)
}
y = "bye"
std.io.print(cap io, let y)""",
    ),
    (
        "jump_arg_copied_out_in_use",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
jp k(let p: StrView) { d = p }
let c: bool = ge_i64(let 0, let 1)
if c { let v: StrView = std.text.view(let y)
       jump k(v) } else { jump k(w) }
y = "bye"
show(cap io, let d)""",
    ),
    (
        "jump_arg_read_in_body_only",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) { show(cap io, let p) }
let c: bool = ge_i64(let 0, let 1)
if c { let v: StrView = std.text.view(let y)
       jump k(v) } else { jump k(w) }
y = "bye"
show(cap io, let w)""",
    ),
    # The body writes the source only after its last read of the parameter (#3562 step 4c).
    (
        "jump_arg_source_written_after_read",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    show(cap io, let p)
    y = "bye"
}
let c: bool = ge_i64(let 1, let 0)
if c { let v: StrView = std.text.view(let y)
       jump k(v) } else { jump k(w) }
show(cap io, let w)""",
    ),
    # A view made before the join point's declaration reaches its body only through the `jump`: the
    # body may write the source after its last read of the parameter, but not where the view, or a
    # copy the body makes of it, is still read after the `jump`, nor where the body reads the view
    # itself (#3134).
    (
        "jump_arg_declared_before_jp_source_written_after_read",
        False,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
jp k(let p: StrView) {
    show(cap io, let p)
    y = "bye"
}
let c: bool = ge_i64(let 1, let 0)
if c { jump k(v) } else { jump k(v) }""",
    ),
    (
        "jump_arg_declared_before_jp_read_after_jump",
        True,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
jp k(let p: StrView) {
    show(cap io, let p)
    y = "bye"
}
let c: bool = ge_i64(let 1, let 0)
if c { jump k(v) } else { jump k(v) }
show(cap io, let v)""",
    ),
    (
        "jump_arg_declared_before_jp_copied_out",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let v: StrView = std.text.view(let y)
var d: StrView = std.text.view(let z)
jp k(let p: StrView) {
    d = p
    y = "bye"
}
let c: bool = ge_i64(let 1, let 0)
if c { jump k(v) } else { jump k(v) }
show(cap io, let d)""",
    ),
    (
        "jp_body_reads_earlier_view_after_write",
        True,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
jp k() {
    y = "bye"
    show(cap io, let v)
}
let c: bool = ge_i64(let 1, let 0)
if c { jump k() } else { jump k() }""",
    ),
    # A `jump` lends its arguments' borrows to the body, which writes the source while the parameter
    # is still to be read: directly, through a second join point, and not where only a view of
    # another variable reaches the parameter (#3562).
    (
        "jump_arg_source_written_in_body",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c: bool = ge_i64(let 1, let 0)
if c { let v: StrView = std.text.view(let y)
       jump k(v) } else { jump k(w) }""",
    ),
    (
        "jump_arg_passed_on_to_written_body",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c: bool = ge_i64(let 1, let 0)
if c { jp m(let u: StrView) { jump k(u) }
       let v: StrView = std.text.view(let y)
       jump m(v) } else { jump k(w) }""",
    ),
    (
        "jump_arg_other_source_written_in_body",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c: bool = ge_i64(let 1, let 0)
if c { let v: StrView = std.text.view(let y)
       show(cap io, let v)
       jump k(w) } else { jump k(w) }""",
    ),
    # A loop's back edge and a match arm's binders carry the borrow to the jump too.
    (
        "loop_jump_arg_carried_back",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c0: bool = ge_i64(let 1, let 0)
if c0 { let v: StrView = std.text.view(let y)
         var a: StrView = w
         var i: i64 = 0
         loop 'l {
             let c: bool = ge_i64(let i, let 1)
             if c { jump k(a) }
             a = v
             i = add_checked_i64(let i, let 1)
         }
         jump k(w) } else { jump k(w) }""",
    ),
    (
        "loop_jump_arg_unrelated",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c0: bool = ge_i64(let 1, let 0)
if c0 { let v: StrView = std.text.view(let y)
         var a: StrView = w
         var i: i64 = 0
         loop 'l {
             let c: bool = ge_i64(let i, let 1)
             if c { jump k(a) }
             show(cap io, let v)
             i = add_checked_i64(let i, let 1)
         }
         jump k(w) } else { jump k(w) }""",
    ),
    (
        "match_binder_jump_arg",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c0: bool = ge_i64(let 1, let 0)
if c0 { let v: StrView = std.text.view(let y)
         match v {
             u => { jump k(u) }
         } } else { jump k(w) }""",
    ),
    # A call carries its `let` arguments' borrows to its `inout` arguments, by the signature
    # (R1433, #3162).
    (
        "inout_store_then_source_written",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
var w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let y)
hold(let v, inout w)
y = "bye"
show(cap io, let w)""",
    ),
    (
        "inout_store_other_source_written",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
var w: StrView = std.text.view(let z)
let u: StrView = std.text.view(let z)
hold(let u, inout w)
y = "bye"
show(cap io, let w)""",
    ),
    # A result `from` an `inout` parameter borrows, after the call, the caller's variable, or what
    # its view borrows; one `inout` view stored in another carries what the caller lent (#3049).
    (
        "inout_from_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = grab(inout t)
show(cap io, let v)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "inout_from_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = grab(inout t)
t = "bye"
show(cap io, let v)""",
    ),
    (
        "inout_view_from_repointed",
        False,
        """let y: Str = "hello"
let z: Str = "zz"
var w: StrView = std.text.view(let z)
let v: StrView = grabv(inout w)
w = std.text.view(let y)
show(cap io, let v)""",
    ),
    (
        "inout_view_from_source_written",
        True,
        """var z: Str = "zz"
var w: StrView = std.text.view(let z)
let v: StrView = grabv(inout w)
z = "bye"
show(cap io, let v)""",
    ),
    (
        "inout_view_passed_then_source_written",
        True,
        """let y: Str = "hello"
var z: Str = "zz"
var a: StrView = std.text.view(let y)
var b: StrView = std.text.view(let z)
pass(inout a, inout b)
z = "bye"
show(cap io, let a)""",
    ),
    (
        "inout_view_passed_between",
        False,
        """let y: Str = "hello"
let z: Str = "zz"
var a: StrView = std.text.view(let y)
var b: StrView = std.text.view(let z)
pass(inout a, inout b)
show(cap io, let a)""",
    ),
    # A tuple carries the borrows of its items, and destructuring it gives each part that may hold
    # a view the whole's borrows (RFC 0191 D4, #3162, #3562).
    (
        "tuple_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let p: Tuple(StrView, i64) = (v, 1)
t = "bye"
let (a, n): Tuple(StrView, i64) = p
show(cap io, let a)""",
    ),
    (
        "tuple_from_call_in_use",
        True,
        """var t: Str = "hello"
let (a, n): Tuple(StrView, i64) = pair(let t)
t = "bye"
show(cap io, let a)""",
    ),
    (
        "tuple_after_last_use",
        False,
        """var t: Str = "hello"
let p: Tuple(StrView, i64) = pair(let t)
let (a, n): Tuple(StrView, i64) = p
show(cap io, let a)
t = "bye"
let k: i64 = n
std.io.print(cap io, let t)""",
    ),
    # A record with a view field holds its fields' borrows, one set for the record (RFC 0174 D6),
    # and a field read or a record pattern gives the whole's (#3049, #3562).
    (
        "record_in_use",
        True,
        """var t: Str = "hello"
let h: Held = held(let t)
t = "bye"
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "record_pattern_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let h: Held = Held { value: v }
t = "bye"
let Held { value: u }: Held = h
show(cap io, let u)""",
    ),
    (
        "record_after_last_use",
        False,
        """var t: Str = "hello"
let h: Held = held(let t)
let u: StrView = h.value
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    # An assignment to a part of a variable gives the whole the part's borrows beside its own
    # (RFC 0174 D6, #3562).
    (
        "part_assign_in_use",
        True,
        """var t: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let t)
var h: Held = Held { value: w }
h.value = v
t = "bye"
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "part_assign_pattern_in_use",
        True,
        """var t: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var h: Held = Held { value: w }
h.value = std.text.view(let t)
t = "bye"
let Held { value: u }: Held = h
show(cap io, let u)""",
    ),
    (
        "part_assign_after_last_use",
        False,
        """var t: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let t)
var h: Held = Held { value: w }
h.value = v
let u: StrView = h.value
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    # An assignment to the only field of a record that may carry a view replaces what the record
    # carried, as `yan check` reads it: the old loan ends there (`Stmt.strong`, #3806 item 1). One
    # in a branch, or to one of two view fields, keeps the old loan beside the new.
    (
        "part_assign_sole_view_field_replaced",
        False,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
var h: Held = Held { value: v0 }
let z: Str = "zz"
let w: StrView = std.text.view(let z)
h.value = w
t = "bye"
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "part_assign_view_field_beside_scalar_replaced",
        False,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
var h: Tally = Tally { count: 1, name: v0 }
let z: Str = "zz"
let w: StrView = std.text.view(let z)
h.name = w
t = "bye"
let u: StrView = h.name
show(cap io, let u)""",
    ),
    (
        "part_assign_nested_sole_view_field_replaced",
        False,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
let i0: Held = Held { value: v0 }
var h: Nest = Nest { inner: i0, n: 1 }
let z: Str = "zz"
let w: StrView = std.text.view(let z)
h.inner.value = w
t = "bye"
let i: Held = h.inner
let u: StrView = i.value
show(cap io, let u)""",
    ),
    (
        "part_assign_sole_record_field_replaced",
        False,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
let i0: Held = Held { value: v0 }
var h: Nest = Nest { inner: i0, n: 1 }
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let i1: Held = Held { value: w }
h.inner = i1
t = "bye"
let i: Held = h.inner
let u: StrView = i.value
show(cap io, let u)""",
    ),
    (
        "part_assign_sole_view_field_in_branch",
        True,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
var h: Held = Held { value: v0 }
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 1, let 0)
if c { h.value = w }
t = "bye"
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "part_assign_sole_view_field_from_itself",
        True,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
var h: Held = Held { value: v0 }
let u0: StrView = h.value
h.value = std.str_slices.slice_clamped(let u0, let None, let None)
t = "bye"
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "part_assign_one_of_two_view_fields",
        True,
        """var t: Str = "hello"
let v0: StrView = std.text.view(let t)
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var h: Twin = Twin { a: v0, b: v0 }
h.a = w
t = "bye"
let u: StrView = h.b
show(cap io, let u)""",
    ),
    # A field of a parameter whose type holds no view, assigned to a part, adds no source to the
    # whole (`Rhs.partCarries`, #3562).
    (
        "part_assign_scalar_field",
        False,
        """let t: Str = "hello"
let v: StrView = std.text.view(let t)
let c: Counter = Counter { count: 3 }
let h: Tally = tally(let c, let v)
let u: StrView = h.name
show(cap io, let u)
let n: i64 = h.count
say(cap io, let n)""",
    ),
    (
        "part_assign_scalar_of_view_record",
        False,
        """let t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Str = "other"
let w: StrView = std.text.view(let o)
let h: Tally = tally_named(let w, let v)
let n: i64 = h.count
say(cap io, let n)""",
    ),
    (
        "option_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let o: Option[StrView] = Some { value: v }
t = "bye"
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}""",
    ),
    (
        "option_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = whole(let t)
let o: Option[StrView] = Some { value: v }
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
let (a, n): Tuple(StrView, i64) = q
show(cap io, let a)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_item_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
t = "bye"
let (a, n): Tuple(StrView, i64) = q
show(cap io, let a)""",
    ),
    # A view copied into a one-view tuple and taken apart again by a `let` keeps the entry of the
    # view it copies, wherever the view item sits, and `YanCore.Ref` reads the copy through it
    # (`Pat.unpackPairs`, #3806 item 2); one read after its source is written stays E402.
    (
        "tuple_view_second_item_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(i64, StrView) = (1, v)
let (n, a): Tuple(i64, StrView) = q
show(cap io, let a)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_unpacked_view_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
let (a, n): Tuple(StrView, i64) = q
t = "bye"
show(cap io, let a)""",
    ),
    (
        "tuple_match_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (a, n) => { show(cap io, let a) }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    # A `match` arm whose tuple pattern binds one name, an item of a one-view tuple, takes the
    # tuple's entry at that name (`Prog.armLet`, `Pat.armTy`, #3806 item 2), wherever the view item
    # sits; one read after its source is written stays E402.
    (
        "tuple_match_view_binder_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (a, _) => { show(cap io, let a) }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_match_view_binder_second_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(i64, StrView) = (1, v)
match q {
    (0, _) => { std.io.print(cap io, let "zero") }
    (_, a) => { show(cap io, let a) }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_match_view_binder_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (a, _) => {
        t = "bye"
        show(cap io, let a)
    }
}""",
    ),
    # A `match` arm whose tuple pattern binds several names takes the tuple's entry at the name
    # whose item holds the view's string (`Prog.armPairs`, `Pat.unpackPairs`, #3806 item 2); one
    # read after its source is written stays E402.
    (
        "tuple_match_two_binders_view_second_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(i64, StrView) = (1, v)
match q {
    (n, a) => { show(cap io, let a) }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_match_two_binders_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(i64, StrView) = (1, v)
match q {
    (n, a) => {
        t = "bye"
        show(cap io, let a)
    }
}""",
    ),
    # An arm binder of a tuple item that holds no view takes none of the tuple's borrows, and a
    # match reads its scrutinee before the arm runs, so an arm may write the source while it reads
    # such a binder or none (#3814); a view binder read after the write stays E402.
    (
        "tuple_match_non_view_binder_read_after_write",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (_, n) => {
        t = "bye"
        std.io.print(cap io, let t)
        let m: i64 = n
    }
}""",
    ),
    (
        "tuple_match_no_binder_write",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (_, _) => {
        t = "bye"
        std.io.print(cap io, let t)
    }
}""",
    ),
    (
        "tuple_match_view_and_non_view_binder_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (a, n) => {
        t = "bye"
        let m: i64 = n
        show(cap io, let a)
    }
}""",
    ),
    (
        "tuple_match_nullary_variant_arm_falls_through",
        False,
        """let a: Option[i64] = Some { value: 1 }
let q: Tuple(Option[i64], i64) = (a, 2)
match q {
    (None, n) => { say(cap io, let 0) }
    (_, n) => { say(cap io, let n) }
}""",
    ),
    (
        "tuple_match_view_and_non_view_binder_write_after_view",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let q: Tuple(StrView, i64) = (v, 1)
match q {
    (a, n) => {
        show(cap io, let a)
        t = "bye"
        std.io.print(cap io, let t)
        let m: i64 = n
    }
}""",
    ),
    (
        "option_of_view_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Option[StrView] = Some { value: v }
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "option_of_view_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Option[StrView] = Some { value: v }
t = "bye"
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}""",
    ),
    # A view copied into `Some` of type `Option[StrView]` keeps its entry, and so does the binder
    # of a `Some { value: u }` arm that takes it out (`Ty.optView`, `Pat.armTy`, #3806 item 2);
    # one read after its source is written stays E402. A `let` can no longer take it out, since
    # `let Some { .. }` does not cover `None` (R1563, E503).
    (
        "option_of_slice_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let b: Option[i64] = Some { value: 1 }
let w: StrView = std.str_slices.slice_clamped(let v, let b, let None)
let o: Option[StrView] = Some { value: w }
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "option_match_binder_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Option[StrView] = Some { value: v }
match o {
    Some { value: u } => {
        t = "bye"
        show(cap io, let u)
    }
    None => { }
}""",
    ),
    # A view copied into `Some` and then into a tuple keeps its entry, and so does the binder of a
    # `Some { value: x }` item of a tuple pattern in a `match` arm (`Value.strs`, `bindsTy`,
    # `Pat.armItem`, #3806 item 8); one read after its source is written stays E402. A `let` with
    # that pattern does not cover `(_, None)` (R1563, E503).
    (
        "tuple_match_nested_some_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Option[StrView] = Some { value: v }
let q: Tuple(Option[StrView], i64) = (o, 1)
match q {
    (Some { value: x }, n) => { show(cap io, let x) }
    (None, n) => { say(cap io, let n) }
}
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "tuple_match_nested_some_read_after_write",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let o: Option[StrView] = Some { value: v }
let q: Tuple(Option[StrView], i64) = (o, 1)
match q {
    (Some { value: x }, n) => {
        t = "bye"
        show(cap io, let x)
    }
    (None, n) => { say(cap io, let n) }
}""",
    ),
    (
        "closure_from_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let f: Fn(let i64) -> i64 = adder(let v)
let r: i64 = f(let 1)
say(cap io, let r)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "closure_from_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let f: Fn(let i64) -> i64 = adder(let v)
t = "bye"
let r: i64 = f(let 1)
say(cap io, let r)""",
    ),
    (
        "closure_capture_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let r: i64 = g(let 1)
say(cap io, let r)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "closure_capture_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
t = "bye"
let r: i64 = g(let 1)
say(cap io, let r)""",
    ),
    (
        "closure_kept_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let h: Fn(let i64) -> i64 = keep(let g)
t = "bye"
let r: i64 = h(let 1)
say(cap io, let r)""",
    ),
    # A closure passed on to a function of the module carries its captures' borrows to the call's
    # result and to the `inout` arguments the callee may store it in, so its source may be written
    # once the closure is read for the last time (#3562).
    (
        "closure_kept_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let h: Fn(let i64) -> i64 = keep(let g)
let r: i64 = h(let 1)
say(cap io, let r)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "closure_applied_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let r: i64 = apply(let g, let 1)
t = "bye"
say(cap io, let r)
std.io.print(cap io, let t)""",
    ),
    (
        "closure_stowed_after_last_use",
        False,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let z: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
var b: Slot = Slot { value: z }
stow(let g, inout b)
let k: Fn(let i64) -> i64 = b.value
let r: i64 = k(let 1)
say(cap io, let r)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "closure_stowed_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let z: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
var b: Slot = Slot { value: z }
stow(let g, inout b)
t = "bye"
let k: Fn(let i64) -> i64 = b.value
let r: i64 = k(let 1)
say(cap io, let r)""",
    ),
    (
        "closure_tuple_item_while_in_use",
        True,
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let p: Tuple(Fn(let i64) -> i64, i64) = (g, 1)
let (h, k): Tuple(Fn(let i64) -> i64, i64) = p
t = "bye"
let r: i64 = h(let 1)
say(cap io, let r)""",
    ),
    # A list holds the views appended to it and an item read from it holds the list's, so the
    # list or the item borrows the view's source until its last use, through `inout` append,
    # indexing, a `from` result and an `inout` call that stores an item of the list itself
    # (#3162). A list of records holding views carries them too, though its type names no view.
    (
        "list_append_in_use",
        True,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
t = "bye"
let n: i64 = std.list.len[StrView](let xs)""",
    ),
    (
        "list_append_after_last_use",
        False,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let n: i64 = std.list.len[StrView](let xs)
say(cap io, let n)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    # A function may store in a list of views it takes `inout` nothing another parameter lends
    # (R1433), so its call carries no `let` argument's borrow into the list (#3833).
    (
        "inout_view_list_takes_no_let_arg",
        False,
        """let z: Str = "zz"
var y: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let w: StrView = std.text.view(let z)
std.list.append[StrView](inout xs, sink w)
let v: StrView = std.text.view(let y)
keepnone(inout xs, let v)
y = "bye"
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    # A list's length borrows nothing from its items (#3162).
    (
        "list_len_assigned_then_write",
        False,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
var n: i64 = 0
n = std.list.len[StrView](let xs)
t = "bye"
let c: bool = eq_i64(let n, let 1)""",
    ),
    (
        "list_item_in_use",
        True,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let u: StrView = xs[0]
t = "bye"
show(cap io, let u)""",
    ),
    (
        "list_item_after_last_use",
        False,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let u: StrView = xs[0]
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "list_item_out_of_range",
        False,
        """let t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let u: StrView = xs[1]
show(cap io, let u)""",
    ),
    (
        "list_from_in_use",
        True,
        """var t: Str = "hello"
let ys: List[StrView] = listof(let t)
t = "bye"
let u: StrView = ys[0]
show(cap io, let u)""",
    ),
    (
        "list_from_after_last_use",
        False,
        """var t: Str = "hello"
let ys: List[StrView] = listof(let t)
let u: StrView = ys[0]
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "list_head_in_use",
        True,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let u: StrView = head(let xs)
t = "bye"
show(cap io, let u)""",
    ),
    (
        "list_head_after_last_use",
        False,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
let u: StrView = head(let xs)
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "list_dup_in_use",
        True,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
dup(inout xs)
t = "bye"
let u: StrView = xs[1]
show(cap io, let u)""",
    ),
    (
        "list_dup_after_last_use",
        False,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
std.list.append[StrView](inout xs, sink v)
dup(inout xs)
let u: StrView = xs[1]
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "list_loop_in_use",
        True,
        """var t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
var i: i64 = 0
loop 'l {
    let c: bool = ge_i64(let i, let 2)
    if c { break 'l }
    let v: StrView = std.text.view(let t)
    std.list.append[StrView](inout xs, sink v)
    t = "again"
    i = add_checked_i64(let i, let 1)
}
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    (
        "list_held_in_use",
        True,
        """var t: Str = "hello"
let hs: List[Held] = heldlist(let t)
t = "bye"
let h: Held = hs[0]
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "list_held_after_last_use",
        False,
        """var t: Str = "hello"
let hs: List[Held] = heldlist(let t)
let h: Held = hs[0]
let u: StrView = h.value
show(cap io, let u)
t = "bye"
std.io.print(cap io, let t)""",
    ),
    (
        "unique_view_beside_shared_view",
        True,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 1)
let a: MutView[i64] = std.list.mut_view[i64](inout xs)
let b: View[i64] = std.list.view[i64](let xs)
let t: Tuple(MutView[i64], View[i64]) = (a, b)
let (c, d): Tuple(MutView[i64], View[i64]) = t
let n: i64 = std.mut_slices.len[i64](let c)""",
    ),
    (
        "unique_view_write_through",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 2)
let m: MutView[i64] = std.list.mut_view[i64](inout xs)
m[0] = 7
let u: i64 = m[1]
let v: i64 = xs[0]
let c: bool = eq_i64(let v, let 7)
if c {
    var o: Str = "seven"
    std.io.print(cap io, let o)
}""",
    ),
    (
        "unique_view_slice_write_through",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 2)
std.list.append[i64](inout xs, sink 3)
let m: MutView[i64] = std.list.mut_view[i64](inout xs)
let lo: Option[i64] = Some { value: 1 }
let hi: Option[i64] = None
let s: MutView[i64] = std.mut_slices.slice_clamped[i64](let m, let lo, let hi)
s[0] = 9
let k: i64 = std.mut_slices.len[i64](let s)
let v: i64 = xs[1]
let c: bool = eq_i64(let v, let 9)
let e: bool = eq_i64(let k, let 2)
if c {
    if e {
        var o: Str = "nine"
        std.io.print(cap io, let o)
    }
}""",
    ),
    (
        "unique_view_after_last_use",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 1)
let m: MutView[i64] = std.list.mut_view[i64](inout xs)
m[0] = 4
let b: View[i64] = std.list.view[i64](let xs)
let u: i64 = b[0]
let c: bool = eq_i64(let u, let 4)
if c {
    var o: Str = "four"
    std.io.print(cap io, let o)
}""",
    ),
    # Item reads, `u = xs[0]`, `copy xs[0]` and `xs[i].f`, and element types with arguments,
    # read through a list, a `View` and a `MutView` (#3832).
    (
        "item_assign",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
var u: i64 = 0
u = xs[0]
say(cap io, let u)""",
    ),
    (
        "item_copy",
        False,
        """var xs: List[Str] = std.list.new[Str]()
std.list.append[Str](inout xs, sink "seven")
let s: Str = copy xs[0]
let v: StrView = std.text.view(let s)
show(cap io, let v)""",
    ),
    (
        "item_field",
        False,
        """var xs: List[Counter] = std.list.new[Counter]()
let c: Counter = Counter { count: 9 }
std.list.append[Counter](inout xs, sink c)
let i: i64 = 0
let n: i64 = xs[i].count
say(cap io, let n)""",
    ),
    (
        "item_option",
        False,
        """var xs: List[Option[i64]] = std.list.new[Option[i64]]()
let a: Option[i64] = Some { value: 5 }
std.list.append[Option[i64]](inout xs, sink a)
let b: Option[i64] = xs[0]
match b {
    Some { value: k } => { say(cap io, let k) }
    None => { say(cap io, let 0) }
}""",
    ),
    (
        "item_tuple",
        False,
        """var xs: List[Tuple(i64, i64)] = std.list.new[Tuple(i64, i64)]()
let p: Tuple(i64, i64) = (3, 4)
std.list.append[Tuple(i64, i64)](inout xs, sink p)
let q: Tuple(i64, i64) = xs[0]
let (a, b): Tuple(i64, i64) = q
say(cap io, let b)""",
    ),
    (
        "item_nested",
        False,
        """var xs: List[List[i64]] = std.list.new[List[i64]]()
var ys: List[i64] = std.list.new[i64]()
std.list.append[i64](inout ys, sink 6)
std.list.append[List[i64]](inout xs, sink ys)
let zs: List[i64] = copy xs[0]
let n: i64 = zs[0]
say(cap io, let n)""",
    ),
    (
        "item_view_option",
        False,
        """var xs: List[Option[i64]] = std.list.new[Option[i64]]()
let a: Option[i64] = Some { value: 8 }
std.list.append[Option[i64]](inout xs, sink a)
let w: View[Option[i64]] = std.list.view[Option[i64]](let xs)
let b: Option[i64] = w[0]
match b {
    Some { value: k } => { say(cap io, let k) }
    None => { say(cap io, let 0) }
}""",
    ),
    (
        "item_mutview_option",
        False,
        """var xs: List[Option[i64]] = std.list.new[Option[i64]]()
let a: Option[i64] = None
std.list.append[Option[i64]](inout xs, sink a)
let m: MutView[Option[i64]] = std.list.mut_view[Option[i64]](inout xs)
let c: Option[i64] = Some { value: 5 }
m[0] = c
let b: Option[i64] = xs[0]
match b {
    Some { value: k } => { say(cap io, let k) }
    None => { say(cap io, let 0) }
}""",
    ),
    # `std.slices` over a view (#3868 item 4): `slice_exact` panics with `bounds` unless
    # `0 <= start <= stop <= len` (R499), and its result borrows the view's source.
    (
        "view_slice_exact",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = std.slices.slice_exact[i64](let v, let 1, let 3)
let n: i64 = std.slices.len[i64](let w)
say(cap io, let n)
let k: i64 = w[1]
say(cap io, let k)""",
    ),
    (
        "view_slice_exact_past_end",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = std.slices.slice_exact[i64](let v, let 2, let 5)
let k: i64 = w[0]
say(cap io, let k)""",
    ),
    (
        "view_slice_exact_reversed",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = std.slices.slice_exact[i64](let v, let 3, let 2)
let n: i64 = std.slices.len[i64](let w)
say(cap io, let n)""",
    ),
    (
        "view_slice_exact_source_written",
        True,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = std.slices.slice_exact[i64](let v, let 0, let 2)
std.list.append[i64](inout xs, sink 9)
let k: i64 = w[0]
say(cap io, let k)""",
    ),
    (
        "view_slice_clamped_open_end",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
let v: View[i64] = std.list.view[i64](let xs)
let lo: Option[i64] = Some { value: 2 }
let w: View[i64] = std.slices.slice_clamped[i64](let v, let lo, let None)
let n: i64 = std.slices.len[i64](let w)
say(cap io, let n)
let k: i64 = w[0]
say(cap io, let k)""",
    ),
    # `bisect_left` and `bisect_right` over a view of `i64` with no key (#3868 item 4): the index
    # each prints is the name at that index in `ns`. The last view is unsorted, where both sides
    # must still give the index `yan`'s binary search gives.
    (
        "view_bisect",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 7)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.bisect_left[i64, i64](let v, let 3, let None)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let r: i64 = std.slices.bisect_right[i64, i64](let v, let 3, let None)
let rs: Str = copy ns[r]
let rv: StrView = std.text.view(let rs)
show(cap io, let rv)""",
    ),
    (
        "view_bisect_below",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 2)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 8)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.bisect_left[i64, i64](let v, let 1, let None)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let r: i64 = std.slices.bisect_right[i64, i64](let v, let 1, let None)
let rs: Str = copy ns[r]
let rv: StrView = std.text.view(let rs)
show(cap io, let rv)""",
    ),
    (
        "view_bisect_above",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 2)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 8)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.bisect_left[i64, i64](let v, let 9, let None)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let r: i64 = std.slices.bisect_right[i64, i64](let v, let 9, let None)
let rs: Str = copy ns[r]
let rv: StrView = std.text.view(let rs)
show(cap io, let rv)""",
    ),
    (
        "view_bisect_empty",
        False,
        """var xs: List[i64] = std.list.new[i64]()
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.bisect_left[i64, i64](let v, let 5, let None)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let r: i64 = std.slices.bisect_right[i64, i64](let v, let 5, let None)
let rs: Str = copy ns[r]
let rv: StrView = std.text.view(let rs)
show(cap io, let rv)""",
    ),
    (
        "view_bisect_unsorted",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 5)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 2)
std.list.append[i64](inout xs, sink 3)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
std.list.append[Str](inout ns, sink "5")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.bisect_left[i64, i64](let v, let 3, let None)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let r: i64 = std.slices.bisect_right[i64, i64](let v, let 3, let None)
let rs: Str = copy ns[r]
let rv: StrView = std.text.view(let rs)
show(cap io, let rv)""",
    ),
    # `count` and `contains` over a view of `i64` (#3868 item 4): the count prints as the name at
    # that index in `ns`, and `contains` as "yes" or "no". The value is present several times, once,
    # not at all, and the view is empty.
    (
        "view_count_contains",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 7)
std.list.append[i64](inout xs, sink 3)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
std.list.append[Str](inout ns, sink "5")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.count[i64](let v, let 3)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let h: bool = std.slices.contains[i64](let v, let 3)
if h {
    std.io.print(cap io, let "yes")
} else {
    std.io.print(cap io, let "no")
}""",
    ),
    (
        "view_count_assigned_then_list_grows",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
var k: i64 = 0
var h: bool = false
let v: View[i64] = std.list.view[i64](let xs)
k = std.slices.count[i64](let v, let 3)
h = std.slices.contains[i64](let v, let 1)
std.list.append[i64](inout xs, sink 3)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
if h {
    std.io.print(cap io, let "yes")
} else {
    std.io.print(cap io, let "no")
}""",
    ),
    (
        "view_count_contains_once",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 5)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
std.list.append[Str](inout ns, sink "5")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.count[i64](let v, let 4)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let h: bool = std.slices.contains[i64](let v, let 4)
if h {
    std.io.print(cap io, let "yes")
} else {
    std.io.print(cap io, let "no")
}""",
    ),
    (
        "view_count_contains_absent",
        False,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 3)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 4)
std.list.append[i64](inout xs, sink 1)
std.list.append[i64](inout xs, sink 5)
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
std.list.append[Str](inout ns, sink "1")
std.list.append[Str](inout ns, sink "2")
std.list.append[Str](inout ns, sink "3")
std.list.append[Str](inout ns, sink "4")
std.list.append[Str](inout ns, sink "5")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.count[i64](let v, let 9)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let h: bool = std.slices.contains[i64](let v, let 9)
if h {
    std.io.print(cap io, let "yes")
} else {
    std.io.print(cap io, let "no")
}""",
    ),
    (
        "view_count_contains_empty",
        False,
        """var xs: List[i64] = std.list.new[i64]()
var ns: List[Str] = std.list.new[Str]()
std.list.append[Str](inout ns, sink "0")
let v: View[i64] = std.list.view[i64](let xs)
let k: i64 = std.slices.count[i64](let v, let 5)
let ks: Str = copy ns[k]
let kv: StrView = std.text.view(let ks)
show(cap io, let kv)
let h: bool = std.slices.contains[i64](let v, let 5)
if h {
    std.io.print(cap io, let "yes")
} else {
    std.io.print(cap io, let "no")
}""",
    ),
    # A branch that returns leaves no borrow for the code after its `if` (#3147); one that breaks
    # out of a loop still does.
    (
        "returning_branch_borrow_not_exported",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 0, let 1)
var d: StrView = w
if c {
    d = whole(let y)
    show(cap io, let d)
    ret ()
}
y = "bye"
show(cap io, let d)""",
    ),
    # A copy made on a path that breaks out of the loop is not fed back to the loop's top; one
    # made on a path that continues is (#3153).
    (
        "breaking_path_copy_not_fed_back",
        False,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var a: StrView = w
var b: StrView = w
var i: i64 = 0
loop 'l {
    b = a
    let e: bool = ge_i64(let i, let 2)
    if e {
        a = whole(let y)
        break 'l
    }
    i = add_checked_i64(let i, let 1)
}
y = "bye"
show(cap io, let b)""",
    ),
    (
        "continuing_path_copy_fed_back",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var a: StrView = w
var b: StrView = w
var i: i64 = 0
loop 'l {
    b = a
    let e: bool = ge_i64(let i, let 2)
    if e { break 'l }
    i = add_checked_i64(let i, let 1)
    let f: bool = ge_i64(let i, let 1)
    if f {
        a = whole(let y)
        continue 'l
    }
}
y = "bye"
show(cap io, let b)""",
    ),
    # A loop body's binding that shadows an outer name is a new variable: the next iteration's
    # read of the outer name does not take the body's loan (#3152).
    (
        "loop_body_shadow_not_fed_back",
        False,
        """let z: Str = "zz"
var y: Str = "hello"
let w: StrView = std.text.view(let z)
let v: StrView = w
var d: StrView = w
let a: StrView = std.text.view(let y)
var i: i64 = 0
loop 'l {
    let e: bool = ge_i64(let i, let 2)
    if e { break 'l }
    d = v
    let v: StrView = a
    i = add_checked_i64(let i, let 1)
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "breaking_branch_borrow_exported",
        True,
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 0, let 1)
var d: StrView = w
loop 'a {
    if c {
        d = whole(let y)
        break 'a
    }
    break 'a
}
y = "bye"
show(cap io, let d)""",
    ),
]

# Programs both checkers reject, neither by E402: each (name, body of `main`) reads a name out of
# scope. `yancore check` says the function is ill-typed, `yan check` reports E200 (#3148).
SCOPE = [
    (
        "par_jump_binding_read_after",
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
let c: bool = ge_i64(let 0, let 1)
jp k() {
    ret ()
}
par {
    { let v: StrView = std.text.view(let y)
      if c { jump k() } }
}
y = "bye"
show(cap io, let v)""",
    ),
    # What a nested block binds ends with it (#3158): an `if` branch's, a loop body's and a
    # `match` arm's.
    (
        "if_binding_read_after",
        """let y: Str = "hello"
let c: bool = ge_i64(let 1, let 0)
if c { let v: StrView = std.text.view(let y) }
show(cap io, let v)""",
    ),
    (
        "loop_binding_read_after",
        """let y: Str = "hello"
loop 'l {
    let v: StrView = std.text.view(let y)
    break 'l
}
show(cap io, let v)""",
    ),
    (
        "match_arm_binding_read_after",
        """let y: Str = "hello"
let n: i64 = 1
match n {
    1 => { let v: StrView = std.text.view(let y) }
    _ => { }
}
show(cap io, let v)""",
    ),
]


def scope_check(d: Path, yan: str, yancore: str) -> int:
    """`yan check` reports E200 and `yancore check` calls `main` ill-typed on each `SCOPE` probe."""
    wrong = 0
    for name, body in SCOPE:
        f = probe(d, name, body)
        marks = [("yancore", yancore, "ill-typed: fn `main`"), ("yan", yan, "E200 ")]
        for tool, cmd, mark in marks:
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            if p.returncode != 1 or mark not in p.stdout + p.stderr:
                wrong += 1
                want = mark.strip()
                print(f"SCOPE {f.name}: {tool} check expected {want!r}, got exit {p.returncode}")
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(SCOPE) - wrong} scope probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Writes of a binding that is not mutable (E403, 4.1): each (name, E403 expected, extra functions,
# body of `main`). Only a `var` of one name and an `inout` parameter are assigned, whole or in
# part; a `let`, a pattern's or arm's binder, a join point parameter and a `let` or `sink`
# parameter are not, and a `let` is not passed `inout`, where a `sink` parameter may be. A closure
# writes through a capture by reference only a variable its maker may assign; it may keep a
# capture of any other (`Fn.mutOk`, #3806 item 6).
MUTABLE = [
    (
        "sink_param_assigned",
        True,
        """fn sink_set(sink t: Str) -> Unit {
    t = "x"
    ret ()
}
""",
        """let s: Str = "a"
sink_set(sink s)""",
    ),
    (
        "sink_param_part_assigned",
        True,
        """record Count { n: i64 }

fn sink_bump(sink c: Count) -> Unit {
    c.n = 3
    ret ()
}
""",
        """let c: Count = Count { n: 1 }
sink_bump(sink c)""",
    ),
    (
        "let_param_assigned",
        True,
        """fn let_set(let t: Str) -> Unit {
    t = "x"
    ret ()
}
""",
        """let s: Str = "a"
let_set(let s)""",
    ),
    (
        "let_assigned",
        True,
        "",
        """let s: Str = "a"
s = "b"
std.io.print(cap io, let s)""",
    ),
    (
        "arm_binder_assigned",
        True,
        "",
        """let o: Option[i64] = Some { value: 1 }
match o {
    Some { value: x } => { x = 2 }
    None => { }
}""",
    ),
    (
        "jp_param_assigned",
        True,
        "",
        """jp k(let x: i64) {
    x = 2
    ret ()
}
jump k(1)""",
    ),
    (
        "let_passed_inout",
        True,
        """fn bump(inout n: i64) -> Unit {
    n = 3
    ret ()
}
""",
        """let n: i64 = 1
bump(inout n)""",
    ),
    (
        "let_captured_by_ref_written",
        True,
        "",
        """let n: i64 = 1
let f: Fn() -> Unit = fn [inout n]() -> Unit {
    n = 2
    ret ()
}
f()""",
    ),
    (
        "sink_captured_by_ref_written",
        True,
        """fn sink_cap(sink n: i64) -> Unit {
    let f: Fn() -> Unit = fn [inout n]() -> Unit {
        n = 2
        ret ()
    }
    f()
    ret ()
}
""",
        "sink_cap(sink 1)",
    ),
    (
        "sink_param_passed_inout",
        False,
        """fn sink_put(sink t: Str) -> Unit {
    let z: Str = "z"
    let v: StrView = std.text.view(let z)
    put(let v, inout t)
    ret ()
}
""",
        """let s: Str = "a"
sink_put(sink s)""",
    ),
    (
        "sink_param_copied_to_var",
        False,
        """fn sink_var(sink t: Str) -> Unit {
    var u: Str = t
    u = "x"
    ret ()
}
""",
        """let s: Str = "a"
sink_var(sink s)""",
    ),
    (
        "let_captured_by_ref_kept",
        False,
        "",
        """let n: i64 = 1
let f: Fn() -> i64 = fn [inout n]() -> i64 {
    ret n
}
let m: i64 = f()""",
    ),
    (
        "var_captured_by_ref_written",
        False,
        "",
        """var n: i64 = 1
let f: Fn() -> Unit = fn [inout n]() -> Unit {
    n = 2
    ret ()
}
f()""",
    ),
    (
        "let_captured_by_ref_written_in_nested_closure",
        True,
        "",
        """let n: i64 = 1
let f: Fn() -> Unit = fn [inout n]() -> Unit {
    let g: Fn() -> Unit = fn [inout n]() -> Unit {
        n = 2
        ret ()
    }
    ret ()
}
f()""",
    ),
    (
        "let_captured_by_ref_read_in_nested_closure",
        False,
        "",
        """let n: i64 = 1
let f: Fn() -> i64 = fn [inout n]() -> i64 {
    let g: Fn() -> i64 = fn [inout n]() -> i64 {
        ret n
    }
    ret n
}
let m: i64 = f()""",
    ),
    # A contract passes neither a parameter named `_x` nor the result `out` inout, and the
    # model reads `example` and `decreases` expressions for E403 too (#3843).
    (
        "contract_requires_underscore_param_inout",
        True,
        """fn touch(inout n: i64) -> bool {
    ret true
}

fn under(let _x: i64) -> i64
    requires touch(inout _x)
{
    ret _x
}
""",
        """let r: i64 = under(let 1)""",
    ),
    (
        "contract_ensures_result_inout",
        True,
        """fn touch(inout n: i64) -> bool {
    ret true
}

fn res(let x: i64) -> i64
    ensures touch(inout out)
{
    ret x
}
""",
        """let r: i64 = res(let 1)""",
    ),
    (
        "contract_example_let_param_inout",
        True,
        """fn touch(inout n: i64) -> bool {
    ret true
}

fn ex(let x: i64) -> i64
    example touch(inout x)
{
    ret x
}
""",
        """let r: i64 = ex(let 1)""",
    ),
    (
        "contract_decreases_let_param_inout",
        True,
        """fn touch(inout n: i64) -> bool {
    ret true
}

fn dec(let x: i64) -> i64
    decreases touch(inout x)
{
    ret x
}
""",
        """let r: i64 = dec(let 1)""",
    ),
    (
        "contract_inout_param_inout",
        False,
        """fn touch(inout n: i64) -> bool {
    ret true
}

fn ok(inout y: i64) -> i64
    requires touch(inout y)
    ensures touch(inout y)
{
    ret y
}
""",
        """var v: i64 = 1
let r: i64 = ok(inout v)""",
    ),
]


# Probes whose contract passes a place `inout`: `yan check` refuses each with E621, mutable or not
# (R1601), a rule the model does not have. An `example` is a test and may pass one.
WRITES_IN_CONTRACT = {
    "contract_requires_underscore_param_inout",
    "contract_ensures_result_inout",
    "contract_decreases_let_param_inout",
    "contract_inout_param_inout",
}


def mutable_check(d: Path, yan: str, yancore: str) -> int:
    """`yancore check` and `yan check` each report E403, and only E403, exactly on the `MUTABLE`
    probes that write a binding that is not mutable, and accept the others (#3806 item 6); on a
    write in a contract `yan check` reports E621 alone."""
    wrong = 0
    for name, bad, fns, body in MUTABLE:
        f = probe(d, name, body, fns)
        contract = name in WRITES_IN_CONTRACT
        code = "E621" if contract else "E403"
        for tool, cmd, out, want, mark in [
            ("yancore", yancore, "stderr", "E403" if bad else None, "error[E403]"),
            ("yan", yan, "stdout", code if bad or contract else None, f"{code} "),
        ]:
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            lines = getattr(p, out).splitlines()
            only = bool(lines) and all(ln.startswith(mark) for ln in lines)
            if only != bool(want) or p.returncode != (1 if want else 0):
                wrong += 1
                expected = want or "no error"
                print(f"MUTABLE {f.name}: {tool} check expected {expected}, got {p.returncode}")
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(MUTABLE) - wrong} mutable probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Programs whose view outlives its source by a path neither E402 nor the scope rule names: each
# (name, `yan check` code, extra items, body of `main`) both checkers reject, `yancore check` by
# any error. Native code read freed memory on each before `yan check` rejected it.
HOLDER = "record Holder { value: Fn(let i64) -> i64 }\n"

OUTLIVE = [
    # A call through a `Fn` parameter may return a view of a `Str` it is passed `let`, so a
    # wrapper that returns it must name that argument's parameter (#3911).
    (
        "viavar_str_arg_view_returned_unnamed",
        "E414",
        """fn wrap(
    let g: Fn(let Str) -> StrView,
    let s: Str,
    let spare: Str
) -> StrView from spare {
    let w: StrView = g(let s)
    ret w
}
""",
        """var t: Str = "ab"
let g: Fn(let Str) -> StrView = fn [](let s: Str) -> StrView {
    let v: StrView = std.text.view(let s)
    ret v
}
let w: StrView = wrap(let g, let t, let "zz")
show(cap io, let w)""",
    ),
    # A view a call through a `Fn` parameter returns borrows what the closures passed to it
    # capture, so a wrapper that returns it must name them (#3906).
    (
        "viavar_closure_arg_capture_returned_unnamed",
        "E414",
        """fn mk(
    let g: Fn(let Fn(let i64) -> i64) -> Fn(let i64) -> i64,
    let s: StrView
) -> Fn(let i64) -> i64 {
    let h: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {
        ret i
    }
    let r: Fn(let i64) -> i64 = g(let h)
    ret r
}
""",
        """let a: Str = "ab"
let v: StrView = std.text.view(let a)
let g: Fn(let Fn(let i64) -> i64) -> Fn(let i64) -> i64 = fn [](
    let f: Fn(let i64) -> i64
) -> Fn(let i64) -> i64 {
    ret f
}
let k: Fn(let i64) -> i64 = mk(let g, let v)""",
    ),
    # A function that may return an `inout` view as the caller lent it must name it in its `from`
    # clause, even after re-pointing it on one path (#3049).
    (
        "inout_view_returned_unnamed",
        "E414",
        """fn either(inout a: StrView, let s: Str, let c: bool) -> StrView from s {
    if c {
        a = std.text.view(let s)
    }
    ret a
}
""",
        """let y: Str = "hello"
let z: Str = "zz"
var a: StrView = std.text.view(let y)
let w: StrView = either(inout a, let z, let false)
show(cap io, let w)""",
    ),
    # A returned `inout` list of records holding views still holds the items the caller lent,
    # though a `from` could not name the list (#3162).
    (
        "inout_held_list_returned_unnamed",
        "E414",
        """fn dupret(inout ys: List[Held], let t: Str) -> List[Held] from t {
    let w: Held = ys[0]
    std.list.append[Held](inout ys, sink w)
    ret ys
}
""",
        """var s: Str = "hello"
let t: Str = "x"
var ys: List[Held] = std.list.new[Held]()
let h: Held = held(let s)
std.list.append[Held](inout ys, sink h)
let zs: List[Held] = dupret(inout ys, let t)
let n: i64 = std.list.len[Held](let zs)""",
    ),
    # What a function stores through an `inout` parameter outlives the call (R1433, #3162, #3716).
    (
        "inout_store_local_view",
        "E414",
        """fn stash(inout t: StrView) -> Unit {
    let s: Str = std.text.concat(let "lo", let "cal-heap-string-long-enough")
    let v: StrView = std.text.view(let s)
    t = v
    ret ()
}
""",
        """let z: Str = "zz"
var w: StrView = std.text.view(let z)
stash(inout w)
show(cap io, let w)""",
    ),
    # An assignment to a part of a value gives the whole the part's sources (RFC 0174 D6, #3562).
    (
        "part_assign_local_view_returned",
        "E414",
        """fn mkheld(let t: Str) -> Held from t {
    let s: Str = std.text.concat(let "lo", let "cal-heap-string-long-enough")
    let w: StrView = std.text.view(let s)
    let v: StrView = std.text.view(let t)
    var h: Held = Held { value: v }
    h.value = w
    ret h
}
""",
        """let t: Str = "hello"
let h: Held = mkheld(let t)
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "part_assign_local_view_stored",
        "E414",
        """fn stashh(inout h: Held) -> Unit {
    let s: Str = std.text.concat(let "lo", let "cal-heap-string-long-enough")
    let v: StrView = std.text.view(let s)
    h.value = v
    ret ()
}
""",
        """let z: Str = "zz"
let w: StrView = std.text.view(let z)
var h: Held = Held { value: w }
stashh(inout h)
let u: StrView = h.value
show(cap io, let u)""",
    ),
    # A parameter assigned only in part still holds what the caller passed in its other parts,
    # which a `from` naming the part's source does not cover (`Fn.viewSrcs`, #3562).
    (
        "part_assign_param_returned",
        "E414",
        """record Pair { a: StrView, b: StrView }

fn update(inout h: Pair, let v: StrView) -> Pair from v {
    h.a = v
    ret h
}
""",
        """let s: Str = "hello"
let z: Str = "zz"
let x: StrView = std.text.view(let s)
let y: StrView = std.text.view(let z)
var h: Pair = Pair { a: x, b: y }
let r: Pair = update(inout h, let x)
let u: StrView = r.b
show(cap io, let u)""",
    ),
    (
        "inout_store_view_of_str_parameter",
        "E414",
        """fn mk(let s: Str, inout t: StrView) -> Unit {
    t = std.text.view(let s)
    ret ()
}
""",
        """let h: Str = "hel"
let z: Str = "zz"
var y: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
var w: StrView = std.text.view(let z)
mk(let y, inout w)
y = std.text.concat(let h, let "XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX")
show(cap io, let w)""",
    ),
    (
        "inout_passed_on_then_source_written",
        "E402",
        """fn via(let s: StrView, inout t: StrView) -> Unit {
    hold(let s, inout t)
    ret ()
}
""",
        """var y: Str = "hello"
let z: Str = "zz"
var w: StrView = std.text.view(let z)
let v: StrView = std.text.view(let y)
via(let v, inout w)
y = "bye"
show(cap io, let w)""",
    ),
    (
        "view_of_branch_local_copied_out",
        "E414",
        "",
        """let h: Str = "hel"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let b: bool = true
if b {
    let s: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
    let v: StrView = std.text.view(let s)
    d = v
}
show(cap io, let d)""",
    ),
    (
        "view_in_record_field_source_assigned",
        "E402",
        "record Box { value: StrView }\n",
        """let h: Str = "hel"
var y: Str = std.text.concat(let h, let "lo-heap-string-long-enough")
let v: StrView = std.text.view(let y)
let bx: Box = Box { value: v }
y = std.text.concat(let h, let "XXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX")
let u: StrView = bx.value
show(cap io, let u)""",
    ),
    (
        "tuple_of_local_view_returned",
        "E414",
        """fn mk() -> Tuple(StrView, i64) {
    let t: Str = "hi"
    let v: StrView = std.text.view(let t)
    let p: Tuple(StrView, i64) = (v, 1)
    ret p
}
""",
        """let (a, n): Tuple(StrView, i64) = mk()
show(cap io, let a)""",
    ),
    (
        "record_of_local_view_returned",
        "E414",
        """fn mkheld() -> Held {
    let t: Str = "hi"
    let v: StrView = std.text.view(let t)
    let h: Held = Held { value: v }
    ret h
}
""",
        """let h: Held = mkheld()
let u: StrView = h.value
show(cap io, let u)""",
    ),
    (
        "option_of_local_view_returned",
        "E414",
        """fn mkopt() -> Option[StrView] {
    let t: Str = "hi"
    let v: StrView = std.text.view(let t)
    let o: Option[StrView] = Some { value: v }
    ret o
}
""",
        """let o: Option[StrView] = mkopt()
match o {
    Some { value: u } => { show(cap io, let u) }
    None => { }
}""",
    ),
    (
        "closure_of_local_view_returned",
        "E414",
        """fn mkclos() -> Fn(let i64) -> i64 {
    let t: Str = "hello"
    let v: StrView = std.text.view(let t)
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let n: i64 = std.str_slices.char_count(let v)
        ret n
    }
    ret f
}
""",
        """let g: Fn(let i64) -> i64 = mkclos()
let r: i64 = g(let 1)
say(cap io, let r)""",
    ),
    (
        "closure_kept_of_local_view_returned",
        "E414",
        """fn mkkept() -> Fn(let i64) -> i64 {
    let t: Str = "hello"
    let v: StrView = std.text.view(let t)
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let n: i64 = std.str_slices.char_count(let v)
        ret n
    }
    let k: Fn(let i64) -> i64 = keep(let f)
    ret k
}
""",
        """let g: Fn(let i64) -> i64 = mkkept()
let r: i64 = g(let 1)
say(cap io, let r)""",
    ),
    (
        "closure_of_view_returned_without_from",
        "E414",
        """fn mkfree(let s: StrView) -> Fn(let i64) -> i64 {
    let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {
        let n: i64 = std.str_slices.char_count(let s)
        ret n
    }
    ret f
}
""",
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = mkfree(let v)
t = "bye"
let r: i64 = g(let 1)
say(cap io, let r)""",
    ),
    # A declared record hides its closure from R1435, so a function returns a parameter of that
    # type only `from` it, and its caller keeps what the closure borrows (R1416, #3712).
    (
        "holder_param_returned_without_from",
        "E414",
        HOLDER
        + """
fn keepfree(let h: Holder) -> Holder {
    ret h
}
""",
        """let g: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 {
    ret i
}
let h: Holder = Holder { value: g }
let k: Holder = keepfree(let h)
let f: Fn(let i64) -> i64 = k.value
let r: i64 = f(let 1)
say(cap io, let r)""",
    ),
    (
        "holder_from_param_of_local_returned",
        "E414",
        HOLDER
        + """
fn keepfrom(let h: Holder) -> Holder from h {
    ret h
}

fn leak() -> Holder {
    let t: Str = "hello"
    let s: StrView = std.text.view(let t)
    let f: Fn(let i64) -> i64 = adder(let s)
    let h: Holder = Holder { value: f }
    let k: Holder = keepfrom(let h)
    ret k
}
""",
        """let k: Holder = leak()
let f: Fn(let i64) -> i64 = k.value
let r: i64 = f(let 1)
say(cap io, let r)""",
    ),
    # A list holding a view of a local is returned, or stored through an `inout` list parameter
    # where the caller reads it, as is a view of another parameter's storage or one another
    # parameter lends, which the caller does not see the list keep (R1433, #3162).
    (
        "list_returned_without_from",
        "E414",
        """fn mklocal() -> List[StrView] {
    let s: Str = "abc"
    let v: StrView = std.text.view(let s)
    var xs: List[StrView] = std.list.new[StrView]()
    std.list.append[StrView](inout xs, sink v)
    ret xs
}
""",
        """let ys: List[StrView] = mklocal()
let u: StrView = ys[0]
show(cap io, let u)""",
    ),
    (
        "list_returned_from_local",
        "E414",
        """fn mkfrom(let t: Str) -> List[StrView] from t {
    let s: Str = "abc"
    let v: StrView = std.text.view(let s)
    var xs: List[StrView] = std.list.new[StrView]()
    std.list.append[StrView](inout xs, sink v)
    ret xs
}
""",
        """let t: Str = "hello"
let ys: List[StrView] = mkfrom(let t)
let u: StrView = ys[0]
show(cap io, let u)""",
    ),
    (
        "list_item_returned_local",
        "E414",
        """fn firstlocal(let t: Str) -> StrView from t {
    let s: Str = "abc"
    let v: StrView = std.text.view(let s)
    var xs: List[StrView] = std.list.new[StrView]()
    std.list.append[StrView](inout xs, sink v)
    let u: StrView = xs[0]
    ret u
}
""",
        """let t: Str = "hello"
let u: StrView = firstlocal(let t)
show(cap io, let u)""",
    ),
    (
        "list_inout_stores_local",
        "E414",
        """fn stashlocal(inout ys: List[StrView]) -> Unit {
    let s: Str = "abc"
    let v: StrView = std.text.view(let s)
    std.list.append[StrView](inout ys, sink v)
    ret ()
}
""",
        """var xs: List[StrView] = std.list.new[StrView]()
stashlocal(inout xs)
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    (
        "list_inout_stores_param_storage",
        "E414",
        """fn stashstr(inout ys: List[StrView], let s: Str) -> Unit {
    let v: StrView = std.text.view(let s)
    std.list.append[StrView](inout ys, sink v)
    ret ()
}
""",
        """let t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
stashstr(inout xs, let t)
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    (
        "list_inout_stores_param_view",
        "E414",
        """fn stashview(inout ys: List[StrView], let a: StrView) -> Unit {
    std.list.append[StrView](inout ys, sink a)
    ret ()
}
""",
        """let t: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let t)
stashview(inout xs, let v)
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    # A record, like a list, is a container: one passed `inout` takes no view another parameter
    # lends (R1433, #3833).
    (
        "record_inout_stores_param_view",
        "E414",
        """fn put2(inout h: Held, let v: StrView) -> Unit {
    h = Held { value: v }
    ret ()
}
""",
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var h: Held = Held { value: w }
let v: StrView = std.text.view(let y)
put2(inout h, let v)
let u: StrView = h.value
show(cap io, let u)""",
    ),
]


def outlive_check(d: Path, yan: str, yancore: str) -> int:
    """Both checkers reject each `OUTLIVE` probe, `yan check` with its code (#3139, #3141)."""
    wrong = 0
    for name, code, fns, body in OUTLIVE:
        f = probe(d, name, body, fns)
        for tool, cmd, mark in [("yancore", yancore, ""), ("yan", yan, f"{code} ")]:
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            if p.returncode != 1 or mark not in p.stdout:
                wrong += 1
                want = code if mark else "an error"
                print(f"OUTLIVE {f.name}: {tool} check expected {want}, got exit {p.returncode}")
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(OUTLIVE) - wrong} outlive probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Programs T2's premise must reject, as a copy of a view outlives the view's group there (#3133).
# Each form of copy is one probe: a copy out of a branch
# (E402 too, as its source is written while the copy is in use, #3132), a `match` binding of a
# view, a view a call returns assigned to an `inout` parameter, a view a fallible call returns
# through `?` and through `try`, a view in a module's own sum named `Option`, which is not the
# std one, and a view passed to a join point whose body writes its source before it reads the
# parameter (E402 too).
# `copy_in_use` (above) is another. Each entry is (name, extra functions, body of `main`).
PICKF = """\
record Bad { code: i64 }

fn pickf(let s: StrView) -> StrView from s fail Bad {
    ret s
}
"""

NOT_CLEAN = [
    (
        "viavar_view_read_after_write",
        """\
fn run_before(let f: Fn(let StrView) -> StrView, cap io: Io) -> Unit {
    var t: Str = "ab"
    let v: StrView = std.text.view(let t)
    let w: StrView = f(let v)
    t = "cd"
    show(cap io, let w)
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let g: Fn(let StrView) -> StrView = fn [](let s: StrView) -> StrView {
    ret s
}
run_before(let g, cap io)""",
    ),
    (
        "par_source_written_in_later_branch",
        "",
        """var y: Str = "hello"
let z: Str = "zz"
var d: StrView = std.text.view(let z)
par {
    { d = std.text.view(let y) }
    { y = "bye" }
}
show(cap io, let d)""",
    ),
    (
        "copy_out_of_branch",
        "",
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
let c: bool = true
if c {
    let v: StrView = std.text.view(let y)
    d = v
}
y = "bye"
show(cap io, let d)""",
    ),
    (
        "assign_view_call",
        """\
fn keepd(cap io: Io, inout d: StrView) -> Unit {
    var y: Str = "hello"
    let c: bool = true
    if c {
        let v: StrView = std.text.view(let y)
        d = pick(let v, let v, let c)
    }
    y = "bye"
    show(cap io, let d)
    ret ()
}
""",
        """let z: Str = "zz"
let w: StrView = std.text.view(let z)
var d: StrView = w
keepd(cap io, inout d)""",
    ),
    (
        "match_copy",
        "",
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
match v {
    c => {
        y = "new"
        show(cap io, let c)
    }
}""",
    ),
    (
        "prop_copy",
        PICKF
        + """
fn propc(cap io: Io) -> Unit fail Bad {
    var y: Str = "hello"
    let v: StrView = std.text.view(let y)
    let w: StrView = pickf(let v)?
    y = "bye"
    show(cap io, let w)
    ret ()
}
""",
        """let r: Result[Unit, Bad] = try propc(cap io)""",
    ),
    (
        "user_option",
        "sum Option { Box { value: StrView } }\n",
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
let box: Option = Box { value: v }
y = "bye"
jp k() { ret () }
match box {
    Box { value: w } => {
        show(cap io, let w)
        jump k()
    }
}""",
    ),
    (
        "try_copy",
        PICKF,
        """var y: Str = "hello"
let v: StrView = std.text.view(let y)
let r: Result[StrView, Bad] = try pickf(let v)
y = "bye"
jp k() { ret () }
match r {
    Ok { value: w } => {
        show(cap io, let w)
        jump k()
    }
    Err { error: e } => { jump k() }
}""",
    ),
    # A closure passed on beside one that captures by reference: the callee may store it in the
    # captured variable, which the model's E402 does not follow, so the function keeps the strict
    # rule (`Call.followsClos`, #3562). `yan check` reports E402 (`YAN_ONLY`, #3808).
    (
        "closure_stowed_through_ref_capture",
        """\
fn pass_on(inout h: Fn(let Fn(let i64) -> i64) -> Unit, let g: Fn(let i64) -> i64) -> Unit {
    h(let g)
    ret ()
}
""",
        """var t: Str = "hello"
let v: StrView = std.text.view(let t)
let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
    let n: i64 = std.str_slices.char_count(let v)
    ret n
}
let z: Fn(let i64) -> i64 = fn [](let i: i64) -> i64 { ret i }
var b: Slot = Slot { value: z }
var h: Fn(let Fn(let i64) -> i64) -> Unit = fn [inout b](let k: Fn(let i64) -> i64) -> Unit {
    b.value = k
    ret ()
}
pass_on(inout h, let g)
t = "bye"
let k: Fn(let i64) -> i64 = b.value
let r: i64 = k(let 1)
say(cap io, let r)""",
    ),
    (
        "jump_arg_source_written_in_body",
        "",
        """var y: Str = "hello"
let z: Str = "zz"
let w: StrView = std.text.view(let z)
jp k(let p: StrView) {
    y = "bye"
    show(cap io, let p)
}
let c: bool = ge_i64(let 1, let 0)
if c { let v: StrView = std.text.view(let y)
       jump k(v) } else { jump k(w) }
show(cap io, let w)""",
    ),
]


# `NOT_CLEAN` probes `yan check` rejects with E402 where `yancore check` accepts, each with its
# extra functions: the model keeps them off T2's premise instead (#3808). `yan check` follows a
# value a call may store through a closure's by-reference capture into the captured variable.
YAN_ONLY = ["closure_stowed_through_ref_capture"]


def yan_only_check(d: Path, yan: str, yancore: str) -> int:
    """`yan check` reports E402, and only E402, on each `YAN_ONLY` probe, and `yancore check`
    accepts it (#3808)."""
    wrong = 0
    fns = {name: (f, body) for name, f, body in NOT_CLEAN}
    for name in YAN_ONLY:
        f = probe(d, name, fns[name][1], fns[name][0])
        for tool, cmd, out, mark, rc in [
            ("yan", yan, "stdout", "E402 ", 1),
            ("yancore", yancore, "stderr", "", 0),
        ]:
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            lines = getattr(p, out).splitlines()
            ok = all(ln.startswith(mark) for ln in lines) and bool(lines) == bool(mark)
            if p.returncode != rc or not ok:
                wrong += 1
                want = "E402" if mark else "no error"
                print(f"YAN_ONLY {f.name}: {tool} check expected {want}, got exit {p.returncode}")
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(YAN_ONLY) - wrong} yan-only probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Probes `yancore check` rejects with E414 where `yan check` accepts, each with its extra functions
# (#3833). `yan check` carries the argument such a store takes into the container at the caller,
# where the model's E402 follows no such carry, so the model keeps the strict rule: a `sink` view
# stored in an `inout` container, as the model reads a `sink` parameter as the function's own
# storage, and a closure that stores its `let` view in its `inout` list, as a call through a
# variable carries nothing in the model (`Rhs.inoutCarry`).
MODEL_STRICT = [
    (
        "sink_view_stored_in_inout_list",
        """fn add(inout xs: List[StrView], sink v: StrView) -> Unit {
    std.list.append[StrView](inout xs, sink v)
    ret ()
}
""",
        """let y: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let v: StrView = std.text.view(let y)
add(inout xs, sink v)
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
    (
        "closure_stores_let_view_in_inout_list",
        "",
        """let y: Str = "hello"
var xs: List[StrView] = std.list.new[StrView]()
let f: Fn(inout List[StrView], let StrView) -> Unit = fn [](
    inout ys: List[StrView],
    let v: StrView
) -> Unit {
    std.list.append[StrView](inout ys, sink v)
    ret ()
}
let v: StrView = std.text.view(let y)
f(inout xs, let v)
let u: StrView = xs[0]
show(cap io, let u)""",
    ),
]


def model_strict_check(d: Path, yan: str, yancore: str) -> int:
    """`yan check` accepts each `MODEL_STRICT` probe and `yancore check` reports E414 (#3833)."""
    wrong = 0
    for name, fns, body in MODEL_STRICT:
        f = probe(d, name, body, fns)
        for tool, cmd, rc, mark in [("yan", yan, 0, ""), ("yancore", yancore, 1, "error[E414]")]:
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            if p.returncode != rc or mark not in p.stdout + p.stderr:
                wrong += 1
                want = "E414" if mark else "no error"
                print(
                    f"MODEL_STRICT {f.name}: {tool} check expected {want}, got exit {p.returncode}"
                )
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(MODEL_STRICT) - wrong} model-strict probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Probes the Lean model still rejects where `yan` accepts, each with its pinned results. None now:
# a read before a loop body rebinds a name reads the outer binding (RFC 0191 D1, R1462), and a
# reassignment in every branch of an `if` or `match` ends what the block carried (#3900).
MODEL_LAGS: dict[str, Allow] = {}


def probe(d: Path, name: str, body: str, fns: str = "") -> Path:
    f = d / f"borrow_{name}.yir"
    main = "\n".join("    " + ln for ln in [*body.splitlines(), "ret ()"])
    extra = "\n" + fns if fns else ""
    f.write_text(
        f"module drt.{name}\n\n{BORROW_FNS}{extra}\nfn main(cap io: Io) -> Unit {{\n{main}\n}}\n"
    )
    return f


VIEW_FNS = """\
fn first(let v: View[i64]) -> i64 {
    let u: i64 = v[0]
    ret u
}

fn grow_read(let v: View[i64], inout ys: List[i64]) -> i64 {
    std.list.append[i64](inout ys, sink 2)
    let u: i64 = v[0]
    ret u
}

fn rest(let v: View[i64]) -> View[i64] from v {
    let lo: Option[i64] = Some { value: 1 }
    let hi: Option[i64] = None
    let w: View[i64] = std.slices.slice_clamped[i64](let v, let lo, let hi)
    ret w
}
"""

# Borrow probes with functions of their own: calls through a `Fn` parameter, each of which may store
# any `let` argument's borrow in an `inout` argument that may hold a view (`Rhs.inoutCarry`, #3134).
BORROW_WITH_FNS = [
    # A `let` parameter of a closure type may be named in `from`: a call through it borrows it
    # (#3906, #3909). Both checkers accept the use, and both reject a write of the source while the
    # result is in use.
    (
        "from_closure_param_accepted",
        False,
        """\
fn via(let f: Fn(let StrView) -> StrView, let s: StrView) -> StrView from f, s {
    let w: StrView = f(let s)
    ret w
}
""",
        """let a: Str = "ab"
let v: StrView = std.text.view(let a)
let f: Fn(let StrView) -> StrView = fn [](let x: StrView) -> StrView {
    ret x
}
let w: StrView = via(let f, let v)
show(cap io, let w)""",
    ),
    (
        "from_closure_param_source_written",
        True,
        """\
fn via(let f: Fn(let StrView) -> StrView, let s: StrView) -> StrView from f, s {
    let w: StrView = f(let s)
    ret w
}
""",
        """var a: Str = "ab"
let v: StrView = std.text.view(let a)
let f: Fn(let StrView) -> StrView = fn [](let x: StrView) -> StrView {
    ret x
}
let w: StrView = via(let f, let v)
a = "cd"
show(cap io, let w)""",
    ),
    # A `var` of a record type that holds a view, assigned from a call through a `Fn` parameter,
    # carries what the call's arguments hold, as a `let` of that type does (`Prog.mayCarry`).
    (
        "viavar_record_var_assigned_read_after_write",
        True,
        """\
fn hold_then_write(let h: Fn(let StrView) -> Held, cap io: Io) -> Unit {
    var t: Str = "ab"
    let z: Str = "zz"
    let a: StrView = std.text.view(let t)
    var o: Held = held(let z)
    o = h(let a)
    t = "cd"
    let q: Held = o
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let h: Fn(let StrView) -> Held = fn [](let a: StrView) -> Held {
    let r: Held = Held { value: a }
    ret r
}
hold_then_write(let h, cap io)""",
    ),
    # A value of a type that cannot carry a view borrows nothing from a call through a `Fn`
    # parameter, whatever it is passed (#3906).
    (
        "viavar_scalar_result_source_written",
        False,
        """\
fn count_then_write(let h: Fn(let Str) -> i64, cap io: Io) -> Unit {
    var t: Str = "ab"
    let r: i64 = h(let t)
    t = "cd"
    let q: i64 = r
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let h: Fn(let Str) -> i64 = fn [](let s: Str) -> i64 {
    let u: StrView = std.text.view(let s)
    let n: i64 = std.str_slices.char_count(let u)
    ret n
}
count_then_write(let h, cap io)""",
    ),
    (
        "viavar_inout_view_read_after_write",
        True,
        """\
fn relay_before(let f: Fn(inout StrView, let StrView) -> Unit, cap io: Io) -> Unit {
    var t: Str = "ab"
    let z: Str = "zz"
    let v: StrView = std.text.view(let t)
    var u: StrView = std.text.view(let z)
    f(inout u, let v)
    t = "cd"
    show(cap io, let u)
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let g: Fn(inout StrView, let StrView) -> Unit = fn [](
    inout a: StrView,
    let b: StrView
) -> Unit {
    a = b
    ret ()
}
relay_before(let g, cap io)""",
    ),
    (
        "viavar_inout_view_written_after_last_use",
        False,
        """\
fn relay_after(let f: Fn(inout StrView, let StrView) -> Unit, cap io: Io) -> Unit {
    var t: Str = "ab"
    let z: Str = "zz"
    let v: StrView = std.text.view(let t)
    var u: StrView = std.text.view(let z)
    f(inout u, let v)
    show(cap io, let u)
    t = "cd"
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let g: Fn(inout StrView, let StrView) -> Unit = fn [](
    inout a: StrView,
    let b: StrView
) -> Unit {
    a = b
    ret ()
}
relay_after(let g, cap io)""",
    ),
    # A `View[i64]` passed `let` to a function of the module, and one returned `from` such a
    # parameter (#3868 item 1): a use of the view at the call, and the result borrows what the
    # argument does. Both checkers reject a write of the source while the view or the result is in
    # use, also by an `inout` argument of the same call.
    (
        "view_param_let",
        False,
        VIEW_FNS,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
let v: View[i64] = std.list.view[i64](let xs)
let n: i64 = first(let v)
std.list.append[i64](inout xs, sink 1)
say(cap io, let n)""",
    ),
    (
        "view_param_source_written",
        True,
        VIEW_FNS,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
let v: View[i64] = std.list.view[i64](let xs)
std.list.append[i64](inout xs, sink 1)
let n: i64 = first(let v)
say(cap io, let n)""",
    ),
    (
        "view_param_source_inout",
        True,
        VIEW_FNS,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
let v: View[i64] = std.list.view[i64](let xs)
let n: i64 = grow_read(let v, inout xs)
say(cap io, let n)""",
    ),
    (
        "view_result_from_param",
        False,
        VIEW_FNS,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
std.list.append[i64](inout xs, sink 8)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = rest(let v)
let n: i64 = w[0]
std.list.append[i64](inout xs, sink 1)
say(cap io, let n)""",
    ),
    (
        "view_result_from_param_written",
        True,
        VIEW_FNS,
        """var xs: List[i64] = std.list.new[i64]()
std.list.append[i64](inout xs, sink 7)
std.list.append[i64](inout xs, sink 8)
let v: View[i64] = std.list.view[i64](let xs)
let w: View[i64] = rest(let v)
std.list.append[i64](inout xs, sink 1)
let n: i64 = w[0]
say(cap io, let n)""",
    ),
]


def borrow_programs(d: Path) -> list[tuple[Path, bool]]:
    return [(probe(d, name, body), bad) for name, bad, body in BORROW] + [
        (probe(d, name, body, fns), bad) for name, bad, fns, body in BORROW_WITH_FNS
    ]


def borrow_check(probes: list[tuple[Path, bool]], yan: str, yancore: str) -> int:
    """`yancore check` and `yan check` each report E402, and only E402, exactly on the probes
    that break the caller's borrow (#3044)."""
    wrong = 0
    for f, ok_bad in probes:
        for name, cmd, out, mark in [
            ("yancore", yancore, "stderr", "error[E402]"),
            ("yan", yan, "stdout", "E402 "),
        ]:
            lags = name == "yancore" and f.stem.removeprefix("borrow_") in MODEL_LAGS
            bad = ok_bad or lags
            p = subprocess.run([*shlex.split(cmd), "check", str(f)], capture_output=True, text=True)
            lines = getattr(p, out).splitlines()
            e402 = bool(lines) and all(ln.startswith(mark) for ln in lines)
            if e402 != bad or p.returncode != (1 if bad else 0):
                wrong += 1
                want = "E402" if bad else "no error"
                print(f"BORROW {f.name}: {name} check expected {want}, got exit {p.returncode}")
                print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{2 * len(probes) - wrong} borrow probe checks as expected, {wrong} not")
    return 1 if wrong else 0


# Accepted probes, each with its own functions, that meet T2's premise: a `var` view's name marks
# no variable of another function (`Prog.mv`, #3701 item 4); a view of an `inout` parameter of
# type `Str` borrows the caller's variable, whatever the function assigns it (#3049); a function
# passes a view parameter it got by copy on through `become` (`Stmt.noWriteK`, #3134), and so a
# `let` parameter of view type, alone or beside such a parameter (`Call.becLets`, #3134).
CLEAN = [
    (
        "viavar_view_written_after_last_use",
        """\
fn run_after(let f: Fn(let StrView) -> StrView, cap io: Io) -> Unit {
    var t: Str = "ab"
    let v: StrView = std.text.view(let t)
    let w: StrView = f(let v)
    show(cap io, let w)
    t = "cd"
    std.io.print(cap io, let t)
    ret ()
}
""",
        """let g: Fn(let StrView) -> StrView = fn [](let s: StrView) -> StrView {
    ret s
}
run_after(let g, cap io)""",
    ),
    (
        "loop_break_view_value",
        "",
        """var t: Str = "ab"
let v: StrView = std.text.view(let t)
loop 'l {
    break 'l v
}
t = "cd"
""",
    ),
    (
        "inout_from_after_assign",
        """\
fn fresh(inout t: Str) -> StrView from t {
    t = "fresh"
    let v: StrView = std.text.view(let t)
    ret v
}
""",
        """var t: Str = "hello"
let v: StrView = fresh(inout t)
show(cap io, let v)""",
    ),
    (
        "view_var_name_reused_inout",
        """\
fn bump(inout d: i64) -> Unit {
    d = add_checked_i64(let d, let 1)
    ret ()
}
""",
        """var t: Str = "ab"
var d: StrView = std.text.view(let t)
show(cap io, let d)
var n: i64 = 0
bump(inout n)""",
    ),
    (
        "inout_view_passed_through_become",
        """\
fn passb(inout a: StrView, inout b: StrView) -> Unit {
    a = b
    ret ()
}

fn relay(inout a: StrView, inout b: StrView) -> Unit {
    become passb(inout a, inout b)
}
""",
        """let y: Str = "hello"
let z: Str = "zz"
var a: StrView = std.text.view(let y)
var b: StrView = std.text.view(let z)
relay(inout a, inout b)
show(cap io, let a)""",
    ),
    (
        "let_view_passed_through_become",
        """\
fn second(inout t: StrView, let u: StrView) -> Unit {
    t = u
    ret ()
}

fn first(inout t: StrView, let u: StrView) -> Unit {
    become second(inout t, let u)
}
""",
        """let y: Str = "hello"
let z: Str = "zz"
var a: StrView = std.text.view(let y)
let b: StrView = std.text.view(let z)
first(inout a, let b)
show(cap io, let a)""",
    ),
    (
        "let_view_become_show",
        """\
fn tell(cap io: Io, let u: StrView) -> Unit {
    become show(cap io, let u)
}
""",
        """let z: Str = "zz"
let b: StrView = std.text.view(let z)
tell(cap io, let b)""",
    ),
]


def clean_check(d: Path, yancore: str) -> int:
    """Every probe that writes a source only after its view's last use meets T2's premise
    (`yancore clean`, `Module.clean`, #3074), and no probe that reads a copy of a view after its
    source is written does (#3133), nor one that moves a view's source while the view is in use
    (#3128). A loop body's views are covered: one it binds loses its entry at the back edge
    (#3035), and it re-points any other only where it keeps the source (#3701 item 2). A view
    re-pointed at a slice of itself keeps its source, or its lack of one (#3701 item 3), however
    often (#3701 item 6). A `var` view's name marks no variable of another function (#3701 item
    4). A `par` branch re-points a view only where the later branches keep its source (#3701 item
    2). A view copied and then re-pointed in a block, an `if` or `match` block or a loop body
    that runs once carries only the entry it copied (`Stmt.vsum`, #3134), as does a view copy, an
    arm binder or a view passed by copy (`Stmt.vmade`), and an `inout` parameter of type `StrView`
    is a view variable (`Fn.viewParam`, #3134). A `let` of a name bound in a block that has
    ended, a `par` branch that jumps out included, makes a variable of a new name (`renameBinds`,
    #3134). An assignment to a part of a record gives the whole the part's loan, which E402
    follows, so it copies nothing the strict rule must cover (#3562), and so does a closure passed
    on to a function of the module, whose captures E402 carries to the call's result and `inout`
    arguments (#3562). A view copied into a one-view tuple and taken apart by a `let`, or by a
    `match` arm whose pattern binds only the view item, keeps its entry; one read after its source
    is written does not meet the premise (#3806 item 2), also through a `Some` item of a tuple
    (#3806 item 8). A join point body that makes views of the
    variables it binds and keeps their sources to its end meets it; one that writes a source while
    such a view is in use does not (#3806 item 6). A view appended to a list, or an item read from
    one, is a copy E402 follows: a probe that writes its source after the list's last use meets the
    premise, and one that writes it while the list or the item is in use does not (#3162). A
    `match` arm binder of a tuple item that holds no view is no copy of the view for E402 (#3814)
    nor for the premise: the reader takes such an arm apart by a typed `let` (#3844). A join point
    body that
    writes the source of a view passed to it after its last read of the parameter passes E402
    (#3134) but does not meet the premise yet (#3846). A view a block copies and then re-points
    passes E402 (#3853), also where the block then reads the new view (#3856); in an `if` or
    `match` block, a `par` or a loop body it meets the premise (`Stmt.csum`, #3854), also where a
    later `par` branch re-points it past branches that cannot `jump` (#3928). A `break`
    that carries a view copies nothing: the model's loop has no value (`Sig.brk`), so it meets the
    premise (#3134). So does a view a call through a `Fn` parameter returns, whose result borrows
    its arguments and the closure, both of which E402 follows; one read after its source is
    written does not (#3134). A `View[i64]` passed `let` to a function, or returned `from` such
    a parameter, is a copy E402 follows (#3868 item 1)."""
    # E402 accepts these, and the premise does not yet cover them: the second because it does not
    # see that a branch returns (#3147), and the third and fourth (#3152, #3153).
    outside = {
        "write_old_source_before_repoint",
        "returning_branch_borrow_not_exported",
        "loop_body_shadow_not_fed_back",
        "breaking_path_copy_not_fed_back",
    }
    want = [
        (d / f"borrow_{name}.yir", 0)
        for name, bad, body in BORROW
        if not bad and name not in outside
    ]
    want += [(probe(d, name, body, fns), 1) for name, fns, body in NOT_CLEAN]
    want += [(probe(d, name, body, fns), 0) for name, fns, body in CLEAN]
    want.append((d / "borrow_copy_in_use.yir", 1))
    want.append((d / "borrow_sink_while_in_use.yir", 1))
    want.append((d / "borrow_arm_binder_read_after_write.yir", 1))
    want.append((d / "borrow_tuple_item_read_after_write.yir", 1))
    want.append((d / "borrow_tuple_unpacked_view_read_after_write.yir", 1))
    want.append((d / "borrow_option_of_view_in_use.yir", 1))
    want.append((d / "borrow_option_match_binder_read_after_write.yir", 1))
    want.append((d / "borrow_tuple_match_view_binder_read_after_write.yir", 1))
    want.append((d / "borrow_tuple_match_two_binders_read_after_write.yir", 1))
    want.append((d / "borrow_tuple_match_nested_some_read_after_write.yir", 1))
    want.append((d / "borrow_part_assign_in_use.yir", 1))
    want.append((d / "borrow_closure_kept_while_in_use.yir", 1))
    want.append((d / "borrow_closure_stowed_while_in_use.yir", 1))
    want.append((d / "borrow_if_copy_then_repoint_old_source_written.yir", 1))
    # A write to the old source of a view variable assigned anew afterwards (#3146).
    want.append((d / "borrow_write_old_source_before_repoint.yir", 1))
    # A borrow made in a branch that returns: the premise does not yet see the return (#3147).
    want.append((d / "borrow_returning_branch_borrow_not_exported.yir", 1))
    # A loop body that shadows a name read at its top: E402 accepts, the premise not yet (#3152).
    want.append((d / "borrow_loop_body_shadow_not_fed_back.yir", 1))
    # A copy made on a loop path that breaks out: E402 accepts, the premise not yet (#3153).
    want.append((d / "borrow_breaking_path_copy_not_fed_back.yir", 1))
    want.append((d / "borrow_par_copy_then_later_branch_repoint_old_source_written.yir", 1))
    want.append((d / "borrow_jp_body_view_source_written.yir", 1))
    want.append((d / "borrow_list_append_in_use.yir", 1))
    want.append((d / "borrow_list_item_in_use.yir", 1))
    want.append((d / "borrow_view_param_let.yir", 0))
    want.append((d / "borrow_view_result_from_param.yir", 0))
    wrong = 0
    for f, rc in want:
        p = subprocess.run([*shlex.split(yancore), "clean", str(f)], capture_output=True, text=True)
        if p.returncode != rc:
            wrong += 1
            print(f"CLEAN {f.name}: expected `yancore clean` exit {rc}, got {p.returncode}")
            print(f"  {(p.stdout + p.stderr).strip()[:300]}")
    print(f"{len(want) - wrong} probes meet or miss T2's premise as expected, {wrong} not")
    return 1 if wrong else 0


@dataclass(frozen=True)
class Premise:
    """Where one accepted conformance program stands against T2 (#4336): `group` 1 meets its
    premise (`yancore clean` exits 0), 2 is outside the model (exit 2, or no Yan Core view), 3
    breaks it (exit 1); `typed` says `yancore check` accepts it too, so `t2_typed` applies."""

    group: int
    reason: str = ""
    typed: bool = False


def premise_allowed() -> dict[str, str]:
    """Accepted programs known to break T2's premise, each with its issue."""
    with PREMISE_ALLOW.open("rb") as fh:
        entries = tomllib.load(fh).get("allow", [])
    for e in entries:
        if not re.fullmatch(r"#\d+", e.get("issue", "")):
            sys.exit(f'{PREMISE_ALLOW.name}: entry {e.get("program")} needs issue = "#N"')
    bad = expiry.errors(entries, PREMISE_ALLOW.name, "program")
    if bad:
        sys.exit("\n".join(bad))
    return {e["program"]: e["issue"] for e in entries}


def tool(cmd: str, args: list[str], ok: tuple[int, ...]) -> subprocess.CompletedProcess[str]:
    """Run `cmd args`; any exit status outside `ok`, a crash or a timeout raises (practice 13)."""
    p = subprocess.run(
        [*shlex.split(cmd), *args],
        capture_output=True,
        text=True,
        timeout=120,
        stdin=subprocess.DEVNULL,
    )
    if p.returncode not in ok:
        raise RuntimeError(
            f"`{cmd} {' '.join(args)}` exited {p.returncode}: {p.stderr.strip()[:300]}"
        )
    return p


def premise_of(f: Path, d: Path, yan: str, yancore: str) -> Premise | None:
    """The group of `f`, or None when `yan check` rejects it. The model reads a `.yir` program
    as it stands and a surface one as its Yan Core view (`yan view --as yir`)."""
    if tool(yan, ["check", str(f)], (0, 1)).returncode == 1:
        return None
    core = f
    if f.suffix != ".yir":
        v = tool(yan, ["view", "--as", "yir", str(f)], (0, 1))
        if v.returncode == 1:
            return Premise(2, "no Yan Core view: " + v.stderr.strip()[:200])
        core = d / (f.relative_to(ROOT).as_posix().replace("/", "__") + ".yir")
        core.write_text(v.stdout)
    p = tool(yancore, ["clean", str(core)], (0, 1, 2))
    reason = p.stderr.strip()[:200]
    if p.returncode == 0:
        return Premise(1, typed=tool(yancore, ["check", str(core)], (0, 1)).returncode == 0)
    return Premise(3 if p.returncode == 1 else 2, reason)


def premise_check(d: Path, yan: str, yancore: str) -> int:
    """Sort every conformance `pass` and `run` program `yan check` accepts by T2's premise (#4336):
    it meets it, it is outside the model, or it breaks it. A program that breaks it must be listed
    in `formal/premise_allow.toml` with its issue; one that is not, or an entry that no longer
    breaks it, fails the run."""
    files = [c.path for c in conform.discover(ROOT / "conformance") if c.kind in ("pass", "run")]
    allow = premise_allowed()

    def one(f: Path) -> Premise | None | str:
        try:
            return premise_of(f, d, yan, yancore)
        except (RuntimeError, subprocess.TimeoutExpired) as e:
            return str(e)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        got = dict(zip(files, pool.map(one, files), strict=True))
    errors = {f: r for f, r in got.items() if isinstance(r, str)}
    done = {f.relative_to(ROOT).as_posix(): r for f, r in got.items() if isinstance(r, Premise)}
    groups = {g: [p for p, r in done.items() if r.group == g] for g in (1, 2, 3)}
    new = [p for p in groups[3] if p not in allow]
    stale = sorted(p for p in allow if p not in groups[3])
    for f, e in errors.items():
        print(f"PREMISE ERROR {f.relative_to(ROOT)}: {e}")
    for p in groups[3]:
        tag = f"KNOWN ({allow[p]})" if p in allow else f"NEW, not in {PREMISE_ALLOW.name}"
        print(f"PREMISE BROKEN {p}: {tag}: {done[p].reason}")
    for p in stale:
        print(
            f"PREMISE STALE {p}: listed in {PREMISE_ALLOW.name} ({allow[p]}) but no longer"
            " breaks T2's premise or is no longer an accepted case"
        )
    typed = sum(done[p].typed for p in groups[1])
    rejected = sum(r is None for r in got.values())
    print(
        f"{len(done)} accepted conformance programs: {len(groups[1])} meet T2's premise"
        f" ({typed} of them pass `yancore check` too), {len(groups[2])} outside the model,"
        f" {len(groups[3])} break it ({len(new)} new); {rejected} rejected by `yan check`,"
        f" {len(errors)} errors"
    )
    return 1 if errors or new or stale else 0


SMALL = [0, 1, 2, 3, -1, -2, 5, 7, 10, -7, 100]
LARGE = [2**31, 2**62, -(2**62), 2**63 - 1, -(2**63), 3037000500]
OPS = ["add_checked_i64", "sub_checked_i64", "mul_checked_i64", "floordiv_i64", "mod_i64"]

EMIT = """\
fn emit(cap io: Io, let x: i64) -> Unit {
    var y: i64 = mod_i64(let x, let 1000003)
    loop 'd {
        let z: bool = eq_i64(let y, let 0)
        if z { break 'd }
        let g: i64 = mod_i64(let y, let 10)
        match g {
            0 => { std.io.print(cap io, let "0") }
            1 => { std.io.print(cap io, let "1") }
            2 => { std.io.print(cap io, let "2") }
            3 => { std.io.print(cap io, let "3") }
            4 => { std.io.print(cap io, let "4") }
            5 => { std.io.print(cap io, let "5") }
            6 => { std.io.print(cap io, let "6") }
            7 => { std.io.print(cap io, let "7") }
            8 => { std.io.print(cap io, let "8") }
            _ => { std.io.print(cap io, let "9") }
        }
        y = floordiv_i64(let y, let 10)
    }
    std.io.print(cap io, let ".")
    ret ()
}
"""

VIEWS = """\
fn pick(let s: StrView, let u: StrView, let b: bool) -> StrView from s, u {
    if b { ret s }
    ret u
}

fn whole(let t: Str) -> StrView from t {
    let v: StrView = std.text.view(let t)
    ret v
}

fn look(cap io: Io, let s: StrView, let a: i64) -> i64 {
    var z: i64 = a
    let t: Str = "zz"
    let k: StrView = std.text.view(let t)
    z = add_checked_i64(let z, let 1)
    emit(cap io, let z)
    let n: i64 = std.str_slices.char_count(let s)
    let b: bool = lt_i64(let a, let n)
    let u: StrView = pick(let s, let k, let b)
    let o: Str = std.text.of_view(let u)
    std.io.print(cap io, let o)
    ret n
}
"""

CUT = """\
fn cut(let s: StrView, let a: i64, let b: i64) -> StrView from s {
    let lo: Option[i64] = Some { value: a }
    let hi: Option[i64] = Some { value: b }
    let r: StrView = std.str_slices.slice_clamped(let s, let lo, let hi)
    ret r
}
"""

WORDS = ["", "a", "abcdef", "héllo", "naïve café", "日本語"]


class Gen:
    """Random well-typed Yan Core-K programs over i64, a sum, a failure record and `inout`."""

    def __init__(self, rng: random.Random, ensures: bool = False) -> None:
        self.rng = rng
        self.ensures = ensures
        self.n = 0
        self.fns: list[str] = []
        self.rec: list[str] = []
        # a module without contract clauses has no E602 (R940)
        self.contracts = rng.random() < 0.75

    def fresh(self, p: str) -> str:
        self.n += 1
        return f"{p}{self.n}"

    def lit(self) -> str:
        return str(self.rng.choice(LARGE if self.rng.random() < 0.08 else SMALL))

    def atom(self, ints: list[str]) -> str:
        if ints and self.rng.random() < 0.7:
            return self.rng.choice(ints)
        return self.lit()

    def op(self, ints: list[str]) -> str:
        o = self.rng.choice(OPS)
        return f"{o}(let {self.atom(ints)}, let {self.atom(ints)})"

    def div(self, ind: str, ints: list[str]) -> list[str]:
        """`int / int` (R1395): a zero divisor gives +inf, -inf or NaN. Three tests tell finite,
        +inf, -inf and NaN apart: NaN is not equal to itself, a finite value times 0 is."""
        f, n, z, e, s = (self.fresh(p) for p in ("f", "n", "z", "e", "s"))
        b = "0" if self.rng.random() < 0.4 else self.atom(ints)
        out = [f"{ind}let {f}: f64 = div_i64(let {self.atom(ints)}, let {b})"]
        for c, rhs in (
            (n, f"eq_f64(let {f}, let {f})"),
            (z, f"mul_f64(let {f}, let 0.0)"),
            (e, f"eq_f64(let {z}, let {z})"),
            (s, f"lt_f64(let {f}, let 0.0)"),
        ):
            ty = "f64" if c == z else "bool"
            out.append(f"{ind}let {c}: {ty} = {rhs}")
            if ty == "bool":
                out += [f"{ind}if {c} {{", self.mark(ind + "    "), f"{ind}}}"]
        return out

    def mark(self, ind: str) -> str:
        return f'{ind}std.io.print(cap io, let "{self.fresh("m")}")'

    def block(
        self, ind: str, ints: list[str], vs: list[str], depth: int, can_fail: bool, n: int
    ) -> list[str]:
        out: list[str] = []
        ints = list(ints)
        for _ in range(n):
            out += self.stmt(ind, ints, vs, depth, can_fail)
        return out

    def stmt(
        self, ind: str, ints: list[str], vs: list[str], depth: int, can_fail: bool
    ) -> list[str]:
        r = self.rng
        k = r.choice(
            [
                "let",
                "let",
                "assign",
                "if",
                "match",
                "intmatch",
                "loop",
                "call",
                "fail",
                "par",
                "jp",
                "emit",
                "assert",
                "view",
                "div",
            ]
        )
        sub = ind + "    "
        if depth <= 0 and k in ("if", "match", "intmatch", "loop", "par", "jp"):
            k = "let"
        if k == "div":
            return self.div(ind, ints)
        if k == "let":
            x, e = self.fresh("x"), self.op(ints)
            ints.append(x)
            return [f"{ind}let {x}: i64 = {e}"]
        if k == "assign" and vs:
            return [f"{ind}{r.choice(vs)} = {self.op(ints)}"]
        if k == "if":
            c = self.fresh("c")
            a, b = self.atom(ints), self.atom(ints)
            cmp = r.choice(["lt_i64", "eq_i64", "ge_i64"])
            return (
                [f"{ind}let {c}: bool = {cmp}(let {a}, let {b})", f"{ind}if {c} {{", self.mark(sub)]
                + self.block(sub, ints, vs, depth - 1, can_fail, r.randint(0, 2))
                + [f"{ind}}} else {{", self.mark(sub)]
                + self.block(sub, ints, vs, depth - 1, can_fail, r.randint(0, 2))
                + [f"{ind}}}"]
            )
        if k == "match":
            s = self.fresh("s")
            ctor = r.choice(
                [
                    f"A {{ x: {self.atom(ints)} }}",
                    f"B {{ x: {self.atom(ints)}, y: {self.atom(ints)} }}",
                    "C",
                ]
            )
            p, q, w = self.fresh("p"), self.fresh("q"), self.fresh("w")
            return (
                [
                    f"{ind}let {s}: Sh = {ctor}",
                    f"{ind}match {s} {{",
                    f"{sub}A {{ x: {p} }} => {{",
                    self.mark(sub + "    "),
                ]
                + self.block(sub + "    ", [*ints, p], vs, depth - 1, can_fail, 1)
                + [f"{sub}}}", f"{sub}B {{ x: {q}, y: {w} }} => {{", self.mark(sub + "    ")]
                + self.block(sub + "    ", [*ints, q, w], vs, depth - 1, can_fail, 1)
                + [f"{sub}}}", f"{sub}C => {{", self.mark(sub + "    "), f"{sub}}}", f"{ind}}}"]
            )
        if k == "intmatch" and ints:
            v = r.choice(ints)
            return (
                [
                    f"{ind}match {v} {{",
                    f"{sub}0 => {{",
                    self.mark(sub + "    "),
                    f"{sub}}}",
                    f"{sub}1 => {{",
                    self.mark(sub + "    "),
                    f"{sub}}}",
                    f"{sub}_ => {{",
                    self.mark(sub + "    "),
                ]
                + self.block(sub + "    ", ints, vs, depth - 1, can_fail, 1)
                + [f"{sub}}}", f"{ind}}}"]
            )
        if k == "loop":
            i, c, lab = self.fresh("i"), self.fresh("c"), self.fresh("l")
            return (
                [
                    f"{ind}var {i}: i64 = 0",
                    f"{ind}loop '{lab} {{",
                    f"{sub}let {c}: bool = ge_i64(let {i}, let {r.randint(0, 4)})",
                    f"{sub}if {c} {{ break '{lab} }}",
                    self.mark(sub),
                ]
                + self.block(sub, [*ints, i], vs, depth - 1, can_fail, r.randint(1, 2))
                + [f"{sub}{i} = add_checked_i64(let {i}, let 1)", f"{ind}}}"]
            )
        if k == "call" and self.fns and vs:
            f = r.choice(self.fns)
            v = r.choice(vs)
            arg = self.atom([x for x in ints if x != v])
            if can_fail and r.random() < 0.5:
                x = self.fresh("x")
                ints.append(x)
                return [f"{ind}let {x}: i64 = {f}(cap io, let {arg}, inout {v})?"]
            t, ok, e = self.fresh("t"), self.fresh("o"), self.fresh("e")
            return [
                f"{ind}let {t}: Result[i64, Bad] = try {f}(cap io, let {arg}, inout {v})",
                f"{ind}match {t} {{",
                f"{sub}Ok {{ value: {ok} }} => {{ emit(cap io, let {ok}) }}",
                f"{sub}Err {{ error: {e} }} => {{",
                f"{sub}    let {e}c: i64 = {e}.code",
                f"{sub}    emit(cap io, let {e}c)",
                f"{sub}}}",
                f"{ind}}}",
                f"{ind}emit(cap io, let {v})",
            ]
        if k == "fail" and can_fail:
            c, e = self.fresh("c"), self.fresh("e")
            return [
                f"{ind}let {c}: bool = lt_i64(let {self.atom(ints)}, let {self.atom(ints)})",
                f"{ind}if {c} {{",
                f"{sub}let {e}: Bad = Bad {{ code: {self.atom(ints)} }}",
                f"{sub}fail {e}",
                f"{ind}}}",
            ]
        if k == "par":
            a, b = self.fresh("x"), self.fresh("x")
            lines = [
                f"{ind}par {{",
                f"{sub}{{ let {a}: i64 = {self.op(ints)} }}",
                f"{sub}{{ let {b}: i64 = {self.op(ints)} }}",
                f"{ind}}}",
            ]
            ints += [a, b]
            return lines
        if k == "jp" and vs:
            j, rr, c = self.fresh("k"), self.fresh("r"), self.fresh("c")
            w = r.choice(vs)
            return [
                f"{ind}jp {j}(let {rr}: i64) {{",
                f"{sub}{w} = {rr}",
                self.mark(sub),
                f"{ind}}}",
                f"{ind}let {c}: bool = lt_i64(let {self.atom(ints)}, let {self.atom(ints)})",
                f"{ind}if {c} {{ jump {j}({self.atom(ints)}) }} else {{"
                f" jump {j}({self.atom(ints)}) }}",
            ]
        if k == "assert" and r.random() < 0.3:
            return [f"{ind}assert le_i64(let {self.atom(ints)}, let {self.atom(ints)})"]
        if k == "view":
            if r.random() < 0.4:
                return self.holder(ind, ints, vs, depth, can_fail)
            return self.view(ind, ints, vs, depth, can_fail)
        if k == "emit" and ints:
            return [f"{ind}emit(cap io, let {r.choice(ints)})"]
        x, e = self.fresh("x"), self.atom(ints)
        ints.append(x)
        return [f"{ind}let {x}: i64 = {e}"]

    def view(
        self, ind: str, ints: list[str], vs: list[str], depth: int, can_fail: bool
    ) -> list[str]:
        """A `Str`, views of it made, sliced, chosen and passed back through `from` (4.5), and
        the chosen view's chars and their count. Other statements may run between making the
        views and reading them, so the reference semantics reads them through its view table
        after the store has changed (#3026). A view may be passed to `look`, which reads it
        after statements of its own and passes it on, through the entry the call records
        (#3031). A view `whole`, `cut` or `pick` returns `from` a parameter is read after
        other statements too, through the entry the call hands back (#3032). Half the time
        the source is written after the views' last use, which the caller's borrow allows
        (#3028)."""
        r = self.rng
        t, v, w, c, u = (self.fresh(p) for p in "tvwcu")
        n, o, k = self.fresh("n"), self.fresh("o"), self.fresh("n")
        word = r.choice(WORDS)
        make = r.choice(["whole(let {t})", "std.text.view(let {t})"]).format(t=t)
        # half the time the source is a `var` written after the views' last use, which the
        # caller's borrow allows (4.5): a view borrows its source until its last use
        rewrite = r.random() < 0.5
        kw = "var" if rewrite else "let"
        lines = [f'{ind}{kw} {t}: Str = "{word}"', f"{ind}let {v}: StrView = {make}"]
        if r.random() < 0.7:
            lo, hi = r.randint(-8, 8), r.randint(-8, 8)
            if r.random() < 0.5:
                lines.append(f"{ind}let {w}: StrView = cut(let {v}, let {lo}, let {hi})")
            else:
                b = self.fresh("b")
                lines += [
                    f"{ind}let {b}: Option[i64] = Some {{ value: {lo} }}",
                    f"{ind}let {w}: StrView ="
                    f" std.str_slices.slice_clamped(let {v}, let {b}, let None)",
                ]
        else:
            lines.append(f"{ind}let {w}: StrView = {v}")
        if depth > 0 and r.random() < 0.6:
            lines += self.block(ind, ints, vs, depth - 1, can_fail, r.randint(1, 3))
            lines.append(f"{ind}let {k}: i64 = std.str_slices.char_count(let {w})")
            ints.append(k)
            q = self.fresh("o")
            lines += [
                f"{ind}let {q}: Str = std.text.of_view(let {v})",
                f"{ind}std.io.print(cap io, let {q})",
            ]
        if r.random() < 0.5:
            m = self.fresh("n")
            lines.append(
                f"{ind}let {m}: i64 = look(cap io, let {r.choice([v, w])}, let {self.atom(ints)})"
            )
            ints.append(m)
        lines += [
            f"{ind}let {c}: bool = lt_i64(let {self.atom(ints)}, let {self.atom(ints)})",
            f"{ind}let {u}: StrView = pick(let {v}, let {w}, let {c})",
        ]
        if depth > 0 and r.random() < 0.5:
            lines += self.block(ind, ints, vs, depth - 1, can_fail, r.randint(1, 2))
        lines += [
            f"{ind}let {n}: i64 = std.str_slices.char_count(let {u})",
            f"{ind}let {o}: Str = std.text.of_view(let {u})",
            f"{ind}std.io.print(cap io, let {o})",
        ]
        if rewrite:
            lines += [
                f'{ind}{t} = "{r.choice(WORDS)}"',
                f"{ind}std.io.print(cap io, let {t})",
            ]
        ints.append(n)
        return lines

    def holder(
        self, ind: str, ints: list[str], vs: list[str], depth: int, can_fail: bool
    ) -> list[str]:
        """A view of a `Str` put in a tuple, an `Option` or a record, assigned to a field of a
        record, or appended to a `List[StrView]` or, in a record, to a `List[Held]`, and read back
        out by a pattern, a `match`, a field or an item read (RFC 0191 D4, RFC 0174 D6): the holder
        carries the view's loan, so writing the source while the holder is still to be read is
        E402 on both sides, and writing it after the last read is allowed (#3562)."""
        r = self.rng
        t, v, h, u, o = (self.fresh(p) for p in "tvhuo")
        word = r.choice(WORDS)
        make = r.choice(["whole(let {t})", "std.text.view(let {t})"]).format(t=t)
        rewrite = r.random() < 0.5
        early = rewrite and r.random() < 0.1
        kw = "var" if rewrite else "let"
        lines = [f'{ind}{kw} {t}: Str = "{word}"', f"{ind}let {v}: StrView = {make}"]
        kind = r.choice(["tuple", "option", "record", "field", "part", "list", "heldlist"])
        if kind == "list":
            # a list carries what is appended to it, and an item read from it the list's (#3162)
            lines += [
                f"{ind}var {h}: List[StrView] = std.list.new[StrView]()",
                f"{ind}std.list.append[StrView](inout {h}, sink {v})",
            ]
        elif kind == "heldlist":
            # a list of records holding views carries them, though its type names no view
            g = self.fresh("g")
            lines += [
                f"{ind}let {g}: Held = Held {{ value: {v} }}",
                f"{ind}var {h}: List[Held] = std.list.new[Held]()",
                f"{ind}std.list.append[Held](inout {h}, sink {g})",
            ]
        elif kind == "tuple":
            lines.append(f"{ind}let {h}: Tuple(StrView, i64) = ({v}, {self.atom(ints)})")
        elif kind == "option":
            lines.append(f"{ind}let {h}: Option[StrView] = Some {{ value: {v} }}")
        elif kind == "part":
            # the whole takes the part's borrows beside its own (RFC 0174 D6, #3562)
            c, w = self.fresh("c"), self.fresh("w")
            lines += [
                f'{ind}let {c}: Str = "{r.choice(WORDS)}"',
                f"{ind}let {w}: StrView = std.text.view(let {c})",
                f"{ind}var {h}: Held = Held {{ value: {w} }}",
                f"{ind}{h}.value = {v}",
            ]
        else:
            lines.append(f"{ind}let {h}: Held = Held {{ value: {v} }}")
        if depth > 0 and r.random() < 0.6:
            lines += self.block(ind, ints, vs, depth - 1, can_fail, r.randint(1, 3))
        if early:
            lines.append(f'{ind}{t} = "{r.choice(WORDS)}"')
        show = [
            f"let {o}: Str = std.text.of_view(let {u})",
            f"std.io.print(cap io, let {o})",
        ]
        if kind == "option":
            lines += [
                f"{ind}match {h} {{",
                f"{ind}    Some {{ value: {u} }} => {{",
                *(f"{ind}        {x}" for x in show),
                f"{ind}    }}",
                f"{ind}    None => {{ }}",
                f"{ind}}}",
            ]
        else:
            if kind == "list":
                k = self.fresh("k")
                lines += [
                    f"{ind}let {k}: i64 = std.list.len[StrView](let {h})",
                    f"{ind}emit(cap io, let {k})",
                    f"{ind}let {u}: StrView = {h}[0]",
                ]
            elif kind == "heldlist":
                g = self.fresh("g")
                lines.append(f"{ind}let {g}: Held = {h}[0]")
                if r.random() < 0.5:
                    lines.append(f"{ind}let Held {{ value: {u} }}: Held = {g}")
                else:
                    lines.append(f"{ind}let {u}: StrView = {g}.value")
            elif kind == "tuple":
                k = self.fresh("k")
                lines.append(f"{ind}let ({u}, {k}): Tuple(StrView, i64) = {h}")
            elif kind == "record" or kind == "part" and r.random() < 0.5:
                lines.append(f"{ind}let Held {{ value: {u} }}: Held = {h}")
            else:
                lines.append(f"{ind}let {u}: StrView = {h}.value")
            lines += [f"{ind}{x}" for x in show]
        if rewrite and not early:
            lines += [
                f'{ind}{t} = "{r.choice(WORDS)}"',
                f"{ind}std.io.print(cap io, let {t})",
            ]
        return lines

    def function(self, name: str) -> list[str]:
        w = self.fresh("w")
        body = [f"    var {w}: i64 = a", "    acc = add_checked_i64(let acc, let 1)"]
        body += self.block("    ", ["a", "acc", w], [w, "acc"], 2, True, self.rng.randint(2, 6))
        body.append(f"    ret {self.rng.choice(['a', 'acc', w])}")
        self.fns.append(name)
        clauses = []
        if self.contracts and self.rng.random() < 0.5:
            clauses.append(f"    requires {self.cmp()}(let a, let {self.lit()})")
        if self.contracts and self.ensures and self.rng.random() < 0.5:
            clauses.append(f"    ensures {self.cmp()}(let out, let {self.lit()})")
        return [
            f"fn {name}(cap io: Io, let a: i64, inout acc: i64) -> i64 fail Bad",
            *clauses,
            "{",
            *body,
            "}",
            "",
        ]

    def cmp(self) -> str:
        return self.rng.choice(["lt_i64", "le_i64", "eq_i64", "ge_i64", "gt_i64"])

    def recursive(self, name: str, callee: str) -> list[str]:
        """A function that recurses on `n - 1` through `callee` (itself, or its mutual partner).

        With contracts it usually carries `decreases n`; leaving it out is an E602 on both sides.
        """
        r = self.rng
        clauses = []
        if self.contracts:
            clauses.append("    requires ge_i64(let n, let 0)")
            if self.ensures and r.random() < 0.5:
                clauses.append(
                    f"    ensures {r.choice(['lt_i64', 'ge_i64'])}(let out, let {r.randint(0, 20)})"
                )
            if r.random() < 0.8:
                clauses.append("    decreases n")
        self.rec.append(name)
        return [
            f"fn {name}(cap io: Io, let n: i64) -> i64",
            *clauses,
            "{",
            "    let z: bool = le_i64(let n, let 0)",
            "    if z {",
            self.mark("        "),
            "        ret 0",
            "    }",
            self.mark("    "),
            "    let m: i64 = sub_checked_i64(let n, let 1)",
            f"    let r: i64 = {callee}(cap io, let m)",
            "    let s: i64 = add_checked_i64(let r, let n)",
            "    ret s",
            "}",
            "",
        ]

    def program(self, name: str) -> str:
        lines = [
            f"module drt.{name}",
            "",
            "sum Sh { A { x: i64 }, B { x: i64, y: i64 }, C }",
            "",
            "record Bad { code: i64 }",
            "",
            "record Held { value: StrView }",
            "",
            EMIT,
            VIEWS,
            CUT,
        ]
        for i in range(self.rng.randint(1, 4)):
            lines += self.function(f"f{i}")
        k = self.rng.choice(["self", "mutual", "none"])
        if k == "self":
            lines += self.recursive("r0", "r0")
        elif k == "mutual":
            lines += self.recursive("r0", "r1") + self.recursive("r1", "r0")
        v = self.fresh("v")
        body = [f"    var {v}: i64 = {self.lit()}"]
        for _ in range(self.rng.randint(1, 3)):
            body += self.view("    ", [v], [v], 2, False)
        for f in self.rec:
            body.append(
                f"    let q_{f}: i64 = {f}(cap io, let {self.rng.choice([-1, 0, 1, 2, 5, 8])})"
            )
            body.append(f"    emit(cap io, let q_{f})")
        body += self.block("    ", [v], [v], 3, False, self.rng.randint(3, 8))
        body += [f"    emit(cap io, let {v})", "    ret ()"]
        lines += ["fn main(cap io: Io) -> Unit {", *body, "}", ""]
        return "\n".join(lines)


def typecheck(files: list[Path], yancore: str) -> int:
    """Run the T1 checker; every generated program is meant to be well typed."""
    counts = {0: 0, 1: 0, 2: 0}
    for f in files:
        p = subprocess.run([*shlex.split(yancore), "check", str(f)], capture_output=True, text=True)
        counts[p.returncode] = counts.get(p.returncode, 0) + 1
        if p.returncode == 1:
            print(f"{f.name}: {p.stderr.strip()}")
    print(f"{counts[0]} well typed, {counts[1]} ill-typed, {counts[2]} not parsed")
    return 0


def coverage(files: list[Path], yancore: str) -> None:
    """Report how many well-typed programs meet T2's premise (`yancore clean`, `Module.clean`), so
    T2's coverage of the generated programs is measured (#3035). A program `yancore check` rejects
    is outside T2 whatever the premise says, so it is counted apart."""
    typed = clean = 0
    for f in files:
        if (
            subprocess.run([*shlex.split(yancore), "check", str(f)], capture_output=True).returncode
            != 0
        ):
            continue
        typed += 1
        p = subprocess.run([*shlex.split(yancore), "clean", str(f)], capture_output=True, text=True)
        if p.returncode == 0:
            clean += 1
        else:
            print(f"{f.name}: {(p.stdout + p.stderr).strip()[:200]}")
    print(
        f"{clean} of {typed} well-typed programs meet T2's premise; {len(files) - typed} ill-typed"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("mode", choices=["cases", "gen"])
    ap.add_argument("--yan", default=YAN)
    ap.add_argument("--yancore", default=YANCORE)
    ap.add_argument("--count", type=int, default=200)
    ap.add_argument("--seed", type=int, default=0)
    ap.add_argument("--keep", type=Path)
    ap.add_argument(
        "--ensures",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="emit `ensures` clauses",
    )
    ap.add_argument("--typecheck", action="store_true", help="run only the T1 checker")
    a = ap.parse_args()
    if a.mode == "cases":
        files = sorted((ROOT / "conformance/yir/run").glob("*.yir"))
        if a.typecheck:
            return typecheck(files, a.yancore)
        rc = compare(files, a.yan, a.yancore, a.keep, allowed())
        with tempfile.TemporaryDirectory() as d:
            probes = borrow_programs(Path(d))
            lags = {Path(d) / f"borrow_{n}.yir": e for n, e in MODEL_LAGS.items()}
            rc |= compare([f for f, _ in probes], a.yan, a.yancore, a.keep, lags)
            rc |= borrow_check(probes, a.yan, a.yancore)
            rc |= scope_check(Path(d), a.yan, a.yancore)
            rc |= mutable_check(Path(d), a.yan, a.yancore)
            rc |= outlive_check(Path(d), a.yan, a.yancore)
            rc |= yan_only_check(Path(d), a.yan, a.yancore)
            rc |= model_strict_check(Path(d), a.yan, a.yancore)
            rc |= clean_check(Path(d), a.yancore)
            rc |= premise_check(Path(d), a.yan, a.yancore)
        return rc
    with tempfile.TemporaryDirectory() as d:
        files = []
        for i in range(a.count):
            p = Path(d) / f"g{a.seed}_{i}.yir"
            rng = random.Random(a.seed * 1_000_003 + i)
            p.write_text(Gen(rng, a.ensures).program(f"g{i}"))
            files.append(p)
        if a.typecheck:
            return typecheck(files, a.yancore)
        rc = compare(files, a.yan, a.yancore, a.keep)
        coverage(files, a.yancore)
        return rc


if __name__ == "__main__":
    sys.exit(main())
