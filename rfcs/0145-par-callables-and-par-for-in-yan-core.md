# 0145: `par` callables and `par for` in Yan Core

- Status: accepted
- Research: #2344 (gaps found while implementing RFC 0135 D4); prior art below
- Rows: R1291 (D1), R1292 (D2), R1574 (D3); D4 pending

## Summary

Two rules of the spec have no representation in Yan Core, so the checker that enforces 6.4 never
sees them. R436 lets a function type carry `par` and limits what a closure passed to such a
parameter may capture, but Core's `FnType` has no `par`, and nothing checks the closure: a closure
that captures a `Cell` or uses a `@thread_affine` library capability passes to `run(f: par () ->
bool)` and checks clean (#2344 item 2). Spec 3 says `par for` "has no Yan Core form" and lowers to
a call on the bound `sched` handler (9.1), but elaboration lowers it to a sequential loop in the
enclosing function, so its body is never treated as a task: reading a `Cell` from a `par for` body
checks clean although 6.4 and 9.3 require E417, and taking `inout` access to an outer `var`, which
9.3 forbids, is not checked either (#2344 item 1). This RFC adds `par` to Core function types,
checks R436 at the parameter, and lowers `par for` as the spec already says: a call on the `sched`
handler whose body is a `par` closure. One check, the R436 one, then covers both items and the 9.3
`inout` rule.

## Prior art

- Swift SE-0302 (`Sendable` and `@Sendable` closures, Swift 5.5): `@Sendable` is part of a function
  type; a closure of that type may capture only `Sendable` values and no mutable variable by
  reference, and the check runs where the closure is formed or converted. Task-group and
  `withTaskGroup` bodies are `@Sendable` closures, so the parallel loop and the callback share one
  rule. This is R436 with Yan's names.
- Rayon (`ParallelIterator::map`, `for_each`): the parallel loop body is a closure bounded `Fn +
  Sync + Send`, and items are `Send`; the loop is a library call, not syntax in the IR.
- MLIR `scf.parallel` keeps a parallel loop as an IR construct for analysis and vectorization. It
  was weighed for D3 (option b) and not chosen; see there.

## Decisions

### D1: `par` in Yan Core function types

Recommended: `FnType ::= ["par"] "Fn(" ... ")" "->" Type ["uses" CapSet] ["fail" Type]`. Elaboration
lowers the surface `par` prefix (R436, 13 grammar) to it. `par Fn(...)` is assignable where `Fn(...)`
of the same shape is expected; `Fn(...)` is not assignable where `par Fn(...)` is expected. The
prefix is part of the type's identity and hash (3.6). It has no run-time representation: both
backends treat a `par Fn` as an `Fn`.

Options weighed: (a) keep `par` in the surface only and check R436 in elaboration, which needs a
second account of captures and auto traits beside the checker's (practice 12, R1040 "one
computation"); (b) Core `par`, chosen, so the checker that already computes a closure's auto traits
from its captures (6.4) applies them at the one place the rule names.

- Decision: accepted as recommended, 2026-11-30 (Antonio's standing decision rule, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1291

### D2: the R436 check at a `par` parameter

Recommended: an argument passed to a `par Fn` parameter MUST be Sync by 6.4's closure rule: its
captures by type, a by-reference `var` capture making it neither Send nor Sync, and a capture of
an exclusive capability making it not Sync. Otherwise E417, at the argument, naming the capture.
A closure that captures Sync but non-Freeze state still needs `uses nondet` (E709, 6.5), as R436
says. A `par Fn` parameter may be called from several branches of a `par` and from a `par for`
body; E716 stays for parameters without `par`. The check applies to closures and to bindings of
closure values alike, since 6.4 gives a binding the traits of the closure it holds.

The RFC 0135 D5 exception (R1268: inside `with sched = main_thread()` a `@thread_affine`
capability does not make a branch fail Sync or Send) does not extend to a call of a user function
with a `par` parameter: the callee may bind another handler before it runs the closure, so the call
site cannot know the closure stays on the first thread. It does extend to `par for` (D3), whose
call reaches the handler bound at the site.

- Decision: accepted as recommended, 2026-11-30 (Antonio's standing decision rule, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1292

### D3: `par for` lowers to `std.sched.par_map`

Recommended, as 3 and 9.1 already say: a collecting `par for` is a call

```
std.sched.par_map[T, U, E](let xs: List[T], let f: par Fn(let T) -> U fail E) -> List[U] fail E
```

on the bound `sched` handler. `f` is the body as a `par` closure whose parameter is the loop
target; the iterable, when it is not a `List`, is collected into one in iteration order first, as
the result needs it finite. `par_map` runs `f` once per element, possibly concurrently, and returns
the results in input order. A typed failure of item k cancels later items and the lowest failing
index wins (9.2, 9.3). With a condition, `f` returns `Option[U]` and the `None` results are dropped
in order; a set or dict comprehension is built from the list in order. `par concurrent for` is the
same call to `std.sched.par_map_concurrent`, which follows the `par concurrent` failure rule
(R394) and needs a `Concurrent` handler (E708).

Because the body is a `par` closure, D2 checks it: a `let` capture needs Sync (E417), a `var`
captured by reference makes it neither Send nor Sync, which is 9.3's rule that the body MUST NOT
take `inout` access outside its own iteration (E417, with that message), and an exclusive capability
is E417 as for any branch (R342). Items still follow the sibling-wait rule (E713) and R454 for
`Lub` cells.

Options weighed: (a) wrap the sequential loop in a one-branch Core `par`: cheap, but Core then
cannot tell `par for` from a `par` block with one `for` branch, the iterations are one task, so
writes across iterations are not conflicts, and spec 3 says `par for` has no Core form; (b) a Core
`par for` statement, after MLIR `scf.parallel`: precise, but Core would need an iteration protocol
and an item-result form that `comptime for` does not have, and spec 3 and 9.1 chose a `sched` call;
(c) the call, chosen: no new Core statement, one check with R436, and the lowering the spec already
names. A sequential loop over `xs` that calls `f` is a valid schedule of `par_map`, so a backend may
start there; MIR may inline `f` when it is a closure literal, which keeps today's code for the
sequential handler.

- Decision: accepted as recommended, 2026-11-30 (Antonio's standing decision rule, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1574

### D4: streaming `par for` lowers to `std.sched.par_each`

Recommended: a `par for` whose body has type unit is a call

```
std.sched.par_each[T](let it: I, let limit: i64, let f: par Fn(let T) -> Unit) -> Unit
```

with `I` any iterable `for` accepts (a `List`, a range or an `Iterator` with `Item = T`, 10.5),
`limit` the written `limit:` or the handler's width, and `par concurrent for` calling
`std.sched.par_each_concurrent`. `f` has no `fail` (E712 is unchanged). `Draining` from the
iterator ends the stream normally; any other iterator failure stops intake, waits for in-flight
items and propagates (R399).

- Decision: accepted as recommended, 2026-11-30 (Antonio's standing decision rule, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: pending

## Spec changes

- 3 grammar: `FnType` gains `["par"]`; the sentence on `par for` says it is a call to
  `std.sched.par_map`, `par_map_concurrent`, `par_each` or `par_each_concurrent`.
- 4.6 (R436): the check is at the argument, E417; `par Fn` assignability.
- 6.4: a `par for` body is a `par` closure; the D2 exception note for R1268.
- 9.1, 9.3: the four entry points; the item and failure rules stated against them.
- 17: `std.sched.par_map`, `par_map_concurrent`, `par_each`, `par_each_concurrent`.
- 25: E417's meaning gains "or captured by a closure passed to a `par` parameter".
