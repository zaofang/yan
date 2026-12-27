# 0214: A snapshot is a copy

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `d31586dd`, the
  spec's own rules on snapshots, copies and `once` closures, and the rule of Ada, Rust and linear
  type theory.
- Rows: R1523 (D1), R1524 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

An `ensures` that names `old_p` has the function copy `p` on entry: R1419 says so for a closure,
and `yan-mir` copies every other type with `clone_value`. R1483 makes a copy of a `@linear` value
E428, but `yan check` never asked whether a snapshot was such a copy, so `old_h` of a `@linear`
parameter, and `old_f` of a `once` closure that owns one (#3377 item 5), passed. This RFC makes a
snapshot a copy for E428 (D1), and refuses the snapshot of a `once` closure parameter, which may
own a `@linear` value its function cannot see (D2).

## Evidence

- **What main does.** Each program passes `yan check` at `d31586dd` and runs with the same output
  (exit 0) on the interpreter, `--opt`, cranelift, machine and `--ub`, except where noted.

  | Clause | Parameter | Runs |
  | --- | --- | --- |
  | `ensures open(let old_h)` | `sink h: Handle`, `@linear` | 0 everywhere |
  | `ensures open(let old_h)` | `let h: Handle` | 0 everywhere |
  | `ensures open(let old_h)` | `inout h: Handle` | 0 everywhere |
  | `ensures fine(let old_p)` | `sink p: Pair`, `@linear`, holding a `Handle` | 0 everywhere |
  | `ensures held(let old_f)` | `sink f: once Fn() -> bool`, given a closure that took a `Handle` by `sink` | 0 everywhere |
  | `ensures old_f()` | the same | refused at run time only: "not supported yet: call of `old_f`" (interpreter), E017 (native) |
  | Yan Agent `post is_open(old(h))`, Yan `post is_open(old(h))` | `take h` or `var h` of a `@linear` type | 0 everywhere |

  A `@linear` type has no `Drop` (E421), so a duplicate is never freed twice; it is a second
  value that must be consumed once and is dropped unconsumed at the function's end, which R443
  forbids. The surfaces produce these snapshots: R1459's helper for `post is_open(old(h))` is
  `ensures __post_shut_0(let old_h)`.
- **Why.** `yan-check`'s contract pass (`contracts.rs`) checked a snapshot's convention (E429,
  R1518) but not whether a copy of it was allowed; E428 lived only on `copy`, `widen copy`,
  `dyn copy` and `let` captures in `lib.rs`. The three backends that make snapshots agree on
  what they are: the interpreter moves the entry value into a register, `yan-mir` copies it
  (`bind_olds`, `clone_value`, the closure copy thunk of R1419) and drops the copy after the
  clauses.
- **The spec.** R1419 lists "the `old_` snapshot of a closure parameter" among a closure's copies.
  R1483 makes a copy of a `@linear` value, or of a closure that owns one, E428, and names the
  forms it knows (plain, `widen copy`, `dyn copy`, `let` capture) but not the snapshot. R816 makes
  a closure that captures a `@linear` value `@linear` and `once`, while a function type carries
  only `once`, so a function cannot see whether its `once` parameter owns one. R815 makes a call
  of a `once` value consume it as if passed `sink`, and R1518 forbids a clause to consume, so a
  clause cannot call a `once` snapshot either.
- **Prior art.** Ada 2012 makes `X'Old` illegal when `X` is of a limited type, which cannot be
  copied (RM 6.1.1). Rust lets a closure be `Clone` only when every capture is, and a value known
  only as `F: FnOnce()` is not `Clone` without an `F: Clone` bound, so an abstract single-call
  closure cannot be duplicated. In linear logic a linear hypothesis has no contraction: only
  `!A` may be used twice (Girard, *Linear logic*, 1987); Linear Haskell refuses a linear argument
  used twice the same way. A snapshot is a contraction of the parameter.

## Decisions

### D1: a snapshot is a copy

Options: (1) let a snapshot alias the parameter instead of copying it; (2) treat it as the copy
R1419 says it is, and hold it to R1483.

Option 1 changes what three backends do, and an alias of a `sink` or `inout` parameter does not
hold the entry value once the body consumes or writes it. Option 2 is chosen. An `ensures` that
names `old_p` has the function copy `p` on entry, whatever its convention, and Yan Agent's and
Yan's `old(p)` elaborate to it (R1459). So `old_p` is E428 wherever `copy p` would be (R1483): a
`p` of a `@linear` type, passed `sink`, `let` or `inout`, a `@linear` record among them. It is
reported once, at the first `old_p` of the clauses. A `let` parameter keeps its entry value, so
its clause reads `p` itself.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1523

### D2: a `once` closure parameter has no snapshot

Options: (1) refuse `old_f` of every parameter of `once` function type; (2) carry `@linear` in
the function type, so a closure that owns a `@linear` value has a type the callee can see, and
refuse only those; (3) refuse nothing.

Option 3 leaves #3377 item 5 open. Option 2 is precise, but it is a type-level change across Yan
Core, Yan Agent and Yan, std's at-most-once parameters (R816) among them, and it is the same
change that a `copy` or `let` capture of a `once` parameter needs; it belongs in its own RFC.
Option 1 is chosen: it is sound, and it loses nothing a clause can use, since a clause can neither
call a `once` snapshot (R815, R1518) nor copy one out of sight. A parameter of `once` function type
has no `old_f` snapshot: naming one is E428, reported once, at the first `old_f` of the clauses.
A plain closure parameter keeps its snapshot (R1419): a closure that owns a `@linear` value is
`once` (R816), and E328 keeps a `once` value out of a plain parameter.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1524

## Spec changes

- 8.4: one paragraph after R1519, for D1 and D2.
- 4.2: the E428 sentence names the snapshot.
- 25: E428 names the snapshot.

## Not in this RFC

- A clause that calls a `once` parameter, or a `once` result `out`, consumes it (R815), which
  R1518 already makes E429; `yan-check` now reports it. At `d31586dd`, `requires f()` on a
  `sink f: once Fn() -> bool` whose closure owns a list passed `yan check` and freed the list
  before the body's call: cranelift exit 139, machine fault, `--ub` `ub(2)`.
- A `copy` or `let` capture of a `once` parameter (#3377 item 5 follow-up) is the same hole as D2
  and is still accepted: Yan Agent copies a `let` `once` parameter into a `take` slot
  (`once_callable_to_std_once_params`), so refusing it needs option 2 of D2 or a change to that
  case.
