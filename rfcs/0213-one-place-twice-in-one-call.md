# 0213: One place named twice by one call

- Status: accepted (2026-12-25, under standing acceptance #2437); issue #4285
- Research: no study (no Claude Doc). The evidence is the runs below, at main `c8824ca1`, the
  elaborators' output and the literature cited under the decisions.
- Rows: R1520 (D1), R1521 (D2), R1522 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

The 4.1 table makes a `sink` argument's local dead for "any later use" (E401), and 4.3 lists
"every place passed `sink`" among a statement's accesses, but only the `inout` rule says what
conflicts within one call. `yan check` read every argument of a call before it moved any, so
`f(sink x, sink x)` passed the checker and the interpreter, and the post-optimization check
refused it on every other engine (R771). `f(sink x, let x)` and `f(let x, sink x)` passed every
check, and native code read the string after the callee freed it. Both surfaces produce the
second shape from `rev(z, z)` with `def rev(a: str, take b: str)`. This RFC states the order in
which a statement's atoms are taken, what a `let` argument holds for the call, and what the
surfaces report.

## Evidence

- **What main does.** Yan Core probes at `c8824ca1`; `x: Str` from `std.text.concat`; the
  callee of the last three consumes its taking parameter, then reads the other:

  | Program | `yan check` | interpreter | `--opt`, Cranelift, machine, `--ub` |
  | --- | --- | --- | --- |
  | `f(sink x, sink x)` (#4285) | accepts | runs | I001 "`x` was already consumed" |
  | `P { a: x, b: x }`, `(x, x)`, `jump k(x, x)` | accepts | runs | I001 |
  | `f(sink x, let x)` | accepts | prints `x` | Cranelift prints freed bytes; machine and `--ub` fault, "Str read through a freed allocation" |
  | `f(let x, sink x)` | accepts | prints `x` | as above |
  | `let v = h.a; let w = h.a; f(let v, sink w)` | accepts | runs | runs (no consumer) |
  | yag `rev(z, z)`, `rev(h.a, h.a)`, `revl(xs[0], xs)` | accepts | prints | Cranelift prints garbage; machine and `--ub` fault |
  | `f(inout x, inout x)`, `f(inout x, let x)`, `f(inout x, sink x)`, `f(sink x, inout x)` | E402 | E402 | E402 |
  | yag `two(x, x)` with two taking parameters | E413 at the first `x` | | |

  The yag `rev(z, z)` elaborates to `rev(let z, sink z)`: the second `z` is `z`'s last use in the
  source, so it moves, while the first is passed by pointer (4.1) and read by the callee after
  the move.
- **Why the checker missed it.** `Cx::call` records a read for every argument, then a move for
  every `sink`, and `Cx::consume` moves what `own::consumed` lists after the statement's reads, so
  no read of a statement ever followed one of its own moves. The flow analysis (`flow.rs`) and
  `own::consumed` are right; the order of events was not.
- **Order.** Yan Agent runs a call's arguments left to right (R1449), and Yan Core atoms have no
  effects, so taking them in the same order changes nothing else. An `&` argument's access
  begins just before the call (R1449); a `let` argument passed by pointer is read by the callee
  at any time during the call.
- **Literature.** Rust reports `f(x, x)` with a by-value parameter as E0382 (use of moved value)
  at the second argument, and `f(&x, x)` as E0505 (move out of `x` while borrowed), since a
  shared borrow taken for an argument lasts for the call (the two-phase borrows of RFC 2025 apply
  to `&mut` autorefs only). Swift's law of exclusivity (SE-0176) makes an argument's access last
  for the duration of the call, with `inout` accesses beginning after the other arguments are
  evaluated, the model 4.3 already follows for `&`; a value passed to a `borrowing` parameter
  (SE-0377, SE-0390) may not be consumed while that call runs. Yan's own table (4.1) names the
  conventions after this model (Hylo/Val's `let`, `inout`, `sink`).

## Decisions

### D1: a statement's atoms are taken left to right

A `sink` argument, a constructor field, a tuple part and a jump argument move an owned place
that is not copy when they are taken, left to right, so a later atom of the same statement that
names an overlapping place uses it after the move: E401 at it. This covers `f(sink x, sink x)`,
`f(sink x, let x)`, the constructor, tuple and jump forms, and two binders of one field
(`let v = h.a; let w = h.a; f(sink v, let w)`). Options weighed: E402 for every conflict within
one call, as one exclusivity rule; it reports a use after a move under a code that means a
conflicting access, and the issue and the post-optimization check both name the second use.
Rejected. The check is the flow analysis itself: `Cx::consume` adds, after a statement's moves,
a read of each later atom that names a moved place (`one_place.rs`), so E401 stays one fact.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1520

### D2: a `let` argument lends its place for the call

A `let` argument lends its place until the call returns, so a later `sink` argument of the same
call that names an overlapping place moves a lent place: E402 at the `sink` argument, labelled
at the `let` one. Places overlap as 4.3 defines; fields that are not a prefix of one another do
not, and a copy value is copied, not moved, so it conflicts with neither rule. A pair with an
`inout` argument keeps the existing rule. Options weighed: take the move at the call rather
than at the argument, which makes `f(let x, sink x)` a read before a move and legal; the callee
then reads freed memory, as the runs show. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1521

### D3: the surfaces copy, or report E413

A local, or a field of one, that an earlier argument of a call borrows stays borrowed until the
call returns, so passing the same place, or an overlapping one, again to a taking parameter of
that call is not its last use: E413 at it, with the `copy` fix (4.2 rule 3). A computed index
stands for every element of what it indexes, so `revl(xs[0], xs)` is E413 too; two literal
indexes are one place only when equal. Options weighed: report the elaborated Core's E402 at
the surface; its prose names Yan Core conventions, which 15 forbids, and it offers no fix.
Insert the copy silently; an implicit copy of a heap-backed value is E413 everywhere else.
Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1522

## Spec changes

- 4.3, after the `inout` rule: D1 and D2.
- 4.2, before `let` of a projection: D3.
