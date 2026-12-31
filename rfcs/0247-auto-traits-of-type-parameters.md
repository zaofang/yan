# 0247: What a generic function asks of a type between tasks

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #4801, the spec's own rules on
  `par`, and what Rust, Swift and C++ do.
- Rows: R1607 (D1), R1608 (D2), with their conformance cases in the same PR (case with row, #1025).

## Summary

6.4 says which types may be sent to another task or shared between tasks. A generic function sends
and shares values of types it does not know, so the answer depends on the call. The compiler gives it
for a value sent on a channel, and not for one shared between `par` branches, taken by a branch or
held by a closure. The items of a `par for` it did not look at in any function. This RFC states the
rule for both.

## Evidence

- **What main does (#4801, 5df1fed9).** `g[T](c: T)` lends `c` to two branches, and a call with an
  `Rc[int]` passes `yan check`. Both branches may copy the `Rc`, whose count is not synchronized, so
  it can be freed while one is left. No code here is `unsafe`.
- **The `par for`.** The body of a `par for x in xs` over a `List[Rc[int]]` runs in tasks of its own,
  and two elements may be copies of one `Rc`. That passes too, generic or not. A `Mutex` in the
  body's scope is E709 without `uses nondet`, and one that comes as an item is not, though 6.5 names
  "a `par` item" among the places that need it.
- **How much code it touches.** None of the 3,555 programs under `conformance/`, `examples/` and
  `selfhost/` is newly refused, other than the new cases.
- **Prior art.** Rust asks for the bound in the signature: `thread::scope` and Rayon's `par_iter`
  refuse a generic function whose `T` has no `Sync`, and Rayon's `par_iter` asks it of the element.
  Swift 6 does the same with `T: Sendable`. C++ templates are checked where they are instantiated,
  and have no such trait.

## Decisions

### D1: the call that gives the type is checked

Options: (1) require the bound, `g[T: Sync]`, as Rust does; (2) infer what the body asks and check it
at each call that gives the type.

Yan already chose option 2 for a send (#2758), for a contract (R1604) and for `==` (RFC 0208), and a
`Mutex` shared without `uses nondet` has no bound to write, since Freeze is no trait a program can
name. Option 1 would refuse every generic function with a `par` that is only used with plain data.
Option 2 is chosen. The error is at the call, and names the function that shares the value. A
function that passes the parameter on asks the same of its own callers. A bound may still be
written, and is E221 as any other.

A body asks Send of a value that it sends, that a `par` branch takes or that a closure it sends
holds; Sync of one that a branch or a `par` closure borrows; and Freeze of one that two branches
borrow, or a `par` closure holds, where the body has no `uses nondet`. These are E415, E417 and E709.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1607

### D2: the items of a `par for` are shared

Options for the element type `T`: (1) ask Send, since each item goes to one task; (2) ask Sync, and
Freeze without `uses nondet`.

The tasks borrow the items, and the collection stays the caller's. An iterator may yield one element
twice, as `xs.iter().chain(xs.iter())` does, so two tasks may borrow the same `Cell`. Option 1 lets
that through. Option 2 is chosen, as Rayon's `par_iter` over a slice asks `T: Sync`, and as 6.5
already says of a `Mutex`. A `par for` in the scope of `with sched = main_thread()` is no exception:
that rule is about the capability of a `@thread_affine` library alone (R1309).

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1608

## Spec changes

6.4 (D1); 9.1 (D2).
