# 0221: A `MutView` argument holds what its callee stores through it

- Status: accepted (2026-12-25, under standing acceptance #2437); issue #4316
- Research: no study (no Claude Doc). The evidence is the runs below, at main `80d99827`, the
  spec's own rules (R1433, R1462, R1525, R1528, R1536, R1537) and the literature cited under the
  decisions.
- Rows: R1541 (D1), R1542 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

R1525 makes each `var` argument of a call hold, after the call, the closure that a closure or
type-parameter parameter passes into it (R1435), with the capabilities the closure captures, and
R1536 does the same for a fail-transparent closure's failure. #4306 and R1537 made an `inout` or
`MutView` parameter of the enclosing function a place the closure leaves through, as R1433 and
R1528 already did for a borrow. A `MutView` argument is not a `var` argument, so a callee that
stores the closure through one was not followed: `put(m, lambda s: io.print(s))`, with
`def put(m: MutView[Callable[[str], None]], f: Callable[[str], None]) uses io: m[0] = f`, in a
function whose own `m` is a `MutView` parameter, was accepted and left an `io`-capturing closure in
the caller's list. The same held for a view the elaborator makes of a `var` parameter or of a
local (`put(&xs, ...)`), whose writes did not reach the list they lend. This RFC treats the list
under a `MutView` argument as a `var` argument (D1, D2) and makes a write through a unique view a
write into the places it lends.

## Evidence

- **What main does.** `yan check` at `80d99827` (`yan run` where noted). `put` is as above,
  `through(m, f)` calls `put(m, f)`, `put_box(m: MutView[Box], f)` stores `Box(f=f)`, `push[T]`
  stores its `x: T` through `m: MutView[T]`, `identity` returns its closure, and the closure is
  `lambda s: io.print(s)` (capabilities) or `lambda v: check(v)?` in a function that fails with
  `Bad` (failure).

  | Program | main | this RFC |
  | --- | --- | --- |
  | `put(m, lambda ...)`, `m` the caller's `MutView` parameter (#4316; yag, yn) | accepted, runs `hi` | E306 at the capture |
  | `through(m, lambda ...)`, two user callees | accepted | E306 |
  | `put_box(m, lambda ...)`, a record field under the `MutView` | accepted | E306 |
  | `g = identity(lambda ...); put(m, g)` | accepted | E306 |
  | `push[Fn(...)](m, g)`, a generic callee (yir) | accepted | E306 |
  | `let v = copy m; put(v, k)` (yir) | accepted | E306 |
  | `put(&xs, lambda ...)`, `xs` the caller's `var` parameter (yag, yn) | accepted | E306 |
  | `put(&xs, lambda ...); return xs`, `xs` a local | accepted (the `var` form is E306) | E306 |
  | `v = mut_view(inout xs); v[0] = closure; ret xs`, in place (yir) | accepted | E306 |
  | `var v = mut_view(inout xs); v = mut_view(inout ys); put(v, k); ret ys` (yir) | accepted | E306 |
  | a join point's `MutView` parameter given a view of a `var` parameter, `put` in its body (yir) | accepted | E306 |
  | `h = Hold { m: m, n: 1 }; w = h.m; put(w, k)`, a view read from a record (yir) | accepted | E306 |
  | each of the rows above with a fail-transparent closure (yag, yn, yir) | accepted | E426 (stored, or returned for the local) |
  | `put(&xs, lambda ...)` on a local, run in place, list dropped | accepted, `in place` | accepted, `in place` |
  | `note(ns, lambda ...)`, `ns: MutView[i64]`, which cannot hold the closure | accepted, `noted` | accepted, `noted` |
  | a fail-transparent closure put in a local list and called there, caught by the caller | accepted, `4`, `-2` | accepted, `4`, `-2` |

  `yan check` over every `.yn`, `.yag` and `.yir` file of `selfhost/`, `examples/` and
  `crates/yan-std/lib`, and over each package there, reports the same diagnostics before and
  after.
- **Why the checker missed it.** `carried.rs` passed a call's arguments into its other arguments
  only at an `inout` argument or a place argument, so a `MutView` passed by value (`let m`) was
  skipped, though `loans::writes_back` already names both kinds of parameter as written back
  (R1433). A view the elaborator makes for `&xs` at a `MutView` parameter is a local bound to
  `std.list.mut_view(inout xs)`; a write into it, by a callee or in place, reached that local and
  not `xs`. `views::lent_positions` already says which arguments a call lends its result from,
  and the borrow checker (`loans`) uses the same fact for the view's origin (R1462).
- **Literature.** A store through a mutable reference is a store into its referent, so the type
  of what may be stored is fixed by the referent: mutable references are invariant (Rust
  Reference, "Subtyping and Variance"; `&mut T` is invariant in `T`, so a closure that borrows a
  short-lived local cannot be pushed through `&mut Vec<Box<dyn Fn() + 'a>>` with a longer `'a`).
  Java's covariant arrays are the standard counterexample, needing a run-time `ArrayStoreException`.
  Scala 3 capture checking (Odersky, Boruch-Gruszecki, Lee, Brachthäuser and Lhoták, "Capturing
  Types", TOPLAS 2023) makes the capture set of a mutable variable or reference include
  everything stored in it. Second-class values (Osvald, Essertel, Wu, González Alayón and Rompf,
  OOPSLA 2016) may not be stored in first-class mutable data, by any route. A `MutView` is such a
  reference to the caller's list.

## Decisions

### D1: the list under a `MutView` argument holds the closure

A `MutView` argument is a `var` argument of R1525 for the list under it: when a closure or
type-parameter parameter passes its argument into that list (R1435), read at the list's element
type, so that `MutView[i64]` holds no closure, the list holds the closure and its captured
capabilities after the call. A write through a unique view, by a callee or in place, writes the
places the view lends (the arguments the call that made it lends it from, the view it is a copy
of or a part of, the views a tuple or record is built from, and what is later assigned to it or
passed to it as a join point's parameter). Through a `MutView` parameter, a copy of one, or a view of a `var` parameter, the
closure leaves the function (R1433, R1528): E306 at the capture. Through a view of a local, the
local holds the closure, which escapes if the local does. As for R1525, the edge is decided at the
caller from the signature alone and std callees keep their own signatures.

Options weighed:

- Leave `MutView` arguments out and document the gap. The caller's list then holds a closure
  whose capability the caller cannot see, the hole R1433 closes for borrows. Rejected.
- Treat any closure passed beside a `MutView` argument as stored. It rejects
  `note(ns: MutView[i64], f)`, which runs `f` in place and cannot store it. Rejected.
- Make the view and the list it lends share what is written through the view, from the same
  lending fact the borrow checker uses (`views::lent_positions`), and read the parameter at its
  list's element type. Flow-insensitive, as R1525 is: a view keeps its places for its life.
  Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1541

### D2: the same for a fail-transparent closure's failure

The list under a `MutView` argument carries the failure of a fail-transparent closure that a
closure or type-parameter parameter of the call passes into it (R1536), and a callee's write
through a unique view writes the places the view lends. Through a `MutView` parameter, a copy of
one, or a view of a `var` parameter, the closure is stored: E426 at the write (R1537). Through a
view of a local, the local carries the failure, so returning, storing, passing `sink` or yielding
it is E426. Options weighed as for D1; this is the rule R1536 and R1537 give a `var` argument.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1542

## Spec changes

- 7.2, after R1525's sentence on a captured borrow: D1.
- 4.6, after R1537: D2.
- 25, E426's line: cites R1542.
