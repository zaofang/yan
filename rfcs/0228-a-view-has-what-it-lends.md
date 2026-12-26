# 0228: A view has the auto traits and capabilities of what it lends

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4376, decision #DECISION
- Research: no study (no Claude Doc). The evidence is the runs below, at the #4374 fix `a738e53c`,
  the spec's own rules (R1025, R1066, R1292, R1526, R1541, R1550, R1551) and the three languages
  cited under the decision.
- Rows: R1554 (D1), with its conformance cases in the same PR (case with row, #1025).

## Summary

R1551 says a view a std call returns "lends the places it is made from and holds none of their
closures" (RFC 0226). #4369 made a read through a view take what those places hold, but the checks
that read a binding's own facts still saw nothing in the view itself: two `par` branches that call
a closure that is not Sync through one view were accepted where the same through the list is E417
(R1066), and a callee without `uses io` given a view of a closure that captures `io` ran it. This
RFC gives a view the auto traits and captured capabilities of the places it lends, and none of
their escape facts or failure (D1), and folds in #4369's reading: a read through a view reads the
places it lends.

## Evidence

- **What the base does.** `yan check` at `a738e53c`. `h` is a closure that captures a `Cell`, `xs =
  [h]`, `v = xs.view()`; `put` stores `lambda s: io.print(s)` into a local list through `&xs`
  (R1541); `run(v: View[Callable[[str], None]])` calls `v[0]("x")` and declares no capability.
  Each row holds in Yan Agent, Yan and Yan Core; the last column was run in Yan Agent.

  | Program | base | this RFC | through the list (base) |
  | --- | --- | --- | --- |
  | `par: a = v[0](1); b = v[0](2)` | accepted | E417 | E417 |
  | the same, one branch only | accepted | E417 | E417 |
  | the same with `h` capturing a `Mutex` | accepted | E709 | E709 |
  | `put(&xs, ...)`, then `run(xs.view())` | accepted, runs `io` | E301 | E301 |
  | the same through a `MutView` argument (`run_m(&xs)`) or a slice (`run(v[0:1])`) | accepted | E301 | E301 |
  | a `par` closure through a view in two branches | accepted | accepted | accepted |
  | `run_io(xs.view())`, `run_io` declaring `io` | accepted | accepted | accepted |

  `yan run` of the fourth row on the base prints `x`: a `uses none` function ran `io`. One existing
  case changes, `yag/run/ownership/closure_stored_through_mutview_runs_in_place.yag`, whose `count`
  takes a `MutView` of a list holding an `io` closure and declares no capability; the same program
  passing the list itself is already E301 on main, so that case moves to `uses io` in its own
  commit, for the lead. `yan check` over the tracked `.yag`, `.yn` and `.yir` files of `selfhost/`,
  `examples/` and `crates/yan-std/lib` reports the same diagnostics before and after.
- **Why the checker missed it.** The `par` branch check (`closure_auto`, R1066) and the callee
  check (`carried::closure_caps`, R1025) read the auto traits and capabilities the binding itself
  holds, and R1551's view held none. Yan's own type fold already gives a view its element type's
  auto traits: a view of a list of `Cell`s read in two branches is E417 on the base. Only the
  closure facts, which stand in for the closure's type, were missing.
- **Rust.** `impl<T: ?Sized + Sync> Sync for &T` and `impl<T: ?Sized + Sync> Sync for &mut T`
  (std, `Sync` implementors): a shared or unique reference is Sync exactly when its referent is,
  so a reference to a non-Sync closure cannot be shared by two threads.
- **Capture checking.** "Capturing Types" (Boruch-Gruszecki, Odersky, Lee, Lhoták and
  Brachthäuser, TOPLAS 2023) gives a reference to a capturing value the referent's capture set, so
  a function given one is charged with what it can reach.
- **Swift.** Region-based isolation (SE-0414): a value reached through another is in its region,
  so a borrowed non-`Sendable` value cannot cross an isolation boundary its owner cannot.

## Decisions

### D1: a view has the auto traits and capabilities of the places it lends

A view a std call returns, a copy, slice or other view of it and a view a callee returns from it
lend the places it is made from; a read through it reads them and takes what they hold. The view
itself has the auto traits their closures have (R1292) and the capabilities those closures capture
(R1025, R1526) when its type can hold a closure (R1550), and gains what a place it lends gains
later (R764). It holds none of the captures that keep them from escaping and none of their failure,
so passing, copying, storing or sinking a view lets none of them out (RFC 0221, R1551). A `par`
branch that borrows a view is checked by its type (R1066), and a callee given a view declares the
capabilities its closures capture (E301).

Options weighed:

- (A) The view has its places' auto traits and capabilities, not their escape facts. One record
  per binding of what it holds (practice 12), read by every check that reads a binding: the branch
  check, the callee check, a send. Matches Rust's `&T`, capture checking's references and Swift's
  regions, and Yan's own type fold for a view. Chosen.
- (B) Keep a view empty and have R1066's branch check and E301 read through `lends`. A second
  representation of the same fact at each check, and every later check that reads a binding has to
  remember it. Rejected.
- (C) Give the view everything its places hold, escape facts included. A view passed or copied
  would look like it lets its closures out, the false E306 RFC 0221 avoids. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-26, decision issue #DECISION
- Row: R1554

## Spec changes

- 7.2, R1551's last sentence: D1, with #4369's reading of a read through a view.
- 6.4, after R1066: a branch that borrows a view is checked by the auto traits it has under D1.
