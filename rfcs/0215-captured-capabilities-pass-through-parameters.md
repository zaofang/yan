# 0215: Captured capabilities pass through closure and type parameters

- Status: accepted (2026-12-25, under standing acceptance #2437); issue #3334
- Research: no study (no Claude Doc). The evidence is the runs below, at main `6bc9500a`, and the
  literature cited under the decisions.
- Rows: filled in with the spec change, with their conformance cases in the same PR (case with
  row, #1025).

## Summary

7.2 forbids a capability "captured by an escaping closure" (E306), and R1025 makes a closure
argument that captures a capability its callee does not declare E301. Both were checked on the
closure's own binding and its copies only. A closure handed to a parameter that passes it on, and
read back from the call's result, lost its captures: `identity(lambda s: io.print(s))` returned
from `later` ran after `later` had returned, and the same value passed to a `uses none` function
ran `io.print` inside it. R1435 already decides, from the callee's signature, which arguments a
call's result and its `var` arguments may hold, but only for sources (views and what holds them).
This RFC carries captured capabilities along the same edges.

## Evidence

- **What main does.** `yan check` at `6bc9500a`. `identity` is
  `def identity(f: Callable[[str], None]) -> Callable[[str], None] uses io: return f`; `ident` is
  `def ident[T](x: T) -> T uses io`; the closure is `lambda s: io.print(s)`.

  | Program | main | this RFC |
  | --- | --- | --- |
  | `return lambda ...` (existing case) | E306 | E306 |
  | `return identity(lambda ...)` (#3334, yag, yn, yir) | accepted, runs `hi` | E306 at the capture |
  | `return ident(g)`, `g` the closure | accepted | E306 |
  | `return twice(...)`, `twice` returning `identity(f)` | accepted | E306 |
  | `g = identity(...); h = identity(g); return h` | accepted | E306 |
  | `g = identity(...); return Box(f=g)` | accepted | E306 (stored) |
  | `return wrap(...)` with `wrap -> Optional[Callable[...]]` | accepted | E306 |
  | `return one(g)` with `one[T](x: T) -> list[T]` | accepted | E306 |
  | `keep(&xs, lambda ...); return xs`, `keep` appending `f` to its `var xs` | accepted | E306 |
  | `return identity(lambda ...)?`, a fallible `identity` | accepted | E306 |
  | `g = identity(lambda ...); quiet(g)`, `quiet` with no `uses` | accepted, `quiet` runs `io.print` | E301 at the argument |
  | `g = identity(...); g("a")`, `identity(...)("c")`, `apply(lambda ..., "b")`, two levels, `ident(g)` called in place | accepted | accepted |
  | `return run(lambda ...)` with `run -> int` | accepted | accepted |
  | closure capturing a `var` parameter through `identity` | E414 | E414 (no E406 added) |
  | `fresh(lambda ...)` returned, `fresh` ignoring `f` and returning a new closure | accepted | E306 (the cost of D1) |

  `yan check` over `selfhost/`, `examples/` and `crates/yan-std/lib` (238 files and the selfhost
  package) reports the same diagnostics before and after.
- **Why the checker missed it.** `yan-check` keeps a closure's E306 captures (`bad_captures`) and
  its captured capabilities (`cap_captures`) on the binding that holds the closure, and copied
  them only to a copy of that binding (`let h = g`, an `if` result, a jump argument). A call's
  result started with none. The origin analysis (`loans.rs`) already passes an argument's sources
  to the result and to `var` arguments by R1435's predicate (`passes_into`); captured
  capabilities had no such edge.
- **Literature.** Parametricity (Reynolds 1983; Wadler, "Theorems for free!", 1989): a function
  of type `forall T. T -> T` can only return its argument, so a caller that sees only the
  signature must assume the result is the argument; this is R1435's reading. Scala 3 capture
  checking (Odersky, Boruch-Gruszecki, Lee, Brachthäuser and Lhoták, "Capturing Types", TOPLAS
  2023) types `def id[T](x: T): T` applied to a value capturing `io` as a value capturing `io`:
  capture sets travel through type parameters and function results. Rust records a closure's
  borrows in its type, so a closure borrowing a local, returned through a generic
  `fn id<F>(f: F) -> F`, is rejected exactly as when it is returned directly. Second-class values (Osvald, Essertel, Wu, González Alayón
  and Rompf, OOPSLA 2016) may not be returned, and lose that status through no call.

## Decisions

### D1: a value that may hold the closure escapes with its captured capabilities

An argument at a parameter that R1435 says passes its argument's sources into the call's result,
or into a `var` argument of the call, passes there too the capabilities its closure captures,
directly or through a closure it captures. The value may be that closure, so returning it,
storing it, or passing it `sink` is E306 at the capture, as for the closure itself; calling it, or
passing it at a parameter that does not pass it on, where it is made is not an escape. The edge is
decided at the caller from the signature alone, and std callees keep their own signatures, as for
R1435. A borrow the closure captures (`inout`, a `var` by reference, a view) is already one of its
sources, which R1435 carries, so returning such a value stays E414 and gains no E406.

Options weighed:

- Read the callee's body, as a closure literal's own `passes` does for its local calls. Modular
  checking is lost: a change to `identity`'s body changes its callers' diagnostics, and R1435 chose
  the signature for the same question. Rejected.
- Make every capability-capturing closure passed to a parameter that passes it on an escape at
  the argument. It rejects `g = identity(k); g("a")`, which never lets the closure out. Rejected.
- Carry the captures as described. A callee that returns a different closure, such as `fresh`
  above, makes its caller's result carry them anyway; parametricity gives the caller no way to
  know, and the fix is a callee type that does not pass the parameter on. Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: in the spec change

### D2: such a value meets a callee's `uses` as the closure does

A value that D1 says may hold a closure is checked at a later callee as the closure is (R1025):
passing it to a callee that does not declare one of the capabilities the closure captures is E301
at the argument, so `uses none` holds for every call. Options weighed: leave R1025 on the closure
binding alone; `quiet(identity(k))` then runs `io.print` inside a function with no `uses`, the
hole R1025 closed for direct arguments. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: in the spec change

## Spec changes

- 7.2, after the R1025 sentence: D1 and D2.
