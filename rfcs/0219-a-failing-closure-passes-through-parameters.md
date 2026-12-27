# 0219: A fail-transparent closure's failure passes through parameters

- Status: accepted (2026-12-25, under standing acceptance #2437); issue #4305
- Research: no study (no Claude Doc). The evidence is the runs below, at main `ec66a948`, the
  spec's own rules (R1339, R1435, R1525, R1528) and the literature cited under the decisions.
- Rows: R1536 (D1), R1537 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

A fail-transparent closure fails with a fact of the function that makes it, not with its type,
so it may not leave that function (R1339, E426). The fact was kept on the closure's binding and
on the locals written from it by a copy, a move, an `Option` and an iterator. A closure handed to
a parameter that passes it on, and read back from the call's result, lost it:
`return identity(lambda v: check(v)?)` was accepted, and its caller, which cannot fail, then
failed with `Bad` when it called the closure. R1525 closed the same hole for captured
capabilities along R1435's edges. This RFC carries the failure along the same edges (D1) and
makes a parameter the caller reads back a place the closure leaves through (D2).

## Evidence

- **What main does.** `yan check` at `ec66a948` (`yan run` where noted). `identity` is
  `def identity(f: Callable[[int], int]) -> Callable[[int], int]: return f`, `ident` is
  `def ident[T](x: T) -> T`, `keep(var xs: list[Callable[[int], int]], f: ...)` appends `f`, and
  the closure is `lambda v: check(v)?` in a function that fails with `Bad`.

  | Program | main | this RFC |
  | --- | --- | --- |
  | `g = lambda ...; return g` (existing case) | E426 | E426 |
  | `return identity(lambda ...)` (#4305; yag, yn, yir) | accepted; a caller without `fail` calling it with `-3` exits 1 with `Bad(code=-3)` | E426 |
  | `return ident(g)` | accepted | E426 |
  | `h = identity(twice(lambda ...)); return h` | accepted | E426 |
  | `g = identity(lambda ...); return Box(f=g)` | accepted | E426 (stored) |
  | `keep(&xs, lambda ...); return xs` | accepted | E426 |
  | `return checked(lambda ..., 1)?`, a fallible `checked` | accepted | E426 |
  | `return wrap(lambda ...)` with `wrap -> Callable[...] \| None` | accepted | E426 |
  | `return one(g)` with `one[T](x: T) -> list[T]` | accepted | E426 |
  | `h, _ = pair(g); return h`, `pair -> tuple[Callable[...], int]` | accepted | E426 |
  | `keep(&xs, lambda ...)` into the function's own `var xs` parameter | accepted | E426 (stored) |
  | `f = g` into the function's own `var f` parameter | accepted; the caller calls `f(-2)` and exits 1 with `Bad(code=-2)` | E426 (stored) |
  | `g = twice(lambda ...); g(1); apply(ident(g), 2); identity(g)(3)` where made | accepted, `6` | accepted, `6` |
  | `g = identity(lambda ...); return g(-5)` caught by the caller | accepted, `-5` | accepted, `-5` |
  | `h, n = pair(g); return n + h(2)` | accepted, `3` | accepted, `3` |
  | `return run(lambda ...)`, `run -> int` | accepted, `1` | accepted, `1` |
  | `identity(lambda v: check(v) else e -> e.code)` returned; a closure typed `fail(Bad)` returned or written into a `var` parameter | accepted | accepted |

  Three holes of R1339 itself, in the same analysis, close with it and need no row: a `var`
  local reassigned by a copy or move (`h = g; return h`, `h = move g` in Yan Core), a closure
  literal assigned into a `var` (`h = lambda v: check(v)?; return h`), and one assigned into a
  record field (`b.f = lambda v: check(v)?`) were accepted. Each is a local written from a
  fail-transparent closure, or a store, under R1339's own words.

  `yan check` over `selfhost/`, `examples/` and `crates/yan-std/lib` reports the same
  diagnostics before and after.
- **Why the checker missed it.** `yan-check` keeps the failure on the binding that holds the
  closure (`Binding::fails`) and passes it to the locals that `yan_core::failing::sources` names:
  a copy, a move, an `Option` carrying the closure and an iterator a call returns. A user
  function's result started with none. R1435's predicate (`loans::passing`) already says which
  arguments a call's result and its `var` arguments may hold, and `carried.rs` uses it for
  captured capabilities (R1525); the failure had no such edge. Writes were followed only when
  the right-hand side was a name, and a parameter written to was treated as a local.
- **Literature.** Parametricity (Reynolds 1983; Wadler, "Theorems for free!", 1989): a caller
  that sees only `forall T. T -> T` must assume the result is the argument. Effect systems put a
  function's effects in its type, so they travel through polymorphic functions unchanged: in
  Koka (Leijen, "Koka: Programming with Row Polymorphic Effect Types", MSFP 2014) `id` applied
  to a function with effect `exn` returns a function whose type still has `exn`. Scala 3's
  safer exceptions (Odersky, Boruch-Gruszecki, Brachthäuser, Lee and Lhoták, "Safer exceptions
  for Scala", Scala Symposium 2021) model the right to throw as a `CanThrow` capability, and
  capture checking ("Capturing Types", TOPLAS 2023) keeps a closure that captures it from
  leaving its `try`, also when it is returned through a generic identity; a fail-transparent
  closure is that closure. Second-class values (Osvald, Essertel, Wu, González Alayón and Rompf,
  OOPSLA 2016) may not be returned or stored, through any call.

## Decisions

### D1: a value that may hold the closure carries its failure

A call's result, and each `var` argument of the call, that a closure or type-parameter parameter
passes its argument to (R1435) may be the fail-transparent closure it is given, so it carries the
closure's failure, as a local written from the closure does (R1339); so does a part of such a
value whose type can hold a closure (a tuple part, a field). Returning it, storing it, passing it
`sink` or yielding it is E426; calling it, or passing it on where it is made, is not. The edge is
decided at the caller from the signature alone, and std callees keep their own signatures, as for
R1435 and R1525.

Options weighed:

- Read the callee's body. Modular checking is lost, as RFC 0215 found for the same question.
  Rejected.
- Make passing a fail-transparent closure to any parameter that passes it on an escape at the
  argument. It rejects `identity(g)(3)` and `apply(ident(g), 2)`, which keep the closure in its
  function and run today. Rejected.
- Carry the failure along R1435's edges, as R1525 does for captured capabilities, through the
  same predicate. A callee that returns a different closure makes its caller's result carry the
  failure anyway; the caller cannot know, and the fix is a closure typed with its `fail` or a
  callee type that does not pass the parameter on. Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1536

### D2: a parameter the caller reads back stores the closure

An `inout` (`var`) or `MutView` parameter is handed back at every exit (R1528), so writing a
fail-transparent closure, or a value that carries one (D1), into it, whole or through a callee's
`var` argument, stores it: E426 at the write. Options weighed: treat the parameter as a local, so
the closure leaves only if it is returned; the caller then holds a closure whose failure no
function admits, and calling it fails a function without `fail`. Rejected. This is the rule
R1433 and R1528 give a borrow and R1525 a captured capability through such a parameter (#4306).

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1537

## Spec changes

- 4.6, after R1339's sentence on what is not an escape: D1 and D2.
- 25, E426's line: cites R1536 and R1537.
