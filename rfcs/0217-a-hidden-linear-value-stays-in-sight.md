# 0217: A hidden `@linear` value stays in sight

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `59ad0c36`, the
  spec's own rules on `once` closures and `@linear` values, the lead-owned cases that pin the
  behaviour of `once` parameters, and the literature on linear and second-class values.
- Rows: R1530 (D1), R1531 (D2), R1532 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

A closure that takes a `@linear` value by `sink` is `@linear` and `once` (R816), but its type is
only `once Fn(...)`: nothing in a function type says that the value must be called exactly once.
`yan check` tracks the fact per local, so it holds while the closure stays in its function and
is lost as soon as the closure goes anywhere else. A function given it as a `once` parameter can
copy it (#4298) or drop it uncalled, and a function can return it or store it in a record, after
which its caller can copy it. This RFC keeps such a value where the checker can see it: in its
function's locals, in a closure that takes it by `sink`, and in a parameter its callee keeps to
one call, a fact read from the callee's body (D1). It may not be returned or stored (D2). Inside
its function the fact travels with every binding and closure body that takes the value (D3).

## Evidence

- **What main does.** Each program passes `yan check` at `59ad0c36` and runs with exit 0 on the
  interpreter, `--opt`, cranelift, machine and `--ub` unless noted. `g` is a closure that took a
  `Handle` (`@linear`) by `sink` and closes it when called.

  | Program | Result on main |
  | --- | --- |
  | `twice(sink g)`, `twice` copies its `sink f: once Fn() -> i64` and calls both | the handle is closed twice, everywhere |
  | `twice` captures `f` with `let` in a closure | accepted |
  | `dup[once Fn() -> i64](let g)`, a generic `dup` that copies | accepted, both copies called |
  | `held(let g)`, `held` copies its `let f` | accepted |
  | `maybe(sink g, let c)`, `maybe` calls `f` only when `c` | handle never closed |
  | `ignore(sink g)`, `ignore` never calls `f` | handle never closed |
  | `std.sync.lazy.Lazy[i64](sink g)`, never forced | handle never closed |
  | `wrap(sink g)`, `wrap` takes `f` into a plain closure and returns it | the plain closure is copied; cranelift `live: 1`, `--ub` W862 |
  | `make() -> once Fn() -> i64` returns `g`; the caller copies the result | handle closed twice |
  | `Box { f: g }`, then `copy` of the box | accepted |
  | `let k = g`, then `copy k` | accepted: `let k = g` dropped the fact |
  | `once fn [sink g]() { ret 1 }`, called | `g` never called; cranelift `live: 1`, `--ub` W862 |

- **Why.** `copies_linear` (`yan-check`) asks whether a local holds a closure that owns a
  `@linear` value, and `flow` holds that local to one consumption. A move of the local counts as
  its consumption wherever it goes: to any parameter, into a return or a record. A callee sees
  only `once Fn(...)`, which R815 lets it call at most once, drop, or copy when the closure's
  captures can be copied (R1419). `holds_linear` read `Rhs::Move` but not the bare `let k = g`.
  A closure body's `sink` captures carried no obligation of their own.
- **What must keep working.** Two lead-owned cases pin the behaviour of `once` parameters.
  `yir/fail/e428_snapshot_of_once_closure` passes a closure that owns a `Handle` to
  `check(sink f: once Fn() -> bool)` and to `again`, and expects only the two snapshot errors
  (R1524): a function that calls its `once` parameter once may be given such a closure.
  `yag/run/ownership/once_callable_to_std_once_params` has Yan Agent copy a `let` `once`
  parameter into the `take` slot of `Lazy` (the elaboration is `let _cp1 = copy f`): a `once`
  parameter given a closure that owns nothing `@linear` may still be copied. So neither "a `once`
  parameter is never copied" nor "a `once` parameter is never given a `@linear` closure" is open.
- **The spec.** R816 already decides a question about a callee from its body: a `let` declared
  without a value may be initialized inside a closure passed to a `once` parameter "that the
  callee calls exactly once on every path". R1339 already keeps a fail-transparent closure, whose
  failure its type does not show either, from leaving its function (E426): returned, stored,
  passed `sink` or yielded. RFC 0215 decides at the caller, from the callee, what a call's result
  may hold.
- **Prior art.** In linear logic and its type systems a linear value may not be duplicated or
  discarded (Girard, *Linear logic*, 1987), and an unrestricted value may not contain a linear one
  (Walker, "Substructural type systems", in *Advanced Topics in Types and Programming Languages*,
  2005, the containment rule): a plain closure or a plain record that holds a `@linear` value is
  that error. Linear Haskell puts the multiplicity on the arrow (`a %1 -> b`, Bernardy et al.,
  POPL 2018), so a function promises in its type to consume its argument once; Austral makes a
  type that contains a linear type linear itself. Rust has only affine types: a closure is
  `Clone` only when its captures are (RFC 2132), and a value known only as `F: FnOnce()` cannot be
  duplicated. Second-class values (Osvald et al., "Gentrification gone too far? Affordable
  2nd-class values for fun and (co-)effect", OOPSLA 2016) may be passed down as arguments but not
  returned or stored, which keeps a capability where the type system can see it with no new type.

## Decisions

### D1: an argument that hides a `@linear` value goes to a parameter its callee keeps to one call

Options: (1) refuse `copy` and `let` capture of every `once` parameter; (2) carry `@linear` in
function types, as Linear Haskell's arrows do, and accept such a closure only where the parameter
type has the mark; (3) read the callee: accept such an argument only for a parameter that the
callee's body keeps to one call.

Option 1 breaks the lead-owned Yan Agent case, and it leaves the drops open: `maybe`, `ignore`
and std's `Lazy` never copy. Option 2 is the most explicit, and a mark may later let such a
closure be returned or stored (see below), but on its own it refuses what
`e428_snapshot_of_once_closure` accepts, a `@linear` closure given to a plain `once` parameter
that is called once, and it is a change to the type syntax of Yan Core, Yan Agent and Yan, their
printers and projection (16) and std's signatures. Option 3 is chosen: it accepts every program
both lead cases pin, it closes the copies and the drops alike, and it reads the same fact R816
already reads from a callee's body.

An argument hides a `@linear` value when it owns one and its type does not show it: a closure
that took one by `sink` (R816), or a binding given such a closure (D3). Its callee keeps the
parameter to one call when the callee is a function of the module whose body checks with that
parameter's value read as `@linear`: a `sink` parameter is then consumed on every path, by a call
or by passing it on to a parameter that keeps it in turn, and no parameter is copied, captured
with `let`, snapshotted or let out of the function (D2). Recursion is read as keeping it unless
some path shows otherwise. A contract clause's call is held to this as a body call is, so a
`requires` that passes the parameter to a function that copies it copies it too. A call that gives the argument to any other parameter is refused at
the argument: E428 when the body copies it, E412 otherwise, which includes an `inout` parameter,
a std or `extern` function, a method, a call through a function value and a function of another
module. `yan-check` asks the question by checking the callee's body once more with the parameter
seeded as `@linear` and comparing its diagnostics with the body's own, so the one linearity
analysis decides it.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1530

### D2: a hidden `@linear` value does not leave its function

Options: (1) let it be returned or stored, and track it in results and fields; (2) keep it in
its function, as R1339 keeps a fail-transparent closure, as a second-class value.

Option 1 needs the result type or the field type to say so, which is option 2 of D1. Option 2 is
chosen. A value that hides a `@linear` one and is returned, failed, stored in a record, a sum, a
tuple or a field, yielded, or given as a `break` or jump value is E412, at the same uses where
E426 reports a fail-transparent closure. Passing it to a call is D1's question; a `let` and a
`sink` capture keep it in sight (D3).

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1531

### D3: inside its function the fact travels with the value

A `let` or `var` given such a value by a bare move (`let k = g`) owns it, as one given
`Rhs::Move` already did, so a copy of `k` is E428 (R1483) and an unconsumed `k` is E412. A closure
literal that takes it by `sink` owns it (R816), and the closure's body must consume it on every
path of its own, by calling it or passing it on as D1 allows; a body that does not is E412 at the
capture. A `@linear` value whose own type says so keeps its rules: a function that takes one by
`sink` is where it is consumed (R443).

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1532

## Spec changes

- 4.6: two sentences after R816's, for D1 to D3.
- 4.2: the E428 sentence names a parameter its callee copies (R1530).
- 25: E412 and E428 name the new cases.

## Not in this RFC

- A function-type mark for a `@linear` closure (option 2 of D1) would let one be returned or
  stored and would make the fact part of a signature, which `yan semver` could then compare. With
  D1 a change to a body can turn a parameter that keeps its argument into one that does not,
  which breaks a caller that passes a `@linear` closure; `yan semver` does not report it yet.
- A `@linear` record through a type parameter: `dup[Handle](let h)` with a generic `dup` that
  copies its `let x: T` passes `yan check` at `59ad0c36`. D1 covers it only for a closure.
- Methods, trait functions and calls through a function value never keep such an argument here;
  reading a method's body as D1 reads a function's is a follow-up.
