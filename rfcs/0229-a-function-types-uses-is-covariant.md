# 0229: A function type's `uses` is covariant

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #4395, decision #DECISION
- Research: no study (no Claude Doc). The evidence is the runs below, at the #4392 fix `9f11d57f`,
  the spec's own rules on function types (R815, R1025, R1042, R1291, R1506, R1526) and the three
  effect systems cited under D1.
- Rows: R1555 (D1), R1556 (D2), with their conformance cases in the same PR (case with row, #1025).

## Summary

#4392 made a call of a function value pass the capabilities its type names in `uses` from the
caller's scope. Nothing compared `uses` when such a value was passed or bound, so a value whose
type uses `io` could be handed to `quiet(let f: Fn(let Str) -> Unit)`, and `quiet`, which declares
nothing, ran `io`. A closure that captures `io` was also accepted at a function type that says
`uses none`, which 7.2 says forbids every capability. This RFC makes `uses` part of the function
type and covariant, E201 where it does not fit (D1), and has `uses none` at a binding or parameter
forbid every capability a closure there captures, E301 (D2). Yan Core only: the surfaces cannot
spell `uses` in a function type yet (E017).

## Evidence

- **What the base does.** `yan check` at `9f11d57f`, Yan Core, `h: Fn(let Str) -> Unit uses io`:

  | Program | base | this RFC |
  | --- | --- | --- |
  | `quiet(let h)`, `quiet(let f: Fn(let Str) -> Unit)` | accepted, `quiet` runs `io` | E201 |
  | `let g: Fn(let Str) -> Unit = h`, then `quiet(let g)` | accepted | E201 at the `let` |
  | `let g: Fn(let Str) -> Unit uses none = h` | accepted | E201 |
  | `ret h` from a function returning `Fn(let Str) -> Unit` | accepted | E201 |
  | `std.list.append[Fn(let Str) -> Unit](inout xs, sink h)` | accepted | E201 |
  | `k(let h)`, `k: Fn(let Fn(let Str) -> Unit) -> Unit` | accepted | E201 |
  | `g: Fn(let Fn(let Str) -> Unit) -> Unit` where `Fn(let Fn(let Str) -> Unit uses io) -> Unit` is expected | accepted | E201 |
  | `h` at `uses io`, `uses io, nondet`; a pure value at `uses io` or `uses none` | accepted | accepted |
  | a closure capturing `io` bound at `Fn(let Str) -> Unit uses none` | accepted | E301 |
  | the same closure bound plain, then rebound at `uses none` | accepted | E301 |
  | the same closure passed to `strict(cap io: Io, let f: Fn(let Str) -> Unit uses none)` | accepted | E301 |
  | a closure capturing nothing at `uses none` | accepted | accepted |

  No conformance case changes result, and `yan check` over the tracked `.yag`, `.yn` and `.yir`
  files of `selfhost/`, `examples/` and `crates/yan-std/lib` reports the same diagnostics before
  and after: the elaborator writes no `uses` in a function type, and std declares none.
- **How the spec treats the other parts of a function type.** Every effect a function type
  carries is already compared at the binding by subtyping: the kinds `par` below plain below
  `once`, parameters contravariant and the result covariant (R815, R1291, E328); the failure is
  covariant, a value with `fail` where none is written is E201 (R1506); a callee that may wait
  passed where a no-wait function type is expected is E201 (R1042). `uses` is the one part of
  the type that was read at a call (#4392) and never compared.
- **Koka.** A function type carries its effect row, `(a) -> <console> ()`, and `total` is the
  empty row; a function with `console` does not unify with one expected to be `total`, a type
  error at the argument (Leijen, "Koka: Programming with Row-Polymorphic Effect Types", MSFP
  2014).
- **Java.** A lambda body that can throw a checked exception its target function type's `throws`
  clause does not allow is a compile-time error (JLS 21, 11.2.3), and an overriding method may not
  throw a checked exception the overridden one does not declare (8.4.8.3): the declared effect of
  a function type bounds every value of it.
- **Scala capture checking.** `A -> B` is pure, `A ->{io} B` may use `io`, and subcapturing
  orders them: `A -> B <: A ->{io} B <: A ->{io, net} B`, never `A ->{io} B <: A -> B`
  (Boruch-Gruszecki, Odersky, Lee, Lhoták and Brachthäuser, "Capturing Types", TOPLAS 2023).

## Decisions

### D1: a function type's `uses` is covariant

A call of a function value passes the capabilities its type names in `uses` (R1025, #4392), so
`uses` is part of the function type and covariant, as its failure and its may-wait bit are. A
value whose type names a capability stands only where the expected function type names it too;
`uses none` and no `uses` name none. A function value bound, assigned, passed, returned or given
to a std callee where a function type that does not name one of its capabilities is expected is
E201, with parameters contravariant and the result covariant at any depth. A closure literal's own
`uses` is what it captures, checked where it goes (R1025), so only its parameters and result are
compared by `uses`.

Options weighed:

- (A) E201 at the binding: `uses` is part of the type, one comparison with the kinds of R815 in
  the one place that compares function types (practice 12). Matches R1042 and R1506, Koka's
  rows, Java's `throws` and Scala's subcapturing. Chosen.
- (B) A value whose type names `uses io` holds `io` under R1526, so E301 at the argument. It puts
  one fact in two records, the type and the holdings, and makes `ret h` at a function type that
  names `io` E306, though a value of that type cannot run `io` unless its caller passes it.
  Rejected.
- (C) Leave `uses` uncompared. A callee runs a capability it never declared. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27, decision issue #DECISION
- Row: R1555

### D2: `uses none` at a function type forbids every capability a closure there captures

A closure bound at a function type with `uses none`, and a value that may hold one (R1525) bound,
assigned or passed to a parameter of such a type, may capture no capability: each capability it
captures, by name, by passing one in its body or through a value it captures, and each one it
gains later, is E301 at the binding or the argument, whatever the callee declares, as a capture
its callee does not declare is (R1025, R1526). A plain function type or one with `uses` names
keeps R1526: what its closure captures is checked at each callee it reaches.

Options weighed:

- (A) E301, read from the holdings the binding already keeps, with the check redone when it
  gains more (R764). 7.2's "`uses none` forbids every capability" holds at every binding. Chosen.
- (B) E201: the captures are not part of the literal's type, and a closure bound plain may hold
  them, so a type mismatch would name something the type does not say. Rejected.
- (C) Read `uses none` as no `uses`. It contradicts 7.2. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27, decision issue #DECISION
- Row: R1556

## Spec changes

- 7.2, after R1042's paragraph: D1.
- 7.2, after "`uses none` forbids every capability, including `alloc`": D2.
