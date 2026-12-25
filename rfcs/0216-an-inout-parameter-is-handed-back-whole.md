# 0216: An `inout` parameter is handed back whole

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `ef24d7ed`, the
  spec's own rules on `inout`, moves and drops, and the rule of Swift, Hylo and Rust.
- Rows: R1527 (D1), R1528 (D2), R1529 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

The caller of a function with an `inout` parameter reads the callee's final value back (4.1),
on a failure too (R765). The spec never said whether the callee may move that value out, and
`yan check` treated the parameter as neither owned nor borrowed: a `sink` argument moved it, but
`move`, a constructor field, `ret` and a field taken out of it did not, and no exit asked whether
it was still there. Drop elaboration dropped its old value at every assignment, moved or not.
So the program of #4290, which moves the parameter and assigns it a new list before `ret`,
crashes natively, and one that never assigns it passes `yan check` and hands the caller a freed
list. This RFC lets the body move the parameter whole as it moves an owned local (D1), makes each
exit hand it back, so one moved there is E401 (D2), and refuses a field moved out of it (D3).

## Evidence

- **What main does.** Each program is `take(inout xs: List[i64])` called on a one-element list,
  at `ef24d7ed`; every one passes `yan check`.

  | Body of `take` | interp, `--opt` | cranelift | machine | `--ub=deny-leaks` |
  | --- | --- | --- | --- | --- |
  | `eat(sink xs)`, then `xs = std.list.new[i64]()`, `ret n` (#4290) | 1 | 139 | 1 | 101, `ub(8)` moved-from local |
  | the same, with `ensures empty(let xs)` | 1 | 139 | 1 | 101, `ub(8)` |
  | the same, assigning on both arms of an `if` | 1 | 139 | 1 | 101, `ub(8)` |
  | move and assign in each turn of a loop | 3 | 139 | 3 | 101, `ub(8)` |
  | move, assign, `fail` | `no` | 139 | `no` | 101, `ub(8)` |
  | `let ys = move xs`, `eat(sink ys)`, then `xs` assigned | 1 | 139 | 1 | 101, `ub(8)` |
  | `eat(sink xs)`, `ret n`, never assigned | 1, and the caller's list still has length 1 | 139 | fault, not a List block | 101, `ub(8)` |
  | assigned on one arm of an `if` only, the other arm taken | 1, length 1 | 139 | fault | 101 |
  | `eat(sink xs)`, then `fail` or a failing `?` | `no`, length 1 | 139 | fault | 101 |
  | `ret xs` | 1 | 139 | 1 | 101, dropped twice |
  | `let ys = move xs`, then a read of `xs` | 1 | 139 | fault | 101 |
  | `move p.a` of `inout p: P`, then `p.a = ...` | 1 | 139 | 1 | 101 |
  | `match o { Some { value: v } => eat(sink v) }`, `inout o` | 1, then 1 again | 139 | fault | 101 |
  | a closure `fn [](inout ys: List[i64])` that moves `ys`, never assigned | the caller's list has length 1 | E017 | E017 | E017 |

  A `sink` argument after the move was already E401, and `become` of the parameter after the
  move too; a field written after a move out of a local is E401 (4.2).
- **Why.** `yan-check`'s `owns` counted `let`, `var` and `sink` bindings, so a consumption other
  than a `sink` argument released an `inout` parameter without moving it, and a field moved out
  of one was never tracked. No exit read it. In `yan-opt`, drop elaboration (`drops.rs`) emitted
  `drop xs` before every whole assignment to an `inout` parameter ("an `inout` parameter always
  owns one"), and the owned fact (`owned.rs`) did not model the parameter at all, so the old value
  was freed twice where the body had moved it. The interpreter frees nothing, so it alone looked
  clean on the programs that refill; on those that do not, it handed the caller the stale value.
- **The spec.** 4.1's table: the caller's variable "holds the callee's final value"; R765: on a
  failure too. 4.2: a non-copy value leaves its local only by `move`, `sink`, `ret`, a field or a
  capture (R769), and `yan-check` owns one analysis of moves per function and place. Fields move
  out of an owned local only, never through a view (SQ13). Nothing says what an `inout` parameter
  is to that analysis.
- **Prior art.** Swift's `consume` (SE-0366) applies to an `inout` parameter, which must be
  reinitialized before the function returns or throws. Hylo's `inout` parameters are checked by
  definite initialization: the callee may move the value out and must leave it initialized on
  exit (Racordon et al., "Implementation strategies for mutable value semantics", JOT 21(2),
  2022). Rust refuses a move out of `&mut T` (E0507) and offers `mem::replace` and `mem::take`,
  which move out and refill in one step, and it refuses a move of a field behind `&mut` the same
  way. Swift's `consume` takes a whole binding, not a stored property.
- **The surfaces.** Yan Agent and Yan never produce the shape: their elaborator copies a `var`
  parameter passed `take` (`let _cp1: List[i64] = copy xs`). It comes from hand-written Core.

## Decisions

### D1: an `inout` parameter moves as an owned local does

Options: (1) refuse every move out of an `inout` parameter, as Rust does; (2) let the body move it
whole as it moves an owned local, provided it is whole again at each exit (D2).

Option 1 rejects a program every engine but cranelift already runs, and the take-and-refill
idiom it needs is what Swift and Hylo allow. Option 2 is chosen. In the body, an `inout`
parameter of a type that is not copy is moved by a `sink` argument, `move`, a constructor field,
a tuple part, a jump argument, `ret` or a `sink` capture, as an owned local is (4.2); a later read
is E401; a whole assignment gives it a value again. The function owns the value it was handed
until it moves it: an assignment drops the old value only where the parameter still holds one,
and where it was moved on some paths only, the paths that kept it drop it before they meet. No
exit drops it. R1520 and R1521 hold for it as for any owned place.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1527

### D2: each exit hands it back

Options: (1) hand it back only at `ret`; (2) at every exit that returns to the caller.

R765 hands the parameter back on a failure, so option 1 lets a `fail` return a freed value.
Option 2 is chosen. Each exit of the body that declares the parameter, a closure body for its own
parameters included, reads it whole: a `ret` after the returned value is taken, a `fail`, the
failing edge of `?` and a `become`. One that may have been moved there is E401 at the exit, with
the move labelled. So `ret xs` of the parameter itself is E401 (return `copy xs`).

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1528

### D3: no part of it moves out

Options: (1) let a field move out, tracked per field, with the caller handed back a value only
once every field is filled again; (2) refuse a field moved out of an `inout` parameter (E413).

4.2 already makes a write of a field moved out of a local E401, so under option 1 only a whole
assignment would fill the parameter again, and drop elaboration would need a remainder of a
parameter, which it does not have ("Not covered yet: overwriting a field"). Rust and Swift refuse
the same move. Option 2 is chosen: a field or payload moved out of an `inout` parameter, by
`move p.f` or through a name a `match` or projection binds on it, is E413, whose message says to
move the whole parameter and assign it again, or to copy the part. A copy field is copied, not
moved, and stays legal.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1529

## Spec changes

- 4.1: one paragraph after R765, for D1, D2 and D3.
- 4.2: the partial-move sentence names an `inout` parameter among the places no field moves out of.

## Not in this RFC

- A body that ends without `ret` passes `yan check` and fails on every engine ("function body
  ended without `ret`" on the interpreter, `panic(unreachable)` natively), whether or not it has
  an `inout` parameter. It is no exit D2 reads at.
- A moved-on-some-paths `inout` parameter of a type with an observable drop (a custom `Drop`) has
  no drop flag: drop elaboration refuses it (`not supported yet`) rather than run the drop early.
- `become` with `inout` parameters and closures with `inout` parameters are E017 natively, as
  before.
