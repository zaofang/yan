# 0202: Freeze of the RawCell holders

- Status: accepted
- Research: spec 6.2 (std builds `Cell`, `Atomic`, `Mutex`, `RwLock`, `Once` and `Lazy` on
  `RawCell`), 6.4 (`Freeze`: no `RawCell` is reachable), R436, R1041, R1323; probes on main
  bca83627, 2026-12-19 (#2372, evidence from #2752 / PR #2756)
- Rows: R1481 (D1, D3), R1482 (D2)

## Summary

6.4 defines `Freeze` as "no `RawCell` is reachable", and R1041 and R436 make sharing a value that
is not Freeze between tasks a `nondet` site (E709). The type facts marked only `Mutex` as not
Freeze, so an `Atomic`, a `RwLock` or a `Once` shared by two `par` branches needed no
`uses nondet`, although what the branches observe can depend on the schedule. This RFC makes the
facts follow 6.4, excepts a `Lazy`'s own cell, and states which of E417 and E709 a shared value
that is neither Sync nor Freeze gets.

## Evidence

- `Once`: two branches calling `get_or_init` with different initializers keep whichever value is
  published first, and a branch calling `o.get()` beside one that initializes `o` returns `None`
  or the value: `yan run --ub --seed N` prints `7` or `14` for a program that sums the two (#2752).
- `Atomic`: R436 names it as Sync but not Freeze state that needs `uses nondet`, and
  `atomic_par_counter` already declares it.
- `Lazy`: R1323 makes a top-level `Lazy` reachable from every task with no capability but
  `alloc`. Its one initializer is fixed when the `Lazy` is made, and a task that forces it while
  another runs the initializer waits for the result, so every task reads the same value whatever
  the schedule. `lazy_forced_by_par_arms` shows two branches forcing one local `Lazy`.
- A user record named `Cell` (`pct_lost_update`) was given the std `Cell`'s facts, because the
  facts matched the last path segment before looking for a declaration.

## Decisions

### D1: `Cell`, `Atomic`, `RwLock` and `Once` are not Freeze

As 6.4 says. Sharing an `Atomic`, a `RwLock` or a `Once` between `par` branches, or capturing one
in a closure passed to a `par` parameter, needs `uses nondet` (E709), as a `Mutex` does. The seven
cases that shared a `Once` between branches without it now declare `uses nondet`.

The alternative, exempting a `Once` whose every use is `get_or_init` with one initializer, would
need the checker to prove that all uses agree; it is not taken, so the rule stays the one 6.4 and
R1041 state.

- Decision: accepted under standing acceptance (#2437), 2026-12-19
- Row: R1481

### D2: a `Lazy` is Freeze when its value is

A `Lazy[T]` is Freeze iff `T` is: its own cell holds the result of the one initializer, which every
task reads after it has run (R1323), so it is not schedule-dependent state. A `Lazy` of a value that
is not Freeze, such as `Lazy[Atomic[int]]`, is not Freeze. The 6.4 table row reads "no `RawCell` is
reachable (Rc and Arc counts, and a `Lazy`'s own cell, excepted)".

- Decision: accepted under standing acceptance (#2437), 2026-12-19
- Row: R1482

### D3: a shared value that is not Sync is E417, not E709

A value two branches share that is not Sync is already an error (E417, R1066); E709 is reported
only for one that is Sync and not Freeze, as R436 says ("captures Sync but non-Freeze state").
A `Cell` shared by two branches stays E417 alone. No spec text changes.

### D4: a declared type is never a builtin of the same name

The facts of the std handles (`Rc`, `Weak`, `MutexGuard`, `Actor`, `Cell`, `Mutex`, `Lazy`, `Once`,
`Atomic`, `RwLock`, `Arc`) apply only to a type with no declaration of that name. A bug fix; no spec
text changes.

## Spec changes

6.4: the `Freeze` row of the table (D2), and a sentence after it naming the RawCell holders that
are not Freeze and the `Lazy` exception (D1, D2).
