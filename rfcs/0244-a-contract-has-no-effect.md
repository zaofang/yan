# 0244: A contract has no effect

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #3608, the spec's own rules on
  levels, and what Ada, SPARK, Eiffel and Dafny do.
- Rows: R1600 (D1), R1601 (D2), with their conformance cases in the same PR (case with row, #1025).

## Summary

8.4 and 8.5 say that a contract calls only functions with no capability other than `alloc`, and
that a predicate is pure. `yan check` held Yan Agent and Yan to it, since their clauses go into
helpers that take neither, but not Yan Core. There a clause could print, or write a variable that
the body then reads. This RFC gives the rule its error, E621.

## Evidence

- **What main does (#3608).** `requires noisy(cap io)` prints `effect` on the interpreter and in
  native code, and a loop `invariant noisy(cap io)` prints it at each head. `requires
  bump(inout c)`, where `bump` adds 100, leaves `c` at 100, and the same loop invariant leaves it at
  300 after two iterations. All pass `yan check`.
- **Why it is a wrong result.** 8.5 runs an `ensures`, `invariant` and `decreases` in `check` and
  not in `release`, and a proven `requires` in neither. "The build mode changes whether a check runs"
  (8.5 rule 2), so a clause with an effect makes a program print or compute different things by
  build mode.
- **Prior art.** SPARK requires the functions a contract calls to have no side effects. Eiffel
  (Meyer, *Object-Oriented Software Construction*, chapter 11) requires it of assertions because
  monitoring can be switched off. Dafny's specification expressions are pure. Ada 2012 leaves it to
  the programmer, and its Annotated Reference Manual warns of the case above.

## Decisions

### D1: a clause passes no capability but `alloc`

Options: (1) E301 at the argument; (2) a code of its own; (3) run the clause with its handlers
replaced by ones that panic.

E301 says that a capability is missing, and its fix adds a `uses`. Here the function has the
capability and must not use it, so the fix would be wrong. Option 3 finds the effect only when the
clause runs. Option 2 is chosen: E621 at the argument. `alloc` stays, as 8.4 says. The clauses are
`requires`, `ensures`, `decreases`, `cost` and the loop's `invariant` and `decreases`. An `example`
is a test that calls the function (8.4), so it passes what the function takes.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1600

### D2: a clause passes nothing `inout`

Options: (1) pass a copy, so that the write is lost; (2) refuse it.

Option 1 adds a copy that no source writes, against 4.2 (R769), and hides a mistake. Option 2 is
chosen: E621 at the argument, for an `inout` parameter or a `var` as for any other place. E403 says
that a binding is immutable, which such a one is not. A clause that needs a changed value calls a
helper that takes the value `let` and changes a `copy`. `sink` stays with R1518, which allows it for
a copy type, since such an argument changes nothing.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1601

## Open

D1 and D2 look at what the clause passes. Three effects are not seen there, and a release build differs
from a debug build with each (#4790): a change of an `Atomic` or a `Mutex`, which take `self` as `let`;
a call of a closure that uses a capability; and a write through a `Ptr` in a function the clause calls.
They need a fact about each function that a clause reaches, which its own RFC decides.

## Spec changes

- 8.4: one paragraph after R1518's.
- 25: E621.
