# 0195: invariant and decreases at run time

- Status: accepted
- Research: the spec text and probes below, on main 4dab6cdc, 2026-12-12 (#3519); decision issue
  filed with the implementing PR
- Rows: numbered in the implementing PR

## Summary

The 8.5 table says that at the default `check` level a loop `invariant` and a `decreases` measure
are checked at run time, and rule 3 forbids a silent ignore. Neither backend checks them: a Yan Core
`loop 'l invariant P` whose `P` fails runs on, and so does a function `decreases n` whose recursion
grows `n`. The spec defines where each is a prove-level goal (R1300 to R1302) but not where the run-
time check happens or how its panic names the clause. This RFC fixes both, so the check and the goal
are the same predicate at the same point.

## Evidence

- Spec on main 4dab6cdc: 8.5 table, `check` level: "`ensures`, `invariant`, `decreases`: runtime";
  rule 3 (no silent ignore); rule 4 (one violation path, kind `contract`, a payload naming the
  clause); R882 (a clause is named by the item hash and its position); R1300 to R1302 (the goals).
- Code on the same commit: `yan-interp` compiles a Core `loop` with no use of `invariants` or
  `decreases`, and its crate docs say `decreases` is not evaluated; `yan-mir` lowers `loop` the same
  way and skips `Contract::Decreases`. Probes: a Core loop whose `invariant` fails on the third
  iteration exits 0 on both backends; `def f(n: int) -> int` with `decreases n` that calls `f(n + 1)`
  until a bound exits 0.
- Dafny and SPARK, which this design follows for loop contracts (8.5), place a loop invariant check
  on entry to the loop and after every iteration, and check a variant (SPARK `Loop_Variant`,
  Dafny `decreases`) by comparing its value at the end of an iteration with its value at that
  iteration's start (SPARK RM 5.5.3; Dafny reference manual, "Loop Specifications"). The step this
  RFC chooses is the same pair of points R1301 and R1302 already use for the goals.

## Decisions

### D1: where the checks run

Options: (a) check only what R1301 and R1302 make goals, at the same points; (b) check an invariant
also after the loop exits; (c) check a function measure at every call reached through any cycle.

(b) adds nothing: the exit is reached from the head, where the invariant was just checked, through
the loop condition alone. (c) needs the call graph at run time and would check calls that R1302 does
not make goals. (a) keeps one predicate per point for the prover and the backends, so a proven goal
is exactly a check that can be erased (8.5).

Decision (a), under standing acceptance (#2437):

- A loop `invariant P` is checked each time control reaches the loop head, before the body: on entry
  and after every edge back to it (the end of the body and each `continue` to the loop).
- A loop `decreases M1, ..., Mk` evaluates the measure at the head of the body, after the
  invariants, and checks every `Mi >= 0`. At each edge back to the loop it evaluates the measure again
  and checks that it is lexicographically smaller than the value at that iteration's head.
- A function `decreases M1, ..., Mk` is evaluated on entry, after the `requires`, and every `Mi >= 0`
  is checked. At each call of the function by name in its body, the measure of the arguments,
  evaluated before the call, must be lexicographically smaller than the value on entry.
- Each component is an integer. A failed check panics with kind `contract`.

### D2: how the panic names the clause

R882 names a clause by its zero-based position among the item's `requires` and `ensures` (and, in
the code, `cost`) clauses. Options: (a) number loop and measure clauses in one source-order list with
those clauses; (b) number them after the item's existing clauses.

(a) renumbers the `ensures` of every function that writes `decreases` before it, which changes
recorded panics and replay buffers for programs that do not change. (b) keeps every existing number.

Decision (b): the function's `decreases`, then each loop's `invariant` clauses and then its
`decreases`, in source order, take the positions after the item's other clauses. The payload holds
the numeric free variables of the clause as for any contract (R883).

### D3: measures that are not integers

The lenient reader infers `decreases p` for structural recursion over a parameter of a sum type (N05),
and a written measure may name a list or a record. Options: (a) reject such a measure at run time;
(b) order such values structurally at run time; (c) leave a measure with a non-integer component
unchecked at run time, as R1302 already leaves it unproven.

(a) breaks every N05 program that runs today. (b) needs a well-founded structural order on values
that the language does not define, and checking a sub-term relation at each call is as costly as a
copy of the argument. (c) keeps those programs running and adds no rule beyond D1.

Decision (c): a measure with any component that is not an integer is not checked at run time. A
`bigint` component is checked by the interpreter; native code does not support it yet and refuses it
with a diagnostic (gap issue).

## Spec changes

- 8.5: the run-time points of D1 and the numbering of D2, beside rule 4.
- 8.2: R882 names the loop and measure clauses by D2.
- 8.5: a measure with a component that is not an integer is not checked at run time (D3).
