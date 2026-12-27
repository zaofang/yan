# 0212: Contracts read and never consume

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `e3de16d3`, the
  spec's own rules on levels and conventions, and the rule of Ada and SPARK, Eiffel, Dafny and
  Rust's contracts.
- Rows: R1518 (D1), R1519 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

A Yan Core contract is a call over the function's parameters, `out` and the `old_p` snapshots.
`yan check` never compared that call's argument conventions with its callee's, so a clause could
pass any of them `sink`: the callee then drops a value the function still owns, and the function
drops it again or reads it after. `ensures yes(sink old_f)` (#4286) drops the snapshot twice;
`ensures p(sink out)` frees the result the caller receives; `requires p(sink xs)` frees the
parameter before the body reads it. Separately, an `ensures` that reads a parameter the body
moved reads a moved-from value. This RFC makes a clause a read: no value of a type that is not
copy goes `sink` (a new E429), each argument follows its parameter's convention as in a body
(R1479, E427), and an `ensures` reads its parameters at each return, so a moved one is E401.

## Evidence

- **What main does.** Each program passes `yan check` at `e3de16d3`; the issue's program, with
  a `List[i64]` in place of the closure for the three others:

  | Clause | interp | `--opt` | cranelift | machine | `--ub` |
  | --- | --- | --- | --- | --- | --- |
  | `ensures yes(sink old_f)`, `f` a `sink` closure | 0 | 0 | 134, `malloc_consolidate()` | 0 | 101, `ub(8)` dropped twice |
  | `ensures yes(let old_f)`, `yes` takes `sink` | 0 | 0 | 134, the same | 0 | 101, dropped twice |
  | `ensures nonempty(sink old_xs)` | 0 | 0 | 139 (SIGSEGV) | 0 | 101, dropped twice |
  | `ensures nonempty(sink out)` | 0 | 0 | 139 | 0 | 101, dropped twice |
  | `ensures nonempty(sink xs)`, `xs` a `sink` parameter | 0 | 0 | 139 | 0 | 101, dropped twice |
  | `requires nonempty(sink xs)` | 0 | 0 | 139 | 2, not a List block | 101, `ub(2)` use through a freed allocation |
  | `ensures nonempty(let xs)` after the body passed `xs` `sink` | 0 | 0 | 0 | 2, machine fault | 101, `ub(8)` use of a moved-from local |

  The interpreter does not free, so it alone looks clean; the others show the duplicate.
- **Why.** `yan-check`'s contract pass checked only that an `inout` argument is a mutable place
  (E403, #3812); the convention checks of R1478 and R1479 and the move analysis ran on body
  calls alone. `yan-mir` passes a contract's operands by position and lets the callee own a
  `sink` one, while it still drops the snapshot after the clauses (`drop_olds`), the parameter at
  exit, and returns `out`.
- **The spec.** 8.4 says contracts are expressions in Yan's pure fragment and 3.5 marks `Expr`
  pure; 8.5 checks `ensures` in `check` but not in `release`, and trusts a proven `requires`
  without running it. A clause that consumed a value would move its ownership only in the
  builds that run it, so the drop that frees it would depend on the level. R1479 already says a
  Core value argument is `let` exactly when its parameter is, for every callee; nothing in 8.4
  exempts a contract. The surfaces never write such a clause: R1459's helpers take every value
  `let` and copy inside (`__post_grow_0(let old_xs)` calls `nonempty(sink _cp1)` on
  `copy old_xs`), and R1461 already makes a `post` read its names at each return, with E413 for a
  moved one in Yan Agent and Yan.
- **Prior art.** Ada 2012 (RM 6.1.1) evaluates `X'Old` into a constant on entry and makes it
  illegal for a limited type, which cannot be copied; SPARK requires the functions a contract
  calls to have no side effects. Eiffel (Meyer, *Object-Oriented Software Construction*,
  chapter 11) requires assertions to have no side effects because assertion monitoring can be
  switched off per class, the same argument as 8.5's levels. Dafny's specification expressions are
  pure, and `old(e)` is a value of the heap on entry. Rust's experimental contracts
  (`core::contracts::ensures`) hand the postcondition `&ret`, a borrow, never the value.
  Each lets a contract observe and none lets it consume.

## Decisions

### D1: a contract passes no owned value `sink`

Options: (1) give a `sink` argument in a clause a fresh copy, dropped by the callee; (2) refuse
`sink` of a value that is not copy, and hold the clause's arguments to R1479.

Option 1 adds a copy no source writes, against 4.2's "consumption is written" (R769) and E413's
rule that a heap copy is spelt `copy`, costs O(size) in every checked build, and cannot copy a
`@linear` value (R1483) at all. Option 2 is chosen. In a `requires`, `ensures`, `decreases` or
`cost` clause, a parameter, `out` or an `old_p` snapshot whose type is not copy (4.2 rule 2)
passed `sink` is E429, at the argument, whatever its parameter's convention; a copy type passes
`sink` as any copy does, so `decreases h(sink n)` on an `i64` stays (R1456). The clause's other
arguments follow R1478 and R1479 as a body call's do, so `let` to a `sink` parameter is E427. A
clause that needs a function taking such a value `sink` calls a helper that takes it `let` and
passes a `copy`, which is what the surfaces' helpers already do. An `example` calls the function
on values of its own and is not such a clause.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1518

### D2: an `ensures` reads its parameters at each return

In Yan Core, as R1461 says for a `post`, an `ensures` reads the parameters it names, outside
`out` and `old_p`, at each normal return of the body, before the return moves its value; a
parameter moved on a path to a return is E401, at its name in the clause, labelled with the
move. A `ret` inside a closure in the body is the closure's and reads nothing. The read is one
more use in the one move analysis `yan-check` owns (4.2, R769), not a second representation.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1519

## Spec changes

- 8.4: two paragraphs after the contract-language sentence, for D1 and D2.
- 25: E429.
