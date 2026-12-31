# 0248: A contract clause is checked as an expression

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #4300, #4622 and #4591, and the
  rules that Yan Core already has for a body.
- Rows: R1609 (D1), R1610 (D2), with their conformance cases in the same PR (case with row, #1025).

## Summary

Yan Core checks what a contract clause passes and consumes, but not what it says: a name that does not
exist, a call with the wrong number of arguments and a `requires` that is an integer all pass
`yan check`. This RFC checks a clause as a body's expression is checked. It also gives E200 to every
read of a name that names nothing, in a body as in a clause.

## Evidence

- **What main does (#4300).** Of 27 clauses that I wrote for this, 18 are wrong, and main accepts all
  18. Most then stop `yan run` with `not supported yet`. `requires n` with `n: i64` is taken as true
  by the interpreter and stops the native compiler with an internal error.
- **Names in a body (#4622, #4591).** `let a: i64 = nothere` passes the check, and `yan run` refuses it.
- **The surfaces.** Yan and Yan Agent type a contract before they lower it, so no program written in them
  changes.
- **Prior art.** Dafny, SPARK, Eiffel, C++26 and Move resolve and type a contract as an expression in the
  function's scope, and ask for a boolean (C++26 converts to `bool`).

## Decisions

### D1: a clause has the scope of its function and the type its kind asks for

1. Leave clauses to the backends, and give each a good message. An unused function, or a clause that a
   build mode drops, is then never checked.
2. Check a clause as an expression of the body (recommended).

Option 2, as recommended. The scope is the function's parameters, and in an `ensures` also `out` and
the `old_p` of each parameter `p`. A loop's clauses and an `assert` have the scope they stand in.

What a clause's value is:

- `requires`, `ensures`, `invariant`, `assert` and an `example` that does not expect a panic: a `bool`,
  as the condition of an `if` is (R1557).
- A bound of `cost`: an integer, as R610 says.
- `decreases` and an `example` that expects a panic: any type. A measure that is no integer is allowed
  and not checked at run time (RFC 0195 D3), and the value of such an example is never used (R1337).

A clause has nowhere to hand a failure, so a call that can fail is E315, as a bare call of one is in the
surfaces (R1199). Yan Core could end the function with that failure instead, but a contract would
then add a failure that the signature does not show, in some build modes only.

`old_g()` on a function value is a call of the snapshot (R1523), which no backend had. Both now have
it, so the check has nothing to refuse.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1609

### D2: a read of a name that names nothing is E200

An assignment and an `inout` argument have this rule (#4619). A read has not, and 3.5 is silent on it.

1. Clauses only.
2. Every read (recommended): one rule for a name, wherever it stands.

Option 2, as recommended. A path that begins with a type, a trait, a module's item or `std` names an
item, even where no backend has that item as a value yet; that part of #4591 stays open.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1610

## Spec changes

- 3.5: a paragraph for R1610 beside the one on conditions (R1557).
- 8.4: a paragraph for R1609 before the one on R1518.
- 25: E315.
