# 0177: Clause form needs a parameter

- Status: accepted
- Research: the probes in this RFC's PR at main 27c6b13, 2026-12-10 (#3255)
- Rows: R1424

## Summary

A Yan block body whose first line has a top-level `->` is read in clause form (15.2, R460), and 15.3
defines the match a clause body stands for on one parameter and on several, not on none. A function
with no parameters whose block body begins with a lambda, as in

```
mk() -> ((int) -> int) =
  (i) -> i + 1
```

was read as one arm matching the unit value against the pattern `(i)`, so `i` was `()` and the arm
failed with a type error far from the cause (`E201 ... "+" between "()" and "int"`, #3255). The same
lambda on the header line, after another statement, or in parentheses is the body's value. This
RFC makes the missing case explicit: a function with no parameters has no clause form, and such a
line is a syntax error with a fix.

## Prior art

- **Haskell, OCaml, Erlang.** Pattern clauses are equations on a function's arguments; a definition
  with no arguments has no clauses to choose between (Haskell `f = \i -> i + 1` is a value binding,
  Erlang's `f() -> fun(I) -> I + 1 end.` has one head with an empty argument list).
- **Yan Agent.** Has no clause form (R426); a lambda is always written as an expression.

## Decisions

### D1: a function with no parameters has no clause form

Options: (a) read the first line as a statement when the function has no parameters, so the lambda
is the body's value; (b) keep the arity-independent rule of R460, under which the line is an arm,
and report it; (c) leave it as is. (c) leaves an undefined case of 15.3 and a misleading type error.
(a) makes the reading of one line depend on the parameter list, and the same line changes meaning
when a parameter is added later, so a working function would silently become a match. (b) keeps one
reading of the line, gives the error at the cause (practice 13, fail loud) and points to the
spelling that works at every arity, the parenthesized lambda, which is also what the formatter
prints for a lambda that ends a block (R464).

- Decision: (b), under standing acceptance (#2437), 2026-12-10. A first body line with a top-level
  `->` in a function with no parameters is E100.
- Row: R1424

### D2: the fix parenthesizes a one-line lambda when the function returns a function

When the declared result is a function type and the body is that one line, the E100 carries an
auto fix that wraps the line in parentheses, making the lambda the body's value. Otherwise no fix is
offered, because the author's intent is not known. The decision is made on the syntax of the
signature, so the parser needs no types.

- Decision: as proposed, under standing acceptance, 2026-12-10.
- Row: R1424

## Non-goals

A function with parameters keeps R460: its first body line with a top-level `->` is an arm, as
before, and a lambda there is written in parentheses. Changing that would need the parser to read
types, which R460 rules out.

## Spec changes

15.3 (Clause form).
