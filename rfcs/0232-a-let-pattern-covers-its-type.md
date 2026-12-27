# 0232: A `let` pattern covers its type

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #4422
- Research: no study (no Claude Doc). The evidence is the runs below, on the #4420 fix
  (`yan check`, `yan run` on the interpreter and on Cranelift), the spec's coverage rules (R1545,
  R1546), what both surfaces accept in a `let`, and how other languages treat a refutable binding.
- Rows: filled in when numbered, with the conformance cases in the same PR (case with row, #1025).

## Summary

A Yan Core `let` or `var` pattern is of its declared type (R1560), but nothing says it must
match every value of that type. A refutable one, such as `let Some { value: x }: Option[i64] = o`,
passes `yan check`, and both backends panic `unreachable` at the `let` when the value is another.
This RFC makes a `let` or `var` pattern irrefutable for its declared type, decided by the
coverage check a `match` already has (R1545), E503 at the pattern otherwise (D1).

## Evidence

- **What the base does.** Yan Core, on the #4420 fix:

  | Program | check | interpreter | native | this RFC |
  | --- | --- | --- | --- | --- |
  | `let Some { value: x }: Option[i64] = o`, `o` is `None` | accepted | panic(unreachable) | panic(unreachable) | E503, does not cover None |
  | `let A { n: k }: S = s`, `sum S { A { n: i64 }, B }` | accepted | panic(unreachable) | panic(unreachable) | E503, does not cover B |
  | `let (a, 0): Tuple(i64, i64) = t` | accepted | panic(unreachable) | panic(unreachable) | E503, does not cover `(_, 1)` |
  | `var true: bool = b` | accepted | panic(unreachable) | panic(unreachable) | E503, does not cover `false` |
  | `let (c, Some { value: d }): Tuple(i64, Option[i64]) = u` | accepted | panic(unreachable) | panic(unreachable) | E503, does not cover `(_, None)` |

  No conformance case changes result, and `yan check` over the tracked `.yag`, `.yn` and `.yir`
  files of `selfhost/`, `examples/` and `crates/yan-std/lib` prints the same output before and
  after.
- **The spec.** No row says a Core `let` pattern is irrefutable. R1545 checks every `match` on a
  named scrutinee with the usefulness check of Maranget (2007), and E503 names a sum's missing
  variants or one witness value. R1558 says the surfaces' `let P = e else d` lowers to a
  `match`, so the refutable form never reaches a Core `let`.
- **What the surfaces do.** Yan's `let` takes a name, `_` or a tuple of them, all irrefutable;
  any other pattern is E017 ("this pattern binding"), and a refutable one is written
  `let P = e else d` (15, R374, R464). Yan Agent destructures only tuples (`a, b = e`). So
  every `let` either surface writes covers its type, and the rule rejects no surface program.
- **Other languages.** Rust rejects a refutable local binding (E0005, "refutable pattern in local
  binding: `None` not covered") with the same usefulness check as its `match` (E0004), and
  points to `let ... else` and `if let`. OCaml reports `let Some x = o` with warning 8, the
  warning of a non-exhaustive `match`, and F# with FS0025, likewise its `match` warning. GHC
  reports it with `-Wincomplete-uni-patterns`, in `-Wall` since 9.2. Swift has no refutable
  `let` outside `if case` and `guard case`.

## Decisions

### D1: a `let` or `var` pattern covers every value of its declared type

A Yan Core `let` or `var` pattern matches every value of its declared type, as the one case of
a `match` on it would cover the type (R1545, R1546): the coverage check of a `match` on a
scrutinee of that type decides it, with the pattern as the only case. One that leaves a value
unmatched is E503 at the pattern, naming a sum's missing variants or one witness value as R1545
does. A pattern that is E201 already (R1560) is not checked again, and a declared type whose
values the module cannot name is not checked, as a `match` on it is not.

Options weighed:

- (A) E503 at the pattern, through the coverage computation `match` uses. One fact, one
  computation: the check is the one-case `match` the backends already run, whose fall-through
  is the `unreachable` they reach. OCaml and F# report it with their `match` diagnostic. Chosen.
- (B) A new code for a refutable binding, as Rust's E0005 beside E0004. It would split one
  computation over two codes with the same witness, and the catalogue's E503 ("non-exhaustive
  match") already covers a one-case match. Rejected.
- (C) E201. The pattern is of the declared type (R1560); a value of the type it does not match
  is a coverage fault, not a type mismatch. Rejected.
- (D) Leave it unchecked. Both backends panic `unreachable`. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: filled in when numbered

## Spec changes

- 3.5, Rules on the grammar, after R1560: D1.
