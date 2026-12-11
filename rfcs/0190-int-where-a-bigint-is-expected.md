# 0190: An int where a bigint is expected reads as bigint(x) in Yan Agent

- Status: draft
- Research: "Why AI first drafts of yan fail, and what closes the gap" (Claude Doc, 2026-12-11), on the R567 first drafts of 2026-12-09 (main 9a2b141, `bench/r567/results/s1-live-2026-12-09`, #3182), replayed at main 3441bcb; #3202
- Rows: filled in when accepted

## Summary

Python has one integer type, so models write `b: bigint = base` with `base: int`, or mix an `int`
and a `bigint` in one expression. Section 3 rules out implicit widening, so each is a type error.
The conversion is lossless: every `int` value is a `bigint` value. Yan Agent's lenient reader
already reads an `int` variable where a `float` is expected as `float(x)` (R833), which can round;
widening to `bigint` cannot. This RFC adds the lossless case to the lenient reader. Yan and
`--strict` keep the section 3 rule.

In the 2026-12-09 R567 run, MBPP 724 (qwen) failed only on `b: bigint = base`; with `bigint(base)`
written in, the draft compiles and passes on main 3441bcb. Integer and `bigint` friction lost 10 of
the 67 first drafts in that run; RFC 0182 (being built in #3558) covers four, `bigint.to_str` and
the interpreter's `bigint` comparison one each (#3566), and this RFC one.

## Prior art

- **Python.** One arbitrary-precision `int`; the question never comes up.
- **Rust, Go.** No implicit widening between integer types, including to a big integer. Yan
  matches them and keeps doing so in strict mode.
- **C#, Java.** Implicit widening exists where it is lossless (`int` to `long`, `int` to
  `BigInteger` in C#), and is refused where it can lose information.
- **Yan Agent precedent.** The `int` to `float` reading (R833) is already accepted, and it is the
  lossy direction.

## Decisions

### D1: widen an `int` variable to `bigint` in Yan Agent

Where a `bigint` is expected (an annotated binding, an argument, a return, a field) and an `int`
value is given, or where a binary operator has one `int` and one `bigint` operand, the lenient
reader reads the `int` as `bigint(x)`. The canonical form shows the call. The exponent of `**` and
the amount of `<<` and `>>` are counts, not values: `b ** n` and `b << n` with `b: bigint` and
`n: int` are already well typed and stay as written, while `b + n`, `b * n`, `b == n` and the other
mixed operators widen `n`. Narrowing (`bigint` to `int`) stays explicit, checked as RFC 0182 decides.

Options weighed:

1. **No change.** Keeps one rule everywhere; costs drafts that have no real error.
2. **Implicit widening in Yan too.** Contradicts section 3 and Rust-style explicitness for human
   code; not needed for the agent case.
3. **Lenient reader only (recommended).** Lossless, visible in the canonical form, and the same
   mechanism as the existing `int` to `float` reading.

- Decision: (pending)
- Row: (R number once accepted)

## Spec changes

Section 14 (lenient reader table) and a cross-reference in section 3's widening paragraph.
Conformance: a Yan Agent case for each position (binding, argument, return, mixed operator) and a
`--strict` case that keeps the error.
