# 0182: `int` and `abs` of a `bigint`

- Status: accepted
- Research: the R567 live rerun first drafts (main 9a2b141, 2026-12-09, `bench/r567/results/s1-live-2026-12-09`, #3182), rechecked at main f79e150, 2026-12-11 (#3202)
- Rows: R1439

## Summary

`int(x)` takes a `float` (truncating, R1384) and every fixed-width integer type (lowered to
`checked_as[int]`), but not a `bigint`: `int(b)` was E201 (`int` does not take a `bigint`), and
`b.checked_as[int]()` does not exist either, so a `bigint` result could not come back to `int` at
all. `abs(b)` was E201 too, though `abs[T: Num]` (17.2) covers every other integer type. In the
R567 rerun these are 5 of the E201 diagnostics on the tasks the Yan Agent arm lost: four drafts
compute in `bigint` to avoid overflow and return `int(result)` (ncr_modp, checked_add, area,
make_ids), and one takes `abs` of a `bigint` (power_base_sum). This RFC gives both the meaning they
have on the other integer types.

## Prior art

- **Python.** `int(x)` of an `int` is the value; `abs` of an `int` is exact. Python has one integer
  type, so there is no range to check.
- **Rust.** `i64::try_from(big)` (num-bigint `TryFrom<BigInt>`) fails outside `i64`; `BigInt::abs`
  is exact. **Java.** `BigInteger.longValueExact()` throws `ArithmeticException` outside `long`;
  `BigInteger.abs()` is exact. **C#.** `(long)bigInteger` throws `OverflowException` outside `long`.
- **Yan.** `int(x)` of a sized integer is already `checked_as[int]` (R1112 range rule), and
  `float(x)` takes every integer type, `bigint` included (R1396). Every failed conversion into `int`
  panics with kind `overflow` (R1384).

## Decisions

### D1: `int(x)` of a `bigint` is `checked_as[int]`

Options: (a) `int(x)` of a `bigint` is the value when it fits `int`, else a panic with kind
`overflow`; (b) wrap to 64 bits; (c) saturate; (d) keep E201 and add `checked_as[int]` on `bigint`
only. (b) and (c) give a wrong number silently, which Java's `longValueExact`, C#'s explicit
conversion and Rust's `TryFrom` all refuse; Yan's `int` is a checked integer (14.1). (d) leaves
`int(x)` taking every integer type but one. (a) is the rule `int(x)` already has for every other
integer type and the kind every failed conversion into `int` has (R1384), and it completes the
other direction of `float(x)`, which takes every integer type (R1396).

- Decision: (a), under standing acceptance (#2437), 2026-12-11. It lowers to one runtime operation,
  `to_i64_bigint`, on the interpreter, Cranelift and the machine backend, and raises as `int(x)`.
- Row: R1439

### D2: `abs(x)` of a `bigint` is its exact magnitude

`abs[T: Num]` covers the other integer types; for a `bigint` the magnitude always exists, so `abs`
never panics (unlike `abs` of `int` at its minimum). It lowers to the prelude's `bigint_abs` and
raises as `abs(x)`.

- Decision: as proposed, under standing acceptance, 2026-12-11.
- Row: R1439

## Non-goals

`checked_as`, `wrap_as`, `sat_as` and `try_as` with a `bigint` source or target stay as R1112 and
R1122 define them (integers of at most 64 bits); widening them is a separate decision.

## Spec changes

11.1 (Integer conversions) and 14.1 (Numbers).
