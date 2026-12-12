# 0194: `x.to_str()`, `x.to_string()` and `x.__str__()` read as `str(x)` in Yan Agent

- Status: accepted
- Research: "Why AI first drafts of yan fail, and what closes the gap" (Claude Doc, 2026-12-11), on the R567 first drafts of 2026-12-09 (main 9a2b141, `bench/r567/results/s1-live-2026-12-09`, #3182), replayed at main 3441bcb; #3566
- Rows: R1453

## Summary

Models reach for `n.to_str()` to get a value's text. In the R567 run of 2026-12-09 the first draft
of MBPP 724 (deepseek) failed only on `bigint has no method to_str`, and it still fails at main
3441bcb. Yan Agent has one method of that name, `char.to_str()` (R803). R807 requires that a Python
habit models reach for be a std function or an N-code normalization, never a bare E203, and N53
already reads the free call `to_string(x)` as `str(x)` (R1008). This RFC reads the method spellings
the same way.

## Decisions

### D1: the method spellings of `str(x)`

Options weighed:

1. A real `to_str()` on `bigint`, and by the same argument on `int`, `float`, `bool` and every `Show`
   type. That gives every value two spellings of one operation in std, which 14.3's single canonical
   form rules out, and it would still leave `to_string()` and `__str__()` as bare E203.
2. A lenient reading, as N53 does for the free call. `x.to_str()` on any receiver but a `char`, and
   `x.to_string()` and `x.__str__()` on any receiver, with no arguments, read as `str(x)` with an N53
   note. The canonical form prints `str(x)`. `char.to_str()` keeps R803's meaning. A method of the
   receiver's type or a bound of a type parameter, and a function of the module, are found first by
   the order of 17.2, as for any dot call. `--strict` keeps E203 and its hint, which already names
   these three spellings.

Recommendation: option 2. It recovers the measured draft, needs no std surface, and follows R807 and
R1008. It changes no program that compiles today: each spelling was E203 on these receivers.

- Decision: accepted, 2026-12-12, under the lead's standing acceptance (#2437)
- Row: R1453

## Spec changes

14.4, the N53 row.
