# 0197: iter.repeat with a negative n

- Status: accepted
- Research: CPython `itertools.repeat` (Modules/itertoolsmodule.c, `repeat_new` clamps a negative count to 0; bpo-19145); checked on CPython 3.13: `list(itertools.repeat(7, -1)) == []`
- Rows: R1465

## Summary

17.3 gives `iter.repeat(x, n=None)` but says nothing of a negative `n`. The interpreter yields nothing, as Python does; native code read a present `n == -1` as "no `n`" and never ended (#3652). This RFC states Python's meaning so both agree.

## Decisions

### D1: a negative n repeats nothing

Options: yield nothing (Python since 3.5, bpo-19145), panic with `value`, or treat a negative `n` as no bound. Python's meaning keeps Yan Agent drafts that pass a computed count working as they do in Python, and every count `n <= 0` then gives the empty iterator, which is the natural reading of "at most `n` times". A panic would break code that is valid Python, and an unbounded reading turns a small arithmetic slip into a hang.

- Decision: yield nothing for `n < 0` (standing acceptance, 2026-11-30, #2437; recorded 2026-12-14).
- Row: R1465

## Spec changes

17.3 (`std.iter` sources).
