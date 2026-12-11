# 0185: W852 tells the canonical NaN from others

- Status: accepted
- Research: the probes in this RFC's PR at main ccaf0c8, 2026-12-11 (#2900 item 6)
- Rows: R1438

## Summary

RFC 0170 D6 (R1389) made W852's exact evaluator tell `+NaN` from `-NaN`, and guarded every rewrite
rule whose two sides can differ in a NaN's sign with "no NaN is possible". That guard is stronger
than the identities need. Under R1387 every arithmetic operation that returns a NaN returns the
canonical +NaN, so for `a * 1.0`, `a / 1.0`, `a + 0.0`, `(a + b) - b` and `sqrt(a)^2` to equal
`a`, a NaN `a` need only be the canonical one. This replaces only the NaN part of each guard: the
other conditions stay (`a` never `-0.0` for `a + 0.0` and cancellation, a finite `b` for
cancellation, `a` neither negative nor `-0.0` for `sqrt(a)^2`). Only a negation (R1386), an input,
or a foreign bit pattern (R1401) can be a NaN other than the canonical one. On main ccaf0c8, with no `pre`:

```
def scaled(x: float) -> float:
    return ((x + 1.0) * 1.0 + 1.0e16) - 1.0e16
```

W852 offered `(x + 1.0) * 1.0`, keeping a multiplication that changes nothing, because `x + 1.0`
may be NaN. This RFC adds one bit to the facts so the fix is `x + 1.0`.

## Decisions

### D1: a fact for NaNs other than the canonical one

Options weighed:

1. Keep R1389's guard (no NaN at all). Correct, and it leaves operations in a fix that the exact
   evaluator proves change nothing (#2900 item 6 records this as a precision gap).
2. Track the NaN's sign only ("may be -NaN"). It misses foreign NaNs: a positive NaN with a
   payload, from `math.from_bits` or foreign code, keeps its bits (R1387) until an operation returns
   a NaN from it, so `a * 1.0` and `a` differ in bits for such an `a` though not in sign.
3. Track "may be a NaN other than the canonical +NaN". Arithmetic (`+`, `-`, `*`, `/`, `sqrt`)
   never gives one; `neg` gives one from any NaN, the canonical one included; an input, unless a
   `pre` comparison rules NaN out, and a literal NaN of another sign or payload may be one.

Recommendation and decision: option 3, as the NaN condition of each guard; each rule keeps its
other conditions (signed zero, finiteness, domain). It is the weakest NaN condition under which each
of these rules is an identity bit for bit, so it is exact where option 2 is only sign-exact; it costs one boolean per
e-class, combined by meet like the other facts. The rules that keep "no NaN at all" are those whose
sides differ in sign at the canonical NaN itself: a negation outermost on one side (`-(a * b)`,
`-(a / b)`, `-(a + b)`) and cancellation to `-b`.

The rule tests check every guarded rule against the exact evaluator on the canonical NaN and on
`-NaN`, and every guard is still needed (`-NaN * 1.0` is `+NaN`). Decided under the standing rule
(decision #3394, 2026-12-11).

- Decision: accepted, 2026-12-11 (standing acceptance, decision #3394)
- Row: R1438

## Spec changes

- 11.1, accuracy lint (R613): the guards of cancellation to `b` and of `a * 1.0` name a NaN other
  than the canonical +NaN.
- R1389's topic: the bare-operand rules need only rule out a NaN other than the canonical +NaN.
- Appendix A: R1438, and R1389's new topic.
