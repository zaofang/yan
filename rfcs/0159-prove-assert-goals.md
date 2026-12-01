# 0159: `assert` as a `prove`-level goal

- Status: accepted
- Research: #2351
- Rows: R1303

## Summary

8.7 (R458) says `assert P` in a `@@prove` module is both an obligation and a fact, but the prove level only assumes it. The solver of 8.6 decides most asserts today, so an assert is a goal there (#2351 item 5). Lemma bodies stay with 8.7.

## Decisions

### D1: `assert` is a goal

Recommended: at the `prove` level, `assert P` is a goal under the facts at the statement, and a fact afterwards, proven or not, as the runtime check still holds it. A goal not proven keeps its runtime check and is W420, or E603 in a module marked @@prove or a function marked `@prove`. Alternative: wait for 8.7; rejected, RFC 0147 D3.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1303

## Spec changes

8.5: the paragraph of R1277 names `assert`. Rows: R1303. Cases: asserts proven from the `requires` and from earlier asserts; an assert the facts do not imply stays W420.
