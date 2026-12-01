# 0157: Loop invariants at the `prove` level

- Status: accepted
- Research: #2351
- Rows: R1300

## Summary

RFC 0147 D3 left a written loop `invariant` to the SMT client of 8.7, so every one was W420 or E603 at the `prove` level although the solver of 8.6 already decides most of them. This RFC makes the invariant a goal the solver decides today (#2351 item 1). `decreases` stays with 8.7.

## Decisions

### D1: goals and facts

Recommended: a written `invariant P` is two goals. On entry, `P` under the facts at the loop. After the body, `P` under the facts at the end of the body, which start from the facts at the loop head after the body's kills, the loop condition and every written `invariant` of the loop (induction). A body that cannot reach its end has no second goal. A body with a `continue` to the loop has back edges the end facts do not cover, so its second goal is unproven. Alternative: also prove at each `continue`; deferred, a follow-up of #2351 item 1. Alternative: wait for 8.7; rejected, RFC 0147 D3.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1300

## Spec changes

8.5: the paragraph of R1277 names the invariant. Rows: R1300. Cases: invariants proven on entry and after the body; an invariant false on entry, one the body breaks and one with a `continue` stay W420.
