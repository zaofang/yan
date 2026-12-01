# 0158: `decreases` and `continue` edges at the `prove` level

- Status: accepted
- Research: #2412
- Rows: R1301, R1302

## Summary

RFC 0157 proved a written loop `invariant` on entry and after the body, and left a body with a `continue` and every `decreases` clause to 8.7. The solver of 8.6 already decides most of both: the facts at each `continue` are known where it stands, and a measure is linear in the common case.

## Decisions

### D1: `continue` edges

Recommended: the invariant step is a goal at every edge back to the loop head, the end of the body and each `continue` to the loop, under the facts at that edge. A labelled `continue` that may reach the loop leaves the step unproven, as a body that cannot say where it lands. Alternative: leave `continue` to 8.7; rejected, the facts at the edge are already tracked.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1301

### D2: `decreases`

Recommended: a loop `decreases M` is two goals. `M >= 0` at the head of the body, under the loop condition and every written `invariant`. At every edge back to the head, `M` is less than its value at the head. A function `decreases M` is `M >= 0` on entry under the `requires`, and at each call of the function itself by name, `M` of the arguments is less than `M` of the parameters on entry. A measure the solver does not read as linear, a lexicographic measure and a call that is not by name stay unproven. Alternative: wait for 8.7; rejected, RFC 0147 D3.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1302

## Spec changes

8.5: the paragraph of R1277 names the edges and the `decreases` goals. Rows: R1301, R1302. Cases: invariant and measure proven with a `continue`; an invariant and a measure a `continue` breaks; a function measure proven and refuted at a recursive call.
