# 0110: Stage-0 calls of methods that come from a `derived` block

- Status: accepted
- Research: #2113 item 1, from #2102 item 3
- Rows: filled in when accepted

## Summary

`derived::strip` removes `derived` blocks and the derives that use them from the items a stage-0 run sees, because a block's own `#for` would start that run again. Stage-0 code (attribute functions, `derived_impl`) therefore cannot call a method that a `derived` block supplies. This RFC decides whether that is a permanent limit or whether stage-0 runs see derived impls.

## Decisions

### D1: what a stage-0 run sees

Options:

1. Instantiate derived impls in dependency order. A stage-0 run sees every impl instantiated before it; a derive reachable from its own expansion is an error under a new diagnostic code.
2. Keep stripping and state the limit in 10.4 as permanent.

Recommended: option 1. It removes a surprise (a method that exists at stage 1 and not at stage 0) and keeps one meaning for a method call. Cost: the derived pass needs a dependency graph between derives and stage-0 runs, and each run becomes a function of the impls it saw.

- Decision: Accepted as written (Antonio, 2026-11-30, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEJVKM5idkeR97DzvAjHDg2X)
- Row: (R number once accepted)

### D2: cycle rule

A derive whose expansion calls, directly or through another derive, a method of its own impl is reported at the derive, with the cycle as labels. The code is allocated when the RFC is accepted.

- Decision: Accepted as written (Antonio, 2026-11-30, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEJVKM5idkeR97DzvAjHDg2X)
- Row: (R number once accepted)

## Spec changes

10.4 (the stage-0 sentence of Hygiene and the derive pass), the diagnostic catalogue (one new code), and one conformance case for a stage-0 call and one for a cycle.
