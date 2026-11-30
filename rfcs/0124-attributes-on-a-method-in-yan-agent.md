# 0124: Attributes on a method in Yan Agent

- Status: accepted
- Research: #2243 item 4, from RFC 0111
- Rows: R1243

## Summary

An impl method in Yan Agent is `def` only, so the attribute rule of RFC 0111 (R1239, R1240) is reachable from Yan alone. This RFC gives an impl method in Yan Agent the attribute syntax a trait method already has.

## Decisions

### D1: attribute lines above `def` in an impl

Recommended: `@name` or `@name(args)` on the lines above a `def` inside an `impl` body, one per line, the form a trait method and a top-level item already use. One syntax across the surface, and the rule of 10.2 then holds for both surfaces with one row. Alternative: no attribute syntax in Yan Agent impls; rejected, because it leaves the same program unwritable in one surface.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1243

## Spec changes

10.2 gains one sentence naming the syntax; one conformance case in Yan Agent (E295 and W815 through an impl method).
