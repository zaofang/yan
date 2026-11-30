# 0137: Checking attributes on a `sub` of an impl

- Status: accepted
- Research: #2286 item 3, from RFC 0125
- Rows: R1260, R1261

## Summary

A `sub` (a subscript, including `at` of an `impl Index[K]`) has a body that is never lowered as a function: each use site inlines it (4). RFC 0125 therefore left the four method attributes E295 on a `sub`. Two of them, `@forbid` and `@constant_time`, check a body and need no diagnostic range, so they can be given a meaning now.

## Decisions

### D1: `@forbid` and `@constant_time` on a `sub`

Recommended: each checks the `sub` body where it is written, once, by the rule it has on a function (5.7, E900; 17.4, E424), whether or not anything subscripts the type. Alternative: check at each inlined use; rejected, because a subscript that is never used would then be unchecked and a used one reported repeatedly.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1260 (`@forbid`), R1261 (`@constant_time`)

### D2: `@expect` and `@deny` on a `sub`

Recommended: stay E295 until a `sub` body is elaborated once at its definition. Today its diagnostics arise at the use sites that inline it, so there is no range of the body's own diagnostics and an unused subscript would always make an `@expect` W810. Elaborating the body once is a change to lowering and is filed as its own gap item. Alternative: use the body's source span as the range over diagnostics at every use site; rejected, because it repeats a diagnostic per use and hides the lint in a subscript nothing calls.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: none; R1240 already states it

## Spec changes

10.2 (the attributes a `sub` may carry), the E295 line of the diagnostic catalogue, and one conformance case per attribute.
