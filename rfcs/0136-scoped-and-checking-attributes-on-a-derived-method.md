# 0136: Scoped and checking attributes on a method of a `derived` block

- Status: accepted
- Research: #2286 item 1, from RFC 0125 D4
- Rows: R1256 to R1259

## Summary

RFC 0125 gives a method of a written impl `@expect`, `@deny`, `@forbid` and `@constant_time` and leaves the methods of a `derived` block refused (E295). A block method is elaborated once per impl the block produces, so the four attributes need a rule for what "once" means. This RFC gives them one.

## Decisions

### D1: `@deny`, `@forbid` and `@constant_time` on a method of a `derived` block

Recommended: each applies to that method in every impl the block produces, by the rule it has on a method of a written impl (RFC 0125 D1, D2). A diagnostic found in a produced impl is reported at the `@derive` argument with the block position as a label, as every diagnostic of a produced impl is (RFC 0106 D4). Alternative: check the block's method once at the trait; rejected, because a `derived` body is generic over `Self` and the checks (a lint, an allocation, a secret-dependent branch) depend on the fields of the deriving type.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1256 (`@deny`), R1258 (`@forbid`), R1259 (`@constant_time`)

### D2: `@expect` on a method of a `derived` block

Recommended: `@expect(code)` suppresses `code` in its method in each produced impl. It is W810 at the attribute, at the trait, only when it suppressed nothing in every impl the block produced, including when the block is derived by no type. One that is needed by some deriving type and not by another is not reported. An `@expect` of a code the method, the produced impl or the module denies is E277, as for a written impl. Alternative: W810 per produced impl; rejected, because the attribute is written once and a deriving type that does not trigger the lint is not a mistake in it.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1257

## Spec changes

10.2 (the allowed set for a method of a `derived` block), 18.2 (W810 across produced impls), the E295 line of the diagnostic catalogue, and one conformance case per attribute.
