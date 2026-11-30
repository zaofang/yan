# 0111: Attributes on a method

- Status: accepted
- Research: #2113 item 2, from #2102 item 7
- Rows: R1239, R1240; E295

## Summary

An attribute written on an impl method, or on a method of a `derived` block, is dropped at lowering: `h::Impl.fns` holds `FuncDef` with no decorators. The spec does not say which attributes a method may carry, so the drop is silent. This RFC names the allowed attributes and makes every other attribute on a method a diagnostic.

## Decisions

### D1: which attributes a method may carry

Recommended: the attributes that already apply to a function (for example `@inline`, `@deprecated`, test and contract attributes) apply to a method with the same meaning; attributes that only apply to a type or a trait (`@derive`, `@capability`) do not. The final list is the lead's.

- Decision: Accepted as written (Antonio, 2026-11-30, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEJVKM5idkeR97DzvAjHDg2X)
- Row: R1239. The list is `@inline` and `@deprecated`: the function attributes whose meaning holds for a method today; each further one is a new row with its case

### D2: an attribute with no effect

Recommended: an attribute on a method that D1 does not allow is a diagnostic at the attribute under a new code, never dropped silently (CLAUDE.md practice 13). Until the code exists, no change.

- Decision: Accepted as written (Antonio, 2026-11-30, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEJVKM5idkeR97DzvAjHDg2X)
- Row: R1240, E295

### D3: carrying the attributes

Recommended: carry them as trait signatures do, `Vec<(Vec<Decorator>, FuncDef)>` in `h::Impl.fns` (about 120 uses), so attributes survive to elaboration. Alternative: reject every method attribute until a use appears; smaller, but then D1 is empty.

- Decision: Accepted as written (Antonio, 2026-11-30, "Accept all", cmsg_014jqsmRQfVdtFkGwF8cBScEJVKM5idkeR97DzvAjHDg2X)
- Row: R1239

## Spec changes

The section that defines methods and attributes (one sentence naming the allowed set), the diagnostic catalogue (one new code), and one conformance case per outcome of D1 and D2.
