# 0142: `info` of a std trait handle

- Status: accepted
- Research: #2023 item 22 of the #2117 list
- Rows: R1271

## Summary

A bound such as `T: Eq` reaches `ParamInfo.bounds` as a trait handle, but `info` of it was `Builtin`. The std traits are not declared items, so no method signatures exist to report.

## Decisions

### D1: the shape

`info` of a handle of `Eq`, `Ord`, `Hash`, `Show` or `Default` is `Trait(info: TraitInfo)` with `name` the trait, `methods` empty and `supers` the supertraits the std table lists (`Ord`: `Eq`, R1217). The toolchain implements these traits itself (derives, operators), so there is no written method to list; an empty `methods` says the list is not given, not that the trait has no functions.

Options:

1. `Trait` with empty `methods` (recommended). A bound reads the same for a std and a declared trait; no invented signatures.
2. Invent signatures for the std methods. Nothing in the spec or toolchain fixes them, and `Self` has no `Type` handle in a `FnInfo`; deferred until the std traits are declared as `derived` blocks (10.2).

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1271

## Spec changes

17.3 (`TraitInfo`), row R1271, case `info_std_trait`.
