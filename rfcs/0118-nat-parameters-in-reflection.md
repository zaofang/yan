# 0118: `Nat` parameters in reflection and kind mismatches

- Status: accepted
- Research: #2023 items 22, 25, 26
- Rows: R1218, R1219, R1220

## Summary

R1191 and R1192 let a record or sum declare `n: Nat`. Reflection and instances are still short: `record_type` and `sum_type` refuse a `Nat` parameter handle (E017), `info` of an instance drops the `Nat` argument from `params`, and a type where a `Nat` is expected (or the reverse) is E017. This RFC fixes the three.

## Decisions

### D1: reifying a `Nat` parameter

`record_type` and `sum_type` given a `params` list that holds a handle of kind `Nat()` declare a generic type with that value parameter, in the position the handle has in `params`, as RFC 0107 D4 does for a type parameter. `Dim` stays refused.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: see Rows

### D2: `params` of an instance

`info` of an instance lists one entry per parameter of the declaration, in declaration order, so positions agree with the declaration's. A type argument is its handle; a `Nat` argument is a handle whose `info` is the new variant `Literal(value: int)` of `TypeInfo`. Field types are substituted with every argument.

Options:

1. `Literal(value: int)` (recommended). A `Nat` is a number, not a builtin type; `TypeInfo` is `@non_exhaustive`, so the variant is compatible.
2. `Builtin(name: "3")`. No new variant, but a number reads as a type name.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: see Rows

### D3: a kind mismatch

A type argument given for a `Nat` parameter, or a `Nat` given for a type parameter, is a new error, E342, at the use, naming the declaration and the parameter. It is no longer E017.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: see Rows

## Spec changes

17.3 (`TypeInfo`, `params` of an instance, the reifiers), 3.1 or 10.1 (the mismatch), the diagnostic catalogue (E342), and cases: `reified_nat_parameter`, `info_instance_nat_argument`, two E342 cases.
