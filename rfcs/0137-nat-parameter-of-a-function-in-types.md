# 0137: a function's `Nat` parameter in its types

- Status: accepted
- Research: #2023 items 23, 24, 27
- Rows: R1260

## Summary

A function with a `Nat` parameter is a stage-0 template (10.4). Its signature and body cannot name that parameter in a type, so `mk[n: Nat]() -> Vec[n, i64]` is E200. This RFC lets them, and records why items 23 and 27 wait.

## Decisions

### D1: naming the parameter in a type

In the signature and body of a function `f[n: Nat]`, `n` in a type-argument position of a generic type is the `Nat` the instance is lowered for: `f[3]` has the types of `f` with `n` replaced by `3`. A type that is not a type-argument position keeps the old rule (`n` is a stage-0 value, not a type).

Options:

1. Substitute at instantiation (recommended). The instance is already lowered per value, so every type in it is concrete; no new kind of generic function.
2. A generic function over `Nat` checked once. Needs value arithmetic in types (`n + 1`) to be useful and a monomorphizer for value parameters; larger, and not asked for.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1260

### D2: `Dim` parameters (item 23), deferred

A record or sum cannot take `Dim` parameters because `Dim` has no values yet: units are not implemented (11.4, R593), so no program can write a `Dim` argument. Deferred with units.

- Decision: deferred (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)

### D3: `Array` fields on native code (item 27), deferred

Native code has no `Array` type, so a field `Array[n, T]` runs on the interpreter only. A native `Array` is an array-layout and codegen feature of its own, not a generics change. Deferred to that work.

- Decision: deferred (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)

## Spec changes

10.1 (one sentence), row R1260, cases `function_nat_parameter_in_types` in both surfaces.
