# 0107: `info` of a type parameter

- Status: accepted
- Research: #2090 (decision issue), found under #2023 items 14 to 16
- Rows: D1 R1175, D3 R1176, D4 R1177 (code E292); D2 and D5 pending

## Summary

Since the generic-subject rule of 10.4, the `Type` an attribute function receives for `type Pair[T, U]` is the declaration over its own parameters, so `info(ty).params` holds handles to `T` and `U` and field types name them. 17.3 has no `TypeInfo` shape for such a handle: on main (0b31233, 2026-11-30) `info` of one reads as `Builtin` with the parameter's name, which cannot be told from a container, carries no bounds, and gives the reifiers nothing to declare a generic type from. This RFC adds the shape and the rules that follow from it. It proposes no implementation.

The direction of D1 was chosen on a decision card (Antonio, 2026-11-30, #2090): a new `TypeInfo` variant. The items below are the details that choice needs.

## Decisions

### D1: `TypeInfo` gains `Param(info: ParamInfo)`

`ParamInfo` is `name: str`, `kind: ParamKind` and `bounds: list[Type]`, the traits the declaration requires of the parameter, in written order. `ParamKind` is a `@non_exhaustive` sum `Type() | Nat() | Dim()`, the parameter kinds of Yan Core. `info` of a parameter handle returns `Param`; it never returns `Builtin` for one. `TypeInfo` is `@non_exhaustive`, so no existing `match` breaks.

Options weighed:

1. A `Param` variant with name, kind and bounds (recommended; direction chosen on the card). A parameter is told from every other type by shape, and bounds and kind have one place.
2. Keep `Builtin` with the parameter's name. No spec change; a parameter named as a container is ambiguous and bounds are lost.
3. `info` of a parameter handle is a compile error. Every function that walks field types must compare against `params` before each `info` call.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1175 (#2023 item 14)

### D2: value parameters are in `params`

`params` of a `RecordInfo` or `SumInfo` stays one `list[Type]` in declaration order. A value parameter (`Nat`, or a dimension of 11.2) is a parameter handle like a type parameter, with its `kind` saying which. A declaration with a value parameter is therefore a valid attribute subject. On an instance (`Vec3[4]`) the entry for a value parameter is unchanged by this RFC.

Options weighed:

1. One ordered list, `kind` on the parameter (recommended). Position in `params` is position in the declaration, and one loop sees every parameter.
2. A second list for value parameters. Keeps `params` to types only, but loses the declaration order across the two lists.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: pending (the toolchain refuses a value parameter on a generic record or sum, E017, before any attribute function runs)

### D3: identity of a parameter handle

A parameter handle is identified by its declaration and its position. `T` of `Pair` and `T` of `Box` are different handles; the handle in `params` and the one a field's `ty` names are the same. Parameter handles appear only in the reflection of a declaration over its own parameters: on an instance, `params` and field types hold the arguments, as 17.3 already says.

Options weighed:

1. Declaration and position (recommended). Renaming a parameter changes no identity, and handles of different declarations never collide.
2. By name. Two declarations' `T` would compare equal.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1176

### D4: the reifiers declare generic types

`record_type` and `sum_type` given a `params` list of parameter handles declare a generic type over parameters with those names, kinds and bounds, and a field type that names one of the handles names the new type's parameter. A `params` list that mixes parameter handles with other types, or a field that names a parameter handle not in `params`, is a compile error at the reifier call. `newtype` stays non-generic.

Options weighed:

1. Reify from parameter handles (recommended). An attribute function can build `PairBuilder[T, U]` from `Pair[T, U]` with the values `info` gave it and no new constructor.
2. A separate `generic_record_type(names, ...)` reifier. A second way to say what `params` already says.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: R1177; code E292 (#2023 item 15)

### D5: the other stage-0 operations on a parameter handle

`implements(p, Tr)` is true exactly when `Tr` is one of the parameter's bounds, or follows from one. A parameter handle obeys the existing rule for a `Type` that would cross into run time. `derived_impl(tr, ty)` is unchanged: its `ty` is a declaration, never a parameter.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEXBCk6vrcyuBBa9krZPzY1X, 2026-11-30)
- Row: pending (`implements` is not in the toolchain's `std.meta` yet)

## Spec changes

- 17.3 (`std.meta`): `Param`, `ParamInfo`, `ParamKind` (D1); `params` with value parameters (D2); the reifier rule (D4).
- 10.4 Reflection: handle identity for parameters (D3) and `implements` (D5); the generic-subject sentence drops its type-parameter-only limit (D2).
- 25: the new D4 diagnostic.
- Rows, codes and cases are numbered in the implementation PR, each row with its case.

## Out of scope

- Generic newtypes and generic traits, which the toolchain does not accept yet (#2023 item 17).
- Generic functions as attribute subjects.
- `info(f)` beyond `FnInfo` (RFC 0104, out of scope there too).
