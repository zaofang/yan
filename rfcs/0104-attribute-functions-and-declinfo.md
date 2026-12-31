# 0104: Attribute functions, `DeclInfo` and `Decl`

- Status: accepted
- Research: #1969 (decision issue), found under #1957; the compile-time study behind R130 to R144 (docs/research, 2026-10-31)
- Rows: R1153 to R1158, R1166, R1167, R1174

## Summary

Spec 10.4 says an `@attribute` function is `Fn(DeclInfo) -> List[Decl]` and may only add impls, reified types and const items (E266 otherwise). Neither `DeclInfo` nor `Decl` has a shape in 17.3, nothing says when the function runs or what it sees, and no stage-0 value can denote an impl, because stage 0 has no quotes or token streams. On main (f670728) no crate handles `@attribute`, so E266 has nothing to check. This RFC fixes the two types, the way an impl is expressed, the execution and splice rules, and what E266 still has to reject once the types make most illegal outputs unwritable. It proposes no implementation. The sibling RFC 0103 (#1968) defines call-site field visibility; D4 depends on it.

## Decisions

### D1: `DeclInfo` is a record over the existing reflection values

`DeclInfo` is `name: str`, `module: str` (the declaring module's path) and `subject: Subject`. `Subject` is a `@non_exhaustive` sum: `Type(ty: Type)` for a record, sum, newtype or trait, and `Fn(sig: FnInfo)` for a function. The author reads the shape of a type subject with `info(ty)`, so a declaration's fields, variants, annotations and layout have one representation, the `TypeInfo` of 17.3. `@attribute` functions apply to those five declaration kinds; on a const, impl, test or extern item the application is a compile error. Fields and variants take typed annotations only, which the item's attribute function reads through `info`.

Options weighed:

1. Record with a `Subject` sum that reuses `Type` and `FnInfo` (recommended). One representation of each fact (practice 12); every later improvement to `TypeInfo` or `FnInfo` reaches attribute functions unchanged; a new subject kind is one variant.
2. `DeclInfo` as its own sum with a full copy of the declaration (`Record(fields: ...)`, `Fn(params: ...)`). A second representation of type shape that must track `TypeInfo` forever.
3. `DeclInfo` is `Type` alone. Smallest, but functions have no `Type` handle for a declaration and the name and module are lost.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

### D2: attribute arguments are further parameters of the function

The signature in 10.4 widens to `Fn(DeclInfo, ...) -> List[Decl]`: parameters after the first are the attribute's arguments. `@builder(prefix: "set_")` on an item calls `builder(d, prefix: "set_")` at stage 0; arguments are stage-0 constant expressions and are checked as for any call, defaults included. `@builder` alone passes none.

Options weighed:

1. Extra typed parameters (recommended). Arguments are checked by the rule that checks every call; no new value type; a wrong argument is the existing call diagnostic at the application.
2. `DeclInfo.args`, a list of untyped constant values. Needs a dynamic constant type that stage 0 does not have, and moves checking into each author's code.
3. No arguments. Every variant of an attribute becomes its own function.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

### D3: `Decl` is an opaque stage-0 value with three constructors

`Decl`, like `Type`, is an opaque handle. `std.meta` builds one with:

- `type_item(t: Type) -> Decl`: declares a type reified by `record_type`, `sum_type` or `newtype` under the name in its reflection record, as `type X = f(args)` does.
- `const_item[T](name: str, value: T) -> Decl`: a const of type `T`; the value must be materializable (E262 otherwise).
- `derived_impl(tr: Type, ty: Type) -> Decl`: the impl of trait `tr` for `ty` that `@derive(tr)` on `ty` would produce, from the trait's `derived` body (E269 when it has none).

An impl's method bodies therefore come only from a `derived` body, the one existing way to write code over reflection. Stage 0 gains no syntax values.

Options weighed:

1. Opaque `Decl`, impls through `derived` bodies (recommended). Extern items, exports, removals and rewrites cannot be written at all, so the type enforces most of 10.4. Generated bodies have one mechanism, with the access rule `@derive` already has. R783 (rewriting attributes) later adds a constructor without breaking any `match`.
2. Opaque `Decl`, plus `impl_item(tr, ty, methods)` taking generic function items as method bodies. More direct for a trait with no `derived` body, but needs a new handle for an uninstantiated generic function and a second way to generate bodies. It can be added later beside option 1 if a real program needs it.
3. Transparent `Decl` sum that mirrors the Core item grammar (`Impl`, `Record`, `Const`, `Extern`, ...). Needs body syntax as a value, which reverses the no-quotes decision of R130 to R144, and makes every illegal item representable so that E266 must reject it afterwards.

Consequence of the recommendation: an attribute function's argument cannot reach a `derived` body. Per-type or per-field configuration of the generated impl goes in typed annotations, which the body reads through `info`. Elaboration on main instantiates only the std traits' `derived` bodies (`crates/yan-elab/src/decorators.rs`); user traits with a `derived` body are a prerequisite for `derived_impl` on anything but a std trait.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

### D4: one stage-0 call per application, on the declaration as written

Each application runs once, as a stage-0 query (10.4, incremental evaluation), after the module's declarations resolve and before impl coherence is checked. It has the ordinary stage-0 budgets; `@limit` on the annotated item raises them for that item's applications.

- Every attribute function sees the declaration as written. It does not see items that another application, or its own, generated. Results are the union over applications, so the order of attributes on an item does not matter.
- Attribute functions do not run on generated items, so expansion is one pass and always ends.
- Generated items join the annotated declaration's module with its visibility and are then checked exactly like written items: name collisions are E265, a second impl of a trait for a type is the existing coherence error, each reported at the attribute application. Their stable path is `<Decl>.attr.<function>.<name>`, printed by `yan expand`.
- `info` inside an attribute function is access-checked against the function's own module, as everywhere (E264, per the #1968 RFC). A field the function's module cannot see is left out. `DeclInfo` itself holds no field data, so it needs no access rule of its own; the count of fields left out, if the #1968 RFC (0103) adds one to `RecordInfo`, tells the function that it is not seeing the whole type. The `derived` body behind `derived_impl` runs with the access `@derive` gives it, so a generated impl can cover private fields that the attribute function cannot read.

Options weighed:

1. As written, order-independent, no re-expansion (recommended). Deterministic, cacheable per application, and termination needs no fixpoint.
2. Sequential: each attribute sees the outputs of those above it. Lets attributes compose, but makes order significant and invalidates every later application's cache when an earlier one changes.
3. Grant the attribute function the annotated module's access. Convenient for the author, but applying a third-party attribute would then expose private fields to code outside the module, which is the widening E264 exists to stop.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

### D5: what E266 rejects

With D3 most of the 10.4 list cannot be written. E266 covers what remains, each at the application, naming the returned item:

1. A `type_item` or `const_item` whose name is the annotated declaration's name (a rewrite). This takes priority over E265.
2. A `derived_impl` whose `ty` is neither the annotated type nor a type the same call reified (the attribute would change a declaration it is not on).
3. A reified type whose annotations name a built-in attribute of the 10.6 table (`export` included) or an `@attribute` function.

A function marked `@attribute` whose type is not `Fn(DeclInfo, ...) -> List[Decl]`, and an application to a declaration kind D1 does not allow, each get a new E2 code. There is no extern fail case, because no value denotes an extern item; the E266 text keeps the word for R783.

Options weighed:

1. The three rules above (recommended). Each is a locality rule: an application adds beside its declaration and nowhere else.
2. Drop rule 2 and allow an impl for any type the orphan rule accepts. An attribute on `A` could then give `B` an impl, which the reader of `B` cannot find from `B`.
3. Report rule 1 as E265. One code fewer to test, but the diagnostic would say "name taken" for what 10.4 calls a rewrite.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

### D6: surfaces

Yan Core and Yan define attribute functions with `@attribute` on a function (L5). Yan Agent applies them and cannot define one (E283), as 10.4 and 14 already say. The Yan Meta form `attr name(d: DeclInfo) := body` (RFC 0001 S2, RFC 0029) lowers to the same function and stays in that lab track; nothing here changes it.

- Decision: accepted as recommended (Antonio, "Accept all", message cmsg_014jqsmRQfVdtFkGwF8cBScEKnJ1kVawqpBdckf1bm5HyV, 2026-11-29)
- Row: pending

## Spec changes

- 10.4 (Attributes, Hygiene): the signature with arguments (D2), the execution and splice rules (D4), the E266 list (D5), the `attr` path form.
- 10.6 attribute table: `@attribute` row notes the allowed declaration kinds.
- 17.3 (`std.meta`): `DeclInfo`, `Subject`, `Decl`, `type_item`, `const_item`, `derived_impl`.
- 25 diagnostics catalogue: E266 text, and the two new D5 codes.
- 18 (`yan expand`): the `attr` paths.
- Rows, codes and cases are numbered in the implementation PR (`tools/rows.py next N`, `next-code E2`), each row with its conformance case. Fail cases for E266: rewrite, foreign impl target, built-in attribute on a reified type, export on a reified type.

## Out of scope

- Rewriting attributes (R783, #954), which amend E266 later.
- A payload on `Annotation` (17.3 gives it `name` only), needed before typed annotations can configure a `derived` body.
- `info(f)` beyond `FnInfo` (parameter names, doc string).
