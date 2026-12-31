# 0116: `Self` as a type expression

- Status: accepted
- Research: #2102 item 5
- Rows: R1203 (D1), R1204 (D3); D2 has no row

## Summary

In a `derived` block `info(Self)` works, because the `derived` pass substitutes the deriving type before checking. In a written impl the same expression is refused as not supported (E017): `Self` is known in signatures and not where a type is written as an expression. The spec says only that a trait's `self` has type `Self` (10.2) and that a `derived` definition has `Self` bound to the deriving type (R1183). This RFC says what `Self` is everywhere it can be written. It proposes no implementation.

## Decisions

### D1: `Self` names the for-type wherever a type can be written

Inside an impl, `Self` is an alias of the impl's for-type (over the impl's parameters when it has them, RFC 0114), and inside a trait it is the implementing type. It may be written in every position a type name may: signatures, `let` annotations, type arguments, constructors and variant paths (`Self(x: 1)`, `Self.Variant()`), patterns, and where a stage-0 `Type` is expected (`info(Self)`, `implements(Self, Tr)`, an argument of a type function). It compares by type identity with the for-type, as any alias does (10.4 Reflection). A `derived` definition and a written impl method read `Self` by this one rule; the `derived` pass's substitution becomes an instance of it, not a second mechanism.

Options:

1. One rule, every type position (recommended).
2. `Self` in signatures only, the for-type written out elsewhere. Then a `derived` definition cannot be copied into a written impl unchanged, and R1181's "the form an impl's methods take" would have an exception.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D2: `Self` in a default body

A trait's default body may use `Self` as D1 allows. Code in it that depends on `Self` at stage 0 (`info(Self)`, a reflecting `#for`, `x.(f)`) is checked at each impl that takes the default, in the two phases of R346, with the impl as the instantiation site; the rest is checked once at the trait (RFC 0115 D1). Reflection in a default body has the access of the trait's module, as any written code has the access of the module that holds it (R1168); only a `derived` body gets the deriving module's access (R1185).

Options:

1. Allowed, two-phase, trait's access (recommended). A default is ordinary code and stays ordinary.
2. Stage-0 use of `Self` only in `derived` blocks. A second place where a method body's legal forms depend on which block holds it.
3. Allowed with the implementing module's access. A default would read private fields of every type that implements the trait without that type asking for it; `@derive` is the opt-in for that.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D3: `Self` elsewhere

Outside a trait and an impl, `Self` names nothing and is the ordinary unresolved-name error, never E017. `Self` is not a legal name for a type, parameter or alias.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

## Spec changes

10.2 (the first item: what `Self` is and where it may be written), 10.4 (Derives: `Self` in a definition is D1's rule), and conformance cases: `info(Self)` in a written impl, `Self` as a constructor and in a pattern in a written impl, `info(Self)` in a default body taken by two impls, `Self` outside a trait or impl.
