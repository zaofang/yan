# 0114: Impls of a generic type

- Status: accepted
- Research: #2102 item 1
- Rows: R1227 to R1231, E299 (D1 to D4); D5 is R1183, its per-instance check is not built (#5035)

## Summary

An impl for a generic record or sum is refused toolchain-wide as not supported (E017, `yan-elab` "generic impls"), written or derived, and the `Impl` production of 3 has no place to declare the parameters such an impl ranges over. R1183 already says a derived impl of a generic type is "over the declaration's own type parameters" and that the body is checked per instance; nothing says how a written impl names its parameters, which for-types are legal, how two such impls overlap, or when the per-instance check of a derived impl runs. This RFC decides those. It proposes no implementation.

## Decisions

### D1: an impl declares its type parameters

An impl takes a parameter list after the keyword, with bounds, as a function does. Yan Core: `Impl ::= ["unsafe"] "impl" [TParams] Path [...] "for" Type`. Yan: `impl[T: A + B] Tr[Args] for Type`. The parameters are in scope in the trait arguments, the for-type, the associated types and every method. A name in the for-type that is neither a declared parameter nor a type in scope stays an unresolved name.

Options:

1. An explicit list on the impl (recommended). One binder rule for functions, types and impls; bounds have a place to go; a misspelt type name is still an error.
2. Bind implicitly every unresolved name of the for-type. No grammar change, but a typo declares a parameter, and bounds need a second form.
3. No written generic impls: only `@derive` reaches a generic type. Permanent limit; a trait without a `derived` block could never be implemented for `Pair[T, U]`.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1227

### D2: legal for-types

The for-type of an impl with parameters is a nominal type (record, sum or newtype) applied to arguments, and every parameter of the impl appears in it. Arguments may be parameters, concrete types or types built from both (`impl[T] Tr for Pair[int, List[T]]`). An impl whose for-type is a bare parameter (`impl[T: A] Tr for T`) is refused with a diagnostic of its own, not E017.

Options:

1. Nominal head, every parameter used (recommended). Coherence (10.2) keeps its meaning: the for-type has a declaring module. Partial instances are allowed because overlap (D3) already has to handle `Pair[int]` beside `Pair[T]`.
2. Only the declaration applied to its own distinct parameters. Simplest matcher, but `impl Tr for Pair[int, int]`, legal today, would have no generic neighbour and the rule would need widening later.
3. Blanket impls over a bare parameter as well. They make every impl in every module a possible overlap and need an orphan rule 10.2 does not have. Deferred to an RFC of its own, not dropped.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1228

### D3: overlap and selection

Two impls of one trait overlap when their for-types (and trait arguments) unify; overlapping impls are E220 at the second, with the first as a label, whether or not any program uses the common instance. There is no specialization (10.2), so `impl[T] Tr for Pair[T]` beside `impl Tr for Pair[int]` is E220. A type implements a trait when exactly one impl's for-type matches it and the impl's bounds hold for the matched arguments; a bound that does not hold is E221 naming the bound, at the use. Bounds do not make two impls disjoint: `impl[T: A]` and `impl[T: B]` for one head overlap.

Alternative: treat impls with unsatisfiable-together bounds as disjoint. It makes adding an impl of `A` to a type a breaking change in another module.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1229, R1230

### D4: checking a written generic impl

A written impl with parameters is checked once, generically, under its bounds, and monomorphized per instantiation, as 10.1 says of all generic code. A method body may ask of a parameter only what its bounds give.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1231

### D5: when a derived impl of a generic type is checked

R1183 stands: `@derive(Tr)` on a generic `T` gives one impl over the declaration's own parameters, with no bound on them. This item fixes the consequences.

- The impl exists for every instance: `implements(Pair[X], Tr)` is true for every `X`, and a bound `Pair[X]: Tr` holds.
- The body is stage-0 dependent, so it is checked in the two phases of R346: what does not depend on the parameters at the derive, the rest at each instance the program instantiates. An instance that is never used is never checked.
- An error at an instance is reported as R1184 says (at the field's type annotation when a field's type does not satisfy the body), with the instantiation site, as any instantiation error carries it.
- A written generic impl and a derived impl of one trait for one declaration overlap (D3).

Options:

1. As above (recommended): R1183 as accepted, made precise.
2. Infer a bound `P: Tr` on each parameter a field mentions, as Rust's derives do. It contradicts R1183's "no implied bound", is wrong for fields that hold `P` behind a type that needs nothing of it, and would need an RFC to change an accepted row.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: pending, with the implementation (#2102)

## Spec changes

3 (the `Impl` production), 10.2 (Coherence: overlap by unification, selection, bounds), 10.4 (the generic sentence of R1183's paragraph: when the check runs), 15 (Generics and traits: `impl[T: A] Tr for Type`), the diagnostic catalogue (one new code for D2's refused for-type), and conformance cases: a written generic impl, a partial instance, an overlap, a failed bound, a derived impl of a generic type with one good and one bad instance.
