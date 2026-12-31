# 0115: A written impl against its trait: defaults and conformance

- Status: accepted
- Research: #2102 item 4
- Rows: R1215, R1216, R1225, R1226, R1358

## Summary

10.2 says a trait's signatures may have default bodies and says nothing else about what an impl must contain. On main a written impl does not get the trait's defaults, and its methods are not compared with the trait: a missing method, an extra one and a different signature are all accepted. Derived impls are complete because the `derived` pass copies the defaults in and R1182 checks the block. This RFC gives a written impl the same rules. It proposes no implementation.

## Decisions

### D1: an impl is completed with the trait's defaults

Every impl of a trait, written or derived, has exactly the trait's methods: the ones it defines, plus the trait's default for each method it leaves out. A default body is checked once at the trait, generically over `Self: Tr`, and is specialized per impl with `Self` bound to the for-type. The `derived` pass and written impls share one completion step.

Alternative: defaults only through `@derive`. A trait with a default and no `derived` block would then have a default no impl can use.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D2: what a written impl must contain

A written impl defines every method without a default exactly once, may define a method with a default (the definition replaces it), defines nothing that is not a method of the trait, and fixes every associated type exactly once. Each breach is an error under one new code for impl conformance: a missing method or associated type at the impl's trait path, naming each one missing; a second definition, a definition that names no method of the trait and a type member that names no associated type at that definition, with the trait as a label.

Options:

1. One new code for written impls (recommended). The trait is well formed and the impl is at fault, so the report is at the impl.
2. Reuse E293. E293 is reported at the trait and means the `derived` block is malformed; an impl's error under it would point the reader at the wrong declaration.
3. Reuse E221 at the first use. The error would appear only when the method is called, far from the impl.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D3: the signature rule

A definition in an impl has the signature of the trait's method after substituting the for-type for `Self`, the impl's trait arguments for the trait's parameters and the impl's associated types: the same parameters (names, modes and types, in order), result type, `from`, `fail` type and `uses` clause. Contracts are not written again; the trait's contracts apply to the definition. The comparison is the one R1182 uses for a `derived` definition, one function for both. A difference is reported under D2's code at the differing part of the definition, with the trait's signature as a label.

Options:

1. Exact match (recommended). One rule for written and derived definitions; a call through the trait and a call on the concrete type mean the same thing.
2. Refinement: a definition may declare fewer `uses`, no `fail` or a subtype result. Callers of the concrete type gain a little, and every refinement becomes an API promise the impl's author did not state. Deferred, not dropped: it can be added later without breaking any exact impl.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D4: impls that are not trait conformance

`From` impls and subscript impls are read by their own rules today (`from_impl`, `is_index_impl`). They are impls of std traits and follow D1 to D3 like any other; the special reading stays only as their lowering.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

## Spec changes

10.2 (a new item on impl completeness and the signature rule), 10.4 (the Derives paragraph points at the shared completion and comparison), the diagnostic catalogue (one new code), and conformance cases: a default used by a written impl, a default replaced, a missing method, an extra method, a signature that differs in a parameter and one that differs in `uses`, a missing associated type.

Existing programs: an impl that today omits a method without a default or adds an extra one becomes an error. Existing conformance cases that do so are the lead's to edit.
