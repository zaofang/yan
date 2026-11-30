# 0108: A union error type in a `Result` annotation

- Status: accepted
- Research: none; found under #2067 (item 2, Yan Agent part)
- Rows: R1193 to R1195

## Summary

Spec 13 already writes the Yan Agent type grammar as `"Result[" type "," errtype "]"` with `errtype = base {"|" base}`, and spec 8 says Yan Agent must spell an anonymous error union out. On main (295b535, 2026-11-30) the toolchain reads `Result[T, A | B]` in an annotation as E017. Elaboration writes exactly that type for the `let` of a `try` or `else` on a callee with a union `fail` (R1173), so the printed Yan Agent does not parse back. The grammar is therefore not the open question; what a union means inside `Result` is, because spec 14 says nothing about the identity of two unions or about moving a `Result` value between them. This RFC fixes those two points and does not change the Yan Core grammar line (another thread owns it). It proposes no implementation.

## Decisions

### D1: identity of an error union

Two unions are the same type when they hold the same members, whatever the written order, and a duplicate member is dropped. Nested unions do not occur: `A | (B | C)` is not in the grammar, and a named sum is a single member, never spread. The canonical form (spec 14) prints members in one fixed order so that print and parse round-trip.

Options weighed:

1. Set identity, canonical order by qualified name (recommended). `try` writes the callee's members then the closure's (R1173); that is an accident of elaboration and must not show in the type. A set is also what `?` already assumes when it asks whether the callee's error is "contained" in the caller's union.
2. Ordered identity: `A | B` and `B | A` differ. Simplest to parse, but the same call elaborated through two paths gives two types, and every `?` in between needs a conversion.
3. Keep E017 and require a named sum for any `Result` annotation over several errors. No parser work; the printed `let` of a `try` still cannot be spelled, so round-trip stays broken for every `else` on a union callee.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: R1193

### D2: `Result[T, A | B]` is the reified form of `T fail A | B`

`Result[T, E]` with `E` a union is accepted wherever `Result[T, E]` is (annotated binding, `Result`-typed parameter, field, `match` scrutinee, `v?` per the `Result`-value rule). It is the type of the reified call of a function declared `-> T fail A | B`. A member that is not a nominal type, or a union of more than 8 members, keeps the existing rule for `fail` unions (lint W805 at 9).

Options weighed:

1. Accept it with the same member rules as a `fail` union (recommended). One rule, one place; the annotation and the signature cannot disagree.
2. Accept it only in elaborator-written lets, not in user text. Round-trip works but a user cannot name the type they are handed, which defeats Yan Agent's rule that every type is spelled.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: R1194

### D3: no implicit widening of a `Result` value

A `Result[T, A]` is not a `Result[T, A | B]`. A value moves to a wider union through `v?` in a function whose `fail` contains `A` (injection, no conversion), through `match`, or through `else`. Widening on assignment is deferred, not dropped: it can be added later as an implicit injection without breaking any program this RFC accepts, whereas removing it would break programs.

Options weighed:

1. Invariant in the error type (recommended). The long-term rule stays small, and the `Err` arm has one static shape, which the native backend needs to lay out the value.
2. Covariant with implicit injection. Convenient, but the injection allocates a tagged value at an assignment that reads as a no-op, and it makes E313 reachable from assignment.

- Decision: accepted as recommended (Antonio, "Accept everything", message cmsg_014jqsmRQfVdtFkGwF8cBScEVAFTMN4xkv9hyiNT6k3ajE, 2026-11-30)
- Row: R1195

## Spec changes

- 14.1: one sentence on `Result[T, A | B]` after the `Result[T, E]` sentence; the canonical member order (D1) in the canonical-form section of 14.
- 8: the sentence on anonymous unions gains "and as the `E` of `Result[T, E]`".
- 13: no grammar change; the existing `errtype` in `Result[...]` is now implemented.
- 25: no new code. A union that breaks the member rules reports the existing code of its `fail` form.
- Conformance: a Yan Agent case that binds `Result[int, A | B]`, a case that writes the members in the other order, a case that prints and re-reads the `let` of an `else` on a union callee.
