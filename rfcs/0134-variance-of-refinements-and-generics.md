# 0134: Variance of refinements and generics

- Status: accepted
- Research: #2209, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1253 to R1255

## Summary

Refinement types exist (3.5) and feed the solver (8.6), and a refinement is checked at every construction of and conversion into it (R340). Nothing says whether a refined value converts to its base type, or whether `list[Pos]` is a `list[int]` for a newtype `Pos` over `int`. The checker refuses both today (E201), so a refined parameter cannot even be returned as its base. This RFC states one rule for each: a refinement erases to its base, every type parameter is invariant, and an explicit zero-cost `widen()` converts a container of newtypes or refinements to the container of their bases.

## Decisions

### D1: a refinement erases to its base

Recommended: a refined type `{x: T | p}` is structural. A value of it is accepted where `T` is expected and the predicate is dropped; erasure is always sound. `T` enters `{x: T | p}` only through the check of R340 (proven by the solver or checked at the conversion). Only the outermost refinement erases, because type arguments are invariant (D2). A newtype stays nominal whatever it wraps: it never converts implicitly and `.value` unwraps it (3.5, 14.1).

Prior art: Liquid Haskell takes `{v: Int | v > 0}` as a subtype of `Int` by implication of the predicates; F* and Dafny's subset types do the same. Alternatives: no implicit conversion at all, which forces a cast at every use of a refined parameter and buys nothing, since erasure cannot fail; or full subtyping by implication between two refinements, which needs the solver at every assignment and belongs with 8.6, not with the checker.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1253

### D2: every type parameter is invariant

Recommended: every type parameter is invariant: `list`, `dict`, `set`, `Option`, `Result`, user records and sums, and each parameter type and the result type of a `Fn` type. `list[Pos]` is not a `list[int]`, and `list[{x: i64 | p}]` is not a `list[i64]` (E201). This is the rule R1195 already states for a `Result` and an error union. Declaration-site variance is not added in 0.1.0; it can be added later without breaking programs, since it only accepts more. The `par`/plain/`once` kind order of R815 is unchanged.

Prior art: TypeScript's covariant arrays are its documented unsound hole (a `Dog[]` used as an `Animal[]` accepts a `Cat`); Java's covariant arrays need a store check at run time (`ArrayStoreException`). Kotlin and Scala are sound with declaration-site variance, at the cost of annotations on every generic type. Rust and Swift user generics are invariant.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1254

### D3: `widen()`

Recommended: `widen(x)` converts a value whose type differs from the expected type only where a newtype or a refined type stands for its base type, at any depth (`list[Pos]` to `list[int]`, `dict[str, list[Pos]]` to `dict[str, list[int]]`). The layouts are identical (5.1), so it costs nothing at run time. It consumes `x`; `widen(copy x)` keeps it. It unwraps a newtype only where the newtype's `value` is visible (R1163); elsewhere it is E201. E201 on such a mismatch proposes `widen(...)` as its fix.

Prior art: Haskell's `coerce` with role annotations (Breitner, Eisenberg, Peyton Jones and Weirich, "Safe zero-cost coercions for Haskell", JFP 2016), which is sound exactly because it respects the newtype's visibility; Rust's `bytemuck::TransparentWrapper` does the same for `#[repr(transparent)]` wrappers.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1255

### D4: the Lean core

Recommended: the Lean model of the core (#425) gets D1 and D2 as typing rules: erasure as a rule from `{x: T | p}` to `T`, and no subsumption under a type constructor.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: none; #425 carries it

## Spec changes

- 3.5, rules on the grammar: D1 and D2 (R1253, R1254).
- 10.1: variance and `widen()` (R1254, R1255).

## Implementation

- D1: `yan-check` compares the base type of a refined value (this PR).
- D2: already enforced by E201 in `yan-check` and the Yan Agent checker; cases in this PR.
- D3: not implemented; the case is listed in `tools/conform_xfail.toml` under its issue.
