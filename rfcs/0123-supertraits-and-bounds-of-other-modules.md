# 0123: Supertraits and bounds that name a trait of another module, and supertraits with type arguments

- Status: accepted
- Research: none
- Rows: R1241, R1242 (D1); D2 rows land with its implementation

## Summary

RFC 0112 added supertraits with the grammar `tpath {"+" tpath}`. Two holes of its first implementation need a decision (#2140 items 2 and 3): what a supertrait or a bound that names a trait of another module means, and whether a supertrait takes type arguments as a bound does.

## Decisions

### D1: a supertrait or a bound names a trait of another module by its path

Options:
- A (recommended): the path of a supertrait or of a bound resolves as a type's path does, with the same visibility rule (E287 for a private trait of another module, `pub` only across a package). R1211 to R1214 hold whichever module declares each trait. A path that names no trait is E200.
- B: supertraits and bounds name traits of their own module only; a trait of another module is re-declared or the path is an error.

A is what `impl m.Tr for T` (R1183) and every type path already do; B would make a library's traits unusable as bounds by its dependents.

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30 (cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: R1241, R1242

### D2: a supertrait takes type arguments

Options:
- A (recommended): a supertrait is written as a bound is, `tpath ["[" type {"," type} "]"]`, in Yan and Yan Core: `trait Parsed: From[str]`. The arguments may name `Self` and the trait's own parameters. An impl of the trait for `T` requires an impl of the supertrait at those arguments for `T` (E296), a bound on the trait satisfies a bound on the supertrait at the same arguments (R1212), and `TraitInfo.supers` lists the applied trait.
- B: supertraits stay bare paths; a generic trait is never a supertrait.

A keeps one grammar for "a trait at arguments" in both places it is written. It depends on bounds with type arguments (`T: From[str]`) and on user-declared generic traits, both refused by the toolchain today (E017), so it is accepted here and implemented with them; until then `trait A: From[int]` stays a syntax error (E100).

- Decision: option A, accepted under the lead's standing acceptance of 2026-11-30 (cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh); implementation deferred, not dropped
- Row: assigned in the implementing PR

## Spec changes

10.2 (supertraits, bounds). D2 later: 10.2, 15 (`traitdef`), 3.5 (Yan Core trait item), 17.3 (`TraitInfo`).
