# 0112: Supertraits

- Status: accepted
- Research: none
- Rows: filled in when accepted

## Summary

Traits have no supertrait syntax, so `implements(T, Tr)` (10.4) has no implication to follow: a parameter bounded by `Ord` does not satisfy `Eq`. This RFC decides whether to add supertraits, so that `implements` and bound checking (E221) follow them. #2023 item 18 waits on D1.

## Decisions

### D1: add supertraits

Options:
- A (recommended): `trait Ord: Eq` lists supertraits. An impl of `Ord` for `T` requires an impl of `Eq` for `T` (new E code). A bound `T: Ord` also satisfies `Eq`; `implements(p, Eq)` of such a parameter is true; `info(p).bounds` lists written bounds only, in written order.
- B: no supertraits; `implements` stays exact membership, as R1190 and R1191 say today.

Consequence of A: grammar change in both parsers (`crates/yan-yn/grammar/yn.ebnf`, Yan Core `selfhost/s0/core_parse.yn`, `core_print.yn`, `parse_edge/all_forms.yir`), a `TraitInfo` field `supers: list[Type]`, and cycle detection.

- Decision: option A, accepted by Antonio 2026-11-30 (cmsg_014jqsmRQfVdtFkGwF8cBScEJF9CQSKLxygCmPWEvTAb2K)
- Row: (R number once accepted)

## Spec changes

10.1 (trait declaration), 10.4 (`implements`), 17.3 (`TraitInfo`), 3.5 (Yan Core trait item).
