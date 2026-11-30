# 0146: a type the module declares hides a std type of the same name

- Status: accepted
- Research: #2320 item 9
- Rows: R1274

## Summary

`type Cell[T] = { item: T }` in a module, then `impl Shown for Cell[int]` and `Cell(item: 1).text()`, was E201 "expected `Cell[int]`, found `Cell[int]`": a written `Cell[int]` read as the std `Cell`, while the constructor made the module's type. The rule for method resolution (17.2) already puts the module's own names before the prelude; type names did not follow it.

## Decisions

### D1: module declarations come first

A type name written in a module resolves to a record, sum, alias or generic type the module declares before it resolves to a std type, so a declared `Cell`, `Rc` or `Entity` is the module's, at every arity.

Options:

1. Module first (recommended). One order for functions and types; a program never reads a std name where it declared its own.
2. E-code for a declaration that names a std type. Breaks programs that were legal at arity 0 (`type Cell = { n: int }` already runs), and the std type stays reachable by its module path.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: R1274

## Spec changes

17.2 (one sentence), row R1274, case `shadow_std_type_generic`.
