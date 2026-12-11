# 0183: A body may make a frozen parameter `var`

- Status: accepted
- Research: the R567 live rerun of #3182 (main 9a2b141, 2026-12-09) and its run records, read in #3203
- Rows: R1446

## Summary

The reference loop (21.1, R617) refuses a phase 2 reply that changes a def line. When the spec
phase writes a parameter without `var` and the task needs the body to change it in place, the body
gets E403 and the one fix, `var` on the parameter, is refused as a spec change. This RFC lets a
phase 2 reply add `var` to a parameter of a frozen def line, and nothing else on that line.

## Evidence

In the R567 live rerun, 5 of the first-draft errors behind lost passes were E403 (#3203). All five
are in two tasks, `hard/swap_ends` and `hard/inout_bump`, whose prompts give the signature in its
Python shape (`swap_ends(xs: list[int]) -> None`) and whose hidden tests pass `&v`. In each run the
spec phase kept the prompt's signature, the body wrote through `xs` (E403), and the next reply that
added `var` was refused with "the spec is frozen". One run then stopped, one re-specified, and the
STOP that re-specifies a run is spent on a line the toolchain already knew how to fix.

## Prior art

- **Spec freeze (21.1).** The freeze exists because models rewrite tests and contracts to pass
  them (ImpossibleBench, ICLR 2026). It protects test functions and `pre`, `post`, `ex`,
  `invariant` and `decreases`; the def line is frozen so the body cannot change what callers see.
- **Swift `inout`, C# `ref`, Rust `&mut`.** The call site marks a mutable argument (`&x`), so adding
  the mark to a parameter changes every call. Yan does the same (E404, E405).

## Decisions

### D1: a phase 2 reply may add `var` to a frozen parameter

Options: (a) allow adding `var` to a parameter, and no other change to the def line; (b) keep the
refusal and rely on STOP and re-spec; (c) infer `var` from a body that writes through the
parameter, as R214 infers `var` for a local.

(a) cannot help a body pass tests that the task did not set: a hidden test that calls the function
without `&` fails with E404 once the parameter is `var`, and one that passes `&v` already fails
without it (E405), so the change can only make the def line meet the task as set. Frozen `ex` lines
and tests stay protected (P006), and the automatic fixes of `check_patch` do not edit them. (b)
spends the run's one re-spec, and a model that reads the refusal literally does not use it. (c)
would make a parameter's calling convention depend on its body, so an edit to a body could break
every caller silently; a parameter's mode stays written.

Chosen: (a). The phase 2 prompt says so in one clause.

### D2: nothing else on the def line changes

Types, names, defaults, `uses`, `fail` and the result stay frozen; removing `var` stays refused,
since callers that pass `&` would break.
