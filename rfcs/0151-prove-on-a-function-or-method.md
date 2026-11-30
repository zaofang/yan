# 0151: `@prove` on a function or method

- Status: accepted
- Research: #2334
- Rows: R1290

## Summary

RFC 0147 fixed the goals of the `prove` level for a module marked @@prove and under `--level prove`, and left `@prove` on one function or method to its own RFC (#2334 steps 2 and 3). Row 10.2 already lists `@prove` as a function attribute. This RFC says which goals it covers and what an unproven one is.

## Decisions

### D1: the scope

Recommended: `@prove` on a function puts the goals sited in its body under the level: each `ensures` of the function at its `return` and at the end of its body, and each `requires` of a module function at each call in the body, as RFC 0147 D2 fixes them. A goal at a call from outside the function belongs to the caller's scope. Alternative: also make the function's `requires` goals at every call of it; rejected, because the caller's scope decides whether its call sites are checked, and one function's attribute must not change another's diagnostics.

### D2: the code

Recommended: an unproven goal in a `@prove` function or method is E603, as in a @@prove module; under `--level prove` elsewhere it stays W420. Alternative: W420 unless the module is marked; rejected, because the attribute exists to refuse the fallback.

### D3: methods

Recommended: the methods of a written impl take `@prove` with D1 and D2 unchanged, added to the list RFC 0125 fixed. A `sub`, a derived block's method and an `unsafe fn` (R1014) take no new meaning from it and keep E295 or the existing rule.

## Spec changes

8.5: one paragraph after R1277. 10.2: the `@prove` row names the method. Rows: R1290. Cases: an unproven goal in a `@prove` function and in a `@prove` method (E603, with an unmarked sibling that stays clean), and a function and method whose goals the solver proves.
