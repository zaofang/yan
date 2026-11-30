# 0125: Scoped and checking attributes on a method

- Status: accepted
- Research: #2243 item 1, from RFC 0111
- Rows: pending

## Summary

RFC 0111 lets a method carry `@inline` and `@deprecated` only; every other attribute is E295. The scoped lint attributes (`@expect`, `@deny`) and the body checks (`@forbid`, `@constant_time`) have a clear meaning on one method, but today they can only be written on the impl, where they cover every method. This RFC gives each of them the method as its range, and records which function attributes stay refused on a method and why.

## Decisions

### D1: `@expect` and `@deny` on a method

Recommended: the range of `@expect(code, reason="...")` and `@deny(code)` on a method of an impl is that method: its signature and body, and nothing else in the impl. The rules of 18.2 hold with "method" for "item": an `@expect` that suppresses nothing in its method is W810 at the attribute, a `@deny` of a code that is not a W8xx lint is E278, and an `@expect` on a method of a code denied by the method, its impl, its module or its package is E277. The innermost range acts first: a diagnostic a method's `@expect` suppresses is not seen by an `@expect` on the impl. Alternative: keep these on the impl only; rejected, because an impl-wide `@expect` hides the same lint in methods that were not meant to carry it.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: pending, one for `@expect` and one for `@deny`, each with its case

### D2: `@forbid` and `@constant_time` on a method

Recommended: `@forbid(...)` and `@constant_time` on a method of an impl check that method's body by the rule they have on a function (5.7, E900; 17.4, E424). One check, run on a function body wherever the function is written.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: pending, one for `@forbid` and one for `@constant_time`, each with its case

### D3: attributes that stay refused on a method

Recommended: these stay E295 on a method, because their meaning belongs to something a method is not:

- `@reentrant`: an actor handler is a function, not an impl method (9.6).
- `@cases`, `@explore` and the other test attributes: a test is a `test_` function (18.4).
- `@test_support`: patch protection is per item (18.3); write it on the impl.
- `@limit`: a hard limit is raised for one item (10.4); write it on the impl. One budget per item keeps one place to read it.
- `@export`, `@remote`, `@attribute`, `@kernel` and the attributes of a type or a trait: as RFC 0111 D1.

Alternative: give `@limit` and `@test_support` a per-method range too; rejected, because each would add a second place that states a per-item fact.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: none; R1240 already states it

### D4: methods of a `derived` block and `@prove`

Recommended: deferred, not dropped. A method of a `derived` block is checked once per produced impl, so W810 for its `@expect` needs a count across impls, and `@prove` is not implemented for a single function yet. Until each has its own row and case, D1 and D2 apply to a written impl only and these stay E295. Each is a numbered item in the gap issue.

- Decision: Accepted as written (Antonio, 2026-11-30, blanket acceptance, cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh)
- Row: none

## Spec changes

10.2 (the allowed set and the range of each attribute on a method), 18.2 (the range of `@expect` and `@deny` on a method), the E295 line of the diagnostic catalogue, and one conformance case per attribute.
