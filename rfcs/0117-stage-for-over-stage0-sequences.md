# 0117: `#for` over a stage-0 sequence

- Status: accepted
- Research: #2102 item 6
- Rows: filled in when accepted

## Summary

10.4 says `comptime for` "unrolls over a stage-0 sequence" and does not say what a stage-0 sequence is. On main a `#for` that does not reflect on its target unrolls only over a list literal whose elements fold to constants; any other sequence, in a `derived` block or elsewhere, is refused as not supported (E017). The reflecting form has its own rule (R1171, R1172). This RFC defines the sequence of the non-reflecting form. `#if` and `#expr` in a `derived` block need no decision: R1183's paragraph already allows them and they only lack cases. It proposes no implementation.

## Decisions

### D1: what a `#for` may iterate

The sequence of `#for x in e` is any expression the stage-0 evaluator can run: `e` is evaluated once at stage 0, under the stage-0 language and limits of 10.4, and must give a value whose type implements `IntoIter`. The loop unrolls over the elements the iterator yields, in its order, one copy of the body per element. Lists, arrays, ranges, `Map` and `Set` (in their defined iteration order), a `List` returned by a stage-0 function and the fields of `info(T)` are all one case. The iteration counts against the step budget like any stage-0 loop.

Options:

1. Anything iterable at stage 0 (recommended). `#for` means `for` at stage 0; there is no list of blessed shapes to extend later, and the reflecting form is the same loop over a `List[FieldInfo]`.
2. A list literal, a range and a call returning `List`. Covers the common programs, and each further shape is a spec change.
3. Keep the list-literal limit as permanent. `#for f in info(Self).fields` without `x.(f)` or `f.name` in the body, which a `derived` definition writes to count or to test fields, stays unwritable.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D2: the loop variable

In each copy of the body the target is a stage-0 constant of the element type: usable in `#if`, `#expr`, type positions when it is a `Type`, and as a compile-time argument. Used as a run-time value it is materialized, and an element that cannot be (10.4 Materialization) is E262 at the use, not at the loop. A destructuring target binds each name the same way.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D3: a sequence that is not known at stage 0

A `#for` whose sequence reads a run-time value, or whose type has no `IntoIter`, is an error at the sequence expression, not E017. The reflecting form keeps E291 (R1172). The code for the non-reflecting form is chosen when rows are written: an existing code if its meaning fits without widening, otherwise a new one.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

### D4: `break` and `continue`

`continue` in a `#for` body ends that copy; `break` ends the unrolling. Both are legal only when they are reached under stage-0 conditions alone (`#if`), so the unrolled code has no run-time jump out of a copy; otherwise they are an error at the statement.

Alternative: refuse both in `#for`. Simpler, and a body that wants to skip an element wraps itself in `#if`. Recommended is to allow them because the Yan Core form is an ordinary loop at stage 0 and should read as one.

- Decision: accepted as recommended (Antonio, blanket acceptance, message cmsg_014jqsmRQfVdtFkGwF8cBScEQ7CTRH73qnYrioCb5WZ1Yh, 2026-11-30)
- Row: (R number once accepted)

## Spec changes

10.4 (Code generation: the definition of a stage-0 sequence, the loop variable, `break` and `continue`; Reflection: the reflecting `#for` named as a case of it), the diagnostic catalogue if D3 needs a new code, and conformance cases: `#for` over a range, over a stage-0 function's `List`, over `info(Self).fields` without reflecting on the target in a `derived` block, a run-time sequence, and, citing these rows, `#if` and `#expr` in a `derived` block.
