# 0259: The elements of a fused comprehension, on demand

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1664, R1665

## Summary

R480 says that a list comprehension which is only iterated is never built, and that "results cannot
change, because allocation is not observable". Both cannot hold: an element that panics, and a loop body
that prints or stops early, tell a built list from one that is not. This says what a program sees.

## Decisions

### D1: when an element is computed

`for y in [10 // x for x in xs]: io.print(y)` over `[5, 2, 0]` prints nothing if the list is built first,
and `2` and `5` if it is not; then it panics. Options:

(a) As if built, always. With a body that has an effect and an element that may panic, every element has
to be computed before the body runs and is needed again after it. That takes the list, or each element
twice, so R480's "MUST" fails for most loops over integers: `x * 2` may overflow.
(b) As if built, and fused only where nothing can tell. The same program then allocates or not by whether
the compiler proves that no element panics, which a programmer cannot read from the text.
(c) On demand: each element is computed when the loop takes it, on every backend.

(c) is what the language does with the adapters that R480 lowers to: `xs.iter().map(f)` computes an
element when it is pulled (17.3), and native code refuses a chain that it would evaluate early
(`lower/eager_order.rs`, #4647). It is also what the argument form means where it comes from: N18 reads
`any(e for x in xs)`, and Python's generator expression stops at the first true element (PEP 289). Rust's
iterators and Haskell's fusion give the same order. What changes is which panic a program that panics
reports, what it printed before, and that a loop which stops early does not meet a later element's panic.

- Decision: (c), 2027-01-01
- Row: R1664

### D2: which comprehensions are built

Under (c), an element with an effect would interleave it with the body's, and a body that changes what the
elements are computed from would change the elements. `for k in [k.copy() for k in d.keys()]: d.remove(k)`
is the usual way to remove while going over what was there, and has to keep its meaning. Options: (a) an
error in those cases; (b) build the list there, as today. (a) refuses programs that are right. (b) keeps
each of them, and its rule can be read from the text: an effect in the element, or a write in the body to
something the comprehension reads.

A reduction (`sum`, `min`, `max`, `len`, `extend`) takes every element before it does anything a program
sees: an integer `sum` is exact and is checked once, at its end (R382), and `min` and `max` of no element
panic at the end. So D1 and D2 ask nothing of them, and their elements may have any effect.

- Decision: (b), 2027-01-01
- Row: R1664

### D3: `@forbid(alloc)`

5.7 refuses every list comprehension in such a function, since it was always built. It now accepts the
ones that are not, by the same pass that fuses them, so the check and the code cannot disagree.

- Decision: as stated, 2027-01-01
- Row: R1665

## Left out

The `sum` of floats in the order of 9.3, `min` and `max` of values that own heap blocks, and `collect`
are still built (#5146).

## Spec changes

13.2 (the R480 paragraph) and 5.5.
