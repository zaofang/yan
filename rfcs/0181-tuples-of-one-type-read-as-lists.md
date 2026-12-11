# 0181: Tuples of one type read as lists

- Status: accepted
- Research: the R567 live rerun first drafts (main 9a2b141, 2026-12-09, `bench/r567/results/s1-live-2026-12-09`, #3182), rechecked at main f79e150, 2026-12-11 (#3202)
- Rows: R1437

## Summary

A tuple whose elements all have one type is already a sequence for `for` (R810): it visits the
elements in order. Every other sequence read on it was an error: `x in t` was E201 (`in` on a
`tuple[int, int, int]`), `len(t)` was E201 and `t.len()` E200, and `t[i]` with `i` a variable was
E201 (indexed by a literal). Python reads all four, and first drafts write them: in the R567 rerun
they account for 5 of the E201 diagnostics on the tasks the Yan Agent arm lost (HumanEval_124 tests
a month against `(1, 3, 5, 7, 8, 10, 12)`; mbpp_205 walks a `tuple[int, int, int, int, int, int]`
by index). This RFC makes a tuple of one type the list of its elements for those reads, with the
list's meaning, and keeps a tuple of mixed types and every write as they are.

## Prior art

- **TypeScript.** A tuple type `[number, number, number]` is a subtype of `readonly number[]`;
  `t.includes(x)`, `t.length` and `t[i]` with a `number` index all type-check, and the element type
  of a homogeneous tuple is its one type.
- **Rust, C++.** The homogeneous fixed-size product is `[T; N]` and `std::array<T, N>`, which have
  `contains`, `len` and runtime indexing with a bounds check; heterogeneous tuples have none of them.
- **Python.** A tuple is a sequence of any element types; Yan Agent keeps the static tuple type, so
  only the one-type case has an element type to give these reads.
- **Scala, Swift.** Heterogeneous tuples only; a runtime index gives `Any` (Scala
  `productElement`) or does not exist (Swift). Yan has no `Any`, which rules this out for mixed
  tuples.

## Decisions

### D1: `in`, `len` and a non-literal index read a tuple of one type as a list

Options: (a) a tuple of one type is the list of its elements as the right operand of `in` and
`not in`, in `len(t)` and `t.len()`, and when indexed by anything but an integer literal `k >= 0`;
(b) keep the errors and add a fix that writes the tuple as a list; (c) leave it as is. (c) keeps 5
lost first-draft passes and an inconsistency with R810, which already treats the same tuple as a
sequence. (b) asks the author to change the type of a value whose type is right and whose shape the
function signature often fixes (mbpp_205 takes and returns a six-tuple). (a) follows TypeScript and
the fixed-size arrays of Rust and C++, gives each read the meaning it has on a list (`in` by `==`
as `std.list.contains`, an index outside the tuple panics with kind `bounds`, a negative literal
counts from the end by N16), and shares the one tuple-to-list lowering that `for` uses (practice
12). A literal `k >= 0` keeps the static element `_k` and its E201 when it is out of range.

- Decision: (a), under standing acceptance (#2437), 2026-12-11.
- Row: R1437

### D2: no write through a non-literal index, and no change for mixed tuples

An element is assigned only through a literal index: `t[i] = v` with a variable `i` stays E201,
because the list read in D1 is a copy and a write to it would be lost (practice 13, fail loud). A
tuple whose element types differ has no element type for these reads and stays E201 for each of
them, as it does in `for` (R810).

- Decision: as proposed, under standing acceptance, 2026-12-11.
- Row: R1437

## Non-goals

The other E201 classes of #3202 (`int` and `abs` of a `bigint`, integer literals outside `int`) are
not tuples and get their own decisions.

## Spec changes

14.1 (Tuples, R216): the sentence after R810.
