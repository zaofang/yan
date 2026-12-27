# 0230: A condition, a pattern and an index have their types

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #4416
- Research: no study (no Claude Doc). The evidence is the runs below, at the #4406 fix `20d7b5b8`
  (`yan check`, `yan run` on the interpreter and on Cranelift), the spec's own rules on Yan
  Agent's conditions (R906), on match coverage (R1545, R1546) and on array indexing (11.2), and
  what both surfaces already report for each form.
- Rows: R1557 (D1), R1558 (D2), R1559 (D3), with their conformance cases in the same PR (case with row, #1025).

## Summary

Yan Core accepts an `if` whose condition is not a `bool`, a `match` whose patterns are of
another type than its scrutinee, and an index into a list that is not an integer. No Yan Core
row says what type each must have, and the two backends disagree on all three: one refuses the
program at run time or at compile time, the other runs it to a wrong result or reads a pointer
as an integer. Both surfaces already reject each one with E201 before it reaches Yan Core. This
RFC gives Yan Core the same three rules, E201 at the operand or the `match` (D1 to D3), checked
by the comparison a binding's value already meets (`Cx::fits`), so an operand of unknown type
still fits (R901).

## Evidence

- **What the base does.** `yan check` and `yan run` at `20d7b5b8`, Yan Core:

  | Program | check | interpreter | native | this RFC |
  | --- | --- | --- | --- | --- |
  | `if s` with `s: Str` | accepted | refuses: "condition is not a bool" | runs the `then` branch (`1`) | E201 |
  | `match s` with `s: Str`, a `Shape` pattern and `_` | accepted | runs `_` | E017 "this pattern in native code" | E201 |
  | `xs[s]` with `xs: List[i64]`, `s: Str` | accepted | refuses: "non-integer index" | panic(bounds) at the string's address as the index | E201 |

  Both refusals are `unsupported` in the interpreter (`vm.rs`); native code compiles the
  condition and the index as machine words. No conformance case changes result with the three
  rules, and `yan check` over the tracked `.yag`, `.yn` and `.yir` files of `selfhost/`,
  `examples/` and `crates/yan-std/lib` reports the same diagnostics before and after.
- **What the surfaces do.** The same programs written in Yan and in Yan Agent, at the same
  commit:

  | Form | Yan | Yan Agent | Yan Agent `--strict` |
  | --- | --- | --- | --- |
  | `if s` on a `str` | E201 "expected `bool`, found `str`" | N15, normalized to `s != ""` | E201 |
  | `match s` on a `str` with a `Circle` pattern | E201 "pattern `Circle` cannot match a `str`" | E201, same message | E201 |
  | `xs[s]` with `s: str` | E201 "expected `int`, found `str`" | E201 | E201 |
  | `xs[i]` with `i` an `i32`, `u8`, `bool` or `float` | E201 "expected `int`" each | E201 each | E201 each |
  | `d[k]` on a `Map` with a key of another type | E201 "expected `str`" | E201 | E201 |

  Yan Agent's lenient reader rewrites a truth test to the explicit comparison (N15, RFC 0045
  D9, R906), so what reaches Yan Core is a `bool` in every mode, and its strict mode reports
  every other condition as E201. A tuple pattern of another arity is E201 in both surfaces too
  (`E201.tuple_pattern_match_2`). An index is the surfaces' `int`, which both lower to Yan Core's
  `i64` (`yan view --as yir`); no surface accepts another integer width as an index.
- **Map indexing is already checked.** Yan Core reads a `Map` through the call
  `std.dict.index[K, V](let d, let k)` (both surfaces lower `d[k]` to it), and a key of another
  type is already E201 at the argument by the call check. No rule is needed for it.
- **The spec's nearby rules.** R906 (RFC 0045 D9) covers the Yan Agent reader only. R1545 and
  R1546 say how a `match` is checked for coverage over the values of its scrutinee's type, and
  `cover.rs` treats a constructor of another type as covering nothing ("an error reported
  elsewhere") without anything reporting it. 11.2's "Positional axes index by integer" is prose
  about labelled arrays, whose storage is a list (R1501, R1502), and 3.5 says records and sums
  are nominal and tuples structural, which is the comparison D2 applies part by part.
- **The surfaces' `if e is P` and `let P = e else d` lower to a `match`** (Yan at
  `20d7b5b8`: `let Some(r) = o else return 0` and `if s is Shape.Circle(r)` each print as one),
  so D2 covers them in Yan Core, which has no other refutable pattern form.
- **Other languages.** A condition is `bool` in Rust (the Reference, "if expressions"), Swift
  and Kotlin, with no implicit truthiness; each pattern of a Rust `match` must have the
  scrutinee's type (E0308, "mismatched types" in a pattern), as in OCaml and Haskell; and a Rust
  slice index is `usize` or a range of it (`SliceIndex`), with no implicit conversion from
  another integer type or from anything else.

## Decisions

### D1: an `if` or `comptime if` condition is a `bool`

The condition of an `if` or `comptime if` is a `bool`: a binding of type `bool` or a refinement
of it (R1264), or a `bool` literal. Any other, an integer, a string, a newtype of `bool`, a
comptime integer, is E201 at the condition. A condition of unknown type fits (R901).

Options weighed:

- (A) E201 at the condition, through the comparison a binding meets. Yan Core keeps no truth
  test of its own, and both surfaces already write the explicit comparison (N15) or report E201,
  so no surface program changes. Chosen.
- (B) Define a truth test in Yan Core, as Yan Agent's lenient reader does. It would be a second
  place to decide what a `str` or a list means as a condition, which N15 already decides, and it
  would make the native backend's string-as-word reading look like a feature. Rejected.
- (C) Leave it unchecked. The backends disagree (one refuses, one branches on an address).
  Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1557

### D2: each pattern of a `match` is of its scrutinee's type

Each pattern of a `match` is of its scrutinee's type, and each part of it of the type of the
field, element or alternative it meets. A constructor pattern, written with fields or as a bare
variant name, names a constructor of that type: the record itself, or a variant of the sum,
bare or after its sum's name, `Option` and `Result` among them. A literal or range pattern's
literals fit the type as a literal bound at it does. A tuple pattern has as many parts as the
tuple type, and a slice pattern matches a `List`, `View`, `MutView` or `Array`. A union matches
a pattern one of its members does. A scrutinee whose type's values the module cannot name, a
type parameter or a std type the module does not declare, is not checked, as R1545 does not
check its coverage. E201 at the `match` otherwise, naming the part that does not fit. This is
what the surfaces' `if let`, `e is P` and `let P = e else d` lower to.

Options weighed:

- (A) E201 at the `match`, naming the part, from the same type facts the coverage check reads.
  Same message as the surfaces' (`E201.pattern_match`). Chosen.
- (B) Treat a pattern of another type as one that never matches, so only coverage (E503)
  reports it. A `match` with `_` would still compile a dead arm that the interpreter and native
  code read differently, and a pattern naming a constructor the scrutinee cannot hold is a type
  error in every language cited. Rejected.
- (C) Leave it unchecked. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1558

### D3: an index into a list is an `i64`

An index into a `List`, `View`, `MutView`, `Deque` or `Array`, in a read and in an assignment's
target, is an `i64`: a binding of type `i64` or a refinement of it, or an integer literal. Any
other, a string, a `bool`, a float, another integer width, is E201 at the index. A `Map` is
read through `std.dict.index`, whose key is already checked at the call, and stays as it is.

Options weighed:

- (A) `i64` only, the surfaces' `int`. Every surface index is one, the std functions that take
  a position take an `i64` (`std.list.remove_at`, `std.list.slice_clamped`), and the backends
  index by a 64-bit word. Chosen.
- (B) Any integer type, converted at the index. No surface writes one, the interpreter and
  native code would each need a conversion with its own range check, and an implicit widening
  is what 3.4 forbids ("no implicit widening or narrowing", R656). Rejected.
- (C) Leave it unchecked. Native code reads a pointer as the index. Rejected.

Yan Core has no range index: a surface slice `xs[a:b]` lowers to a call
(`std.list.slice_clamped`), whose bounds are checked as its arguments, so D3 needs no rule for
one.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1559

## Spec changes

- 3.5, Rules on the grammar, after the literal-sized arrays rule: D1, D2 and D3.
