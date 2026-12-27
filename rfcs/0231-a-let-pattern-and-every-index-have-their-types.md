# 0231: A `let` pattern and every index have their types

- Status: accepted (2026-12-27, under standing acceptance #2437); issue #4420
- Research: no study (no Claude Doc). The evidence is the runs below, at the #4416 fix `c398ef83`
  (`yan check`, `yan run` on the interpreter and on Cranelift), the spec's own rules on patterns
  (R1558), indexes (R1559), `Str` (3.3, R1426) and `bytes` and `bytearray` (R579, R585), and
  what both surfaces already report for each form.
- Rows: R1560 (D1), R1561 (D2), R1562 (D3), with their conformance cases in the same PR (case with row, #1025).

## Summary

RFC 0230 gave a `match` pattern its scrutinee's type (R1558) and a list index its `i64` (R1559).
Three forms stay unchecked in Yan Core: a `let` or `var` pattern of another type than the one
it declares, an index into a `Bytes` or `ByteArray`, and an index into a type Yan Core does not
index at all, such as a `Str`. Each passes `yan check`, and the backends crash, read an address
as an index or refuse the program at run or build time. This RFC checks each with the
comparison R1558 and R1559 already use, E201 at the pattern or the index (D1 to D3). It amends
R1558 and R1559, whose text names only a `match` and five indexed types.

## Evidence

- **What the base does.** `yan check` and `yan run` at `c398ef83`, Yan Core:

  | Program | check | interpreter | native | this RFC |
  | --- | --- | --- | --- | --- |
  | `let (a, b): Tuple(i64, i64, i64) = t` | accepted | panic(unreachable) at the `let` | E017 "this pattern in native code" | E201 |
  | `let P { x: n }: Q = q` | accepted | panic(unreachable) | E017 "this pattern" | E201 |
  | `b[s]` with `b: Bytes`, `s: Str` | accepted | refuses: "non-integer index" | panic(bounds) at the string's address as the index | E201 |
  | `ba[s] = 7` with `ba: ByteArray` | accepted | refuses: "non-integer index" | panic(bounds) at the address | E201 |
  | `let e: i64 = ba[w]`, `w: i32` | accepted | runs | runs | E201 (twice: the index, and a `u8` element bound as `i64`) |
  | `t[i]` with `t: Str`, `i: i64` | accepted | refuses: "projection on Str" | E017 "indexing a non-list" | E201 |

  No conformance case changes result with the three rules (2532 cases, per-case diff empty), and
  `yan check` over the 238 tracked `.yag`, `.yn` and `.yir` files of `selfhost/`, `examples/`
  and `crates/yan-std/lib` prints the same output before and after.
- **What the surfaces do.** Both reject a destructuring of another arity with E201 ("cannot
  unpack `(int, int, int)` into 2 targets"), both reject a `bytes` or `bytearray` index that is
  not an `int` with E201 ("expected `int`, found `str`"), and both lower `b[i]` to the Yan Core
  index `b[i]` bound as a `u8` (`yan view --as yir`). A `str` index by an `int` is E504 in both
  (14.1, 15); an `int` or an optional indexed is E017 in both ("indexing a `int` as a place").
- **The spec's rules.** R579 gives `bytes` the method `b[i] -> u8` (panics with `bounds`) and
  R585 gives `bytearray` `b[i]` and `b[i] = x`, each by an `int`; both backends index a `Bytes`
  and a `ByteArray` as a run of bytes (`index_byte` in the interpreter, `byte_at` in native
  code). 3.3 says a `Str` has no integer indexing, and the surfaces read `s[i]` by `StrIndex`
  through `std.text.char_at_index` (R1426), so no Yan Core program indexes a `Str`. A tuple's
  parts are its fields `_0`, `_1` (3.5), and a `Map` is read by `std.dict.index` (R1559).
- **Other languages.** A `let` pattern has its binding's type in Rust (E0308), OCaml and
  Haskell, as a `match` pattern does; Rust indexes `[u8]` and `Vec<u8>` by `usize` as any
  slice, and indexing a type with no `Index` implementation is a type error (E0608).

## Decisions

### D1: a `let` or `var` pattern is of its declared type

A `let` or `var` pattern is of its declared type as a `match` pattern is of its scrutinee's
(R1558), part by part: a tuple pattern has as many parts as the tuple type, a constructor
pattern names a constructor of it, and a literal part fits its part's type as a bound literal
does. Any other is E201 at the pattern, naming the part that does not fit. A declared type
whose values the module cannot name takes any pattern, as a `match` scrutinee's does. Amends
R1558, which names only a `match`.

Options weighed:

- (A) E201 at the pattern, through the comparison R1558 applies to a `match` (`pats_fit`).
  One rule for both pattern forms Yan Core has, and the surfaces already report each case.
  Chosen.
- (B) Lower a `let` pattern to a one-arm `match` before the check. It would move the error to
  a `match` the program does not contain, and still leave the backends' `let` paths unchecked.
  Rejected.
- (C) Leave it unchecked. The interpreter panics `unreachable`. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1560

### D2: a `Bytes` or `ByteArray` is indexed by an `i64` and holds `u8`s

An index into a `Bytes` or `ByteArray`, in a read and in an assignment's target, is an `i64`
as R1559 says for a list, and the element it reads or writes is a `u8` (R579, R585). Any other
index is E201 at the index, and an element bound or assigned at another type is E201 as any
element read is (R1264). Amends R1559, which names `List`, `View`, `MutView`, `Deque` and
`Array` only.

Options weighed:

- (A) Name the two types in the one table of what Yan Core indexes (`lent::elem_ty`), element
  `u8`, so R1559's check and the element read's comparison cover them. Chosen.
- (B) A rule of their own for byte indexes. It would be a second place that decides what an
  index reads. Rejected.
- (C) Leave it unchecked. Native code reads a pointer as the index. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1561

### D3: an index into a type Yan Core does not index is E201

Yan Core indexes a `List`, `View`, `MutView`, `Deque`, `Array`, `Bytes` and `ByteArray` and
nothing else. An index, read or in an assignment's target, into a value whose type the module
can name (as R1558 reads it: a scalar, `Str`, `BigInt`, a tuple, `Option`, `Result`, a `Map`,
a `Set`, or a record or sum it holds) and that is not one of them is E201 at the index. A
value whose type the module cannot name, such as a type parameter or a std type it does not
declare, is not checked.

Options weighed:

- (A) E201, the code of a value of the wrong type, at the index. No Yan Core row names a code
  for it, and R1559 already reports the index itself as E201. Chosen.
- (B) E504 for a `Str` and E201 for the rest. E504 is the surfaces' code for their integer
  index on a `str` (14.1), which the lenient reader rewrites (N12); in Yan Core a `Str` is one
  of many types with no index, and two codes would split one rule. Rejected.
- (C) E017, as both backends do now. An index of a type with no index is a type error, not a
  missing feature. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-27
- Row: R1562

## Spec changes

- 3.5, Rules on the grammar, after R1559: D1, D2 and D3.
