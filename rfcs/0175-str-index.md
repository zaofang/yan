# 0175: StrIndex and exact string slicing by byte offset

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437)
- Research: decision record on #3080 (2026-12-09, main 1fc3d492), which weighs char positions, checked byte offsets and an opaque index against Rust, Swift, Go, Zig, C++, Python and Unicode C10
- Decision issue: #3080; implementation: #3168
- Rows: land with the implementing PRs

## Summary

Yan's `str` is UTF-8 and has no O(1) integer indexing (3.3), yet the only way to take part of a string is the lenient Python slice over chars (N50), which costs O(n) per slice and is E504 under `--strict`. Section 3.3 already says slicing takes `StrIndex` values returned by searches, and 17 lists `find -> StrIndex | None`, but no `StrIndex` exists and `std.text.find` returns a Python-style char index with -1 when absent. This RFC defines `StrIndex`, a byte offset with no arithmetic, the functions that produce one, and exact slicing by it: O(1), checked against both ends being char boundaries, never rounded or clamped. Byte offsets as plain integers are reachable only through named, checked functions, so `s[a:b]` keeps one meaning (law 3). Integer slicing is unchanged.

## Decisions

### D1: `StrIndex`

`std.text.StrIndex` is a newtype holding a byte offset into some `str`. It is `Copy`, `Eq`, `Ord`, `Hash` and `Show`. It has no arithmetic and no public constructor from `int`. It is not tied to one string, so a stored span (a pair of indices kept with the string's identity by the program) is legal; a foreign or stale index is caught by the slice check (D3), never silently rounded.

Options:
- A (chosen): opaque byte offset, untied (Swift's `String.Index` over UTF-8 storage, minus its rounding).
- B: plain `int` byte offsets everywhere (Rust `usize`).
- C: char positions (Python, N50).

Evidence:
- C costs O(n) per slice on UTF-8 storage; Python needs PEP 393's fixed-width storage to make it O(1).
- B is O(1), but untyped `i + 1` compiles and then panics on non-ASCII text, Rust's commonest `str` panic.
- A keeps that arithmetic out at compile time. Swift's lesson is that an index must not be silently rounded when misaligned; D3 traps instead, as the Swift String lead proposed.
- Swift's Manifesto concedes opaque indices are hard to serialize; D5's `byte_offset` and `index_at_byte` are the explicit way out and in.

- Decision: A
- Row: (with the implementing PR)

### D2: what produces a `StrIndex`

On `str` and `StrView`:
- `find(part)` and `rfind(part) -> StrIndex | None`: the first or last occurrence (D7).
- `char_indices() -> iter[tuple[StrIndex, char]]`.
- `after(i) -> StrIndex` and `before(i) -> StrIndex`: one char forward or back; `bounds` panic past `end()` or before `start()`, or when `i` is not a boundary.
- `start()` and `end()`: byte offsets 0 and `byte_len()`.
- `index_at_byte(n: int) -> StrIndex | None`: O(1); `None` when `n` is out of `0..=byte_len()` or not a char boundary.
- `index_at_char(k: int) -> StrIndex | None`: O(k), and the name says so; `None` when `k` is out of `0..=char_count()`.

And `i.byte_offset() -> int` on `StrIndex`.

- Decision: as listed
- Row: (with the implementing PR)

### D3: slicing by `StrIndex`

`s[i:j]` and `v[i:j]` in Yan Agent (strict and lenient), and `s[i..j]` and `v[i..j]` in Yan, take `StrIndex` ends; either end may be omitted (`start()` or `end()`).

- The result is a view of the same source in O(1) with no copy where a `StrView` is expected (R1412), and an owned `str` where a `str` is expected.
- The slice is exact. It checks `i <= j <= byte_len()` and that both ends are char boundaries, two compares and two byte tests, and never clamps or rounds.
- On failure it panics with kind `bounds`. The R796 operand fields are the offending byte index and the byte length. The message names the end (`start` or `end` of the slice) and, when the index falls inside a char, that char's byte range.
- A step, `..=`, or a mix of `int` and `StrIndex` ends is E201.

Options:
- A (chosen): exact and checked, panicking.
- B: clamp like the integer slice. Clamping a foreign index hides the bug the type exists to catch, and a clamped end inside a char would have to round (Swift's criticised behaviour) or produce ill-formed text (Go, Zig).

- Decision: A
- Row: (with the implementing PR)

### D4: `v[i]` with a `StrIndex`

`s[i]` and `v[i]` with a `StrIndex` give the `char` that starts at `i`. At `end()`, or when `i` is not a boundary, it panics with kind `bounds` as in D3. `s[k]` with an `int` stays E504.

- Decision: as stated
- Row: (with the implementing PR)

### D5: byte offsets by name

- `slice_bytes(a: int, b: int) -> StrView` checks as D3 and panics with kind `bounds`.
- `get_bytes(a: int, b: int) -> StrView | None` is the same slice returning `None` where `slice_bytes` would panic.
- `is_char_boundary(n: int) -> bool`, O(1); `True` at `0` and `byte_len()`, `False` outside them.

Options for the non-panicking name (R7 reserves `try_` for allocation):
- A (chosen): `get_bytes`. `get` is Yan's existing name for the access that returns `None` instead of panicking (`xs.get(i)` on a list, `d.get(k)` on a dict), and Rust's `str::get(range)`.
- B: `slice_bytes_checked`. Every slice here is checked; the suffix would say nothing.
- C: `checked_slice_bytes`. `checked_` names overflow-checked arithmetic in 17.

- Decision: A
- Row: (with the implementing PR)

### D6: integer slicing is unchanged

Lenient `s[a:b]` stays chars, clamped, O(n) (N50). `--strict` keeps E504, and E504's fix now names `find` and `index_at_char` so the strict reader has a path to an O(1) slice. Changing the meaning of `s[a:b]` with integer ends would give one text two meanings across versions (law 3).

- Decision: as stated
- Row: (with the implementing PR)

### D7: `find` and `rfind` return `StrIndex | None`

`std.text.find` today returns a char index, with -1 when absent (`crates/yan-std/lib/alloc/text.yag`), contrary to 17. It becomes `StrIndex | None`, and `rfind` joins it. Python code `i = s.find(":"); k = s[:i]` is still Python with the types removed (law 10), with narrowing on `None`; this removes Python's sentinel bug, where `s[:-1]` after a failed search silently drops the last char.

The lenient reader adds one rule: `s.find(x) == -1` and `s.find(x) < 0` read as `s.find(x) is None`, and `!= -1` and `>= 0` as `is not None`; the same for `rfind`. Any other integer use of a `find` result is E201 with a fix naming `byte_offset` or `index_at_char`. The rule's N number is assigned with its row.

- Decision: as stated
- Row: (with the implementing PR)

### D8: diagnostics

No new code. A mix of `int` and `StrIndex` ends, a step, or `..=` is E201. A boundary refuted on a stage-0 constant string is E501. An unproven slice check in Yan Agent raises W820 as any other check does (R372 for Yan). E504 gets the fix text of D6. A new code is filed only if E501's catalogue meaning cannot carry a char-boundary goal.

- Decision: as stated
- Row: (with the implementing PR)

### D9: the provenance fact (Fast)

An index returned by `find`, `rfind`, `char_indices`, `after`, `before`, `start`, `end` or `index_at_*` on a source is a char boundary of that source while the source is not mutated. An R340 trusted fact records this, so a slice of the same immutable source by such indices drops the boundary test and keeps only the order compare. A callgrind figure against the #350 baseline goes in the PR that adds it.

- Decision: as stated
- Row: (with the implementing PR)

### D10: never silent

No operation in this RFC rounds an index, clamps an exact slice, or substitutes U+FFFD. Ill-formed UTF-8 is never observable through a `StrView` (Unicode C10).

- Decision: as stated
- Row: (with the implementing PR)

## Spec changes

- 3.3: `StrIndex`, its producers and slicing (D1 to D5, D10).
- 4.5 (R1412): `v[i:j]` and `v[i]` by `StrIndex` beside the char-position forms (D3, D4).
- 13.2: the slice grammar admits `StrIndex` ends (D3).
- 14.1 and 14.4: E504's fix text, the lenient `find` rule (D6, D7).
- 15: `s[i..j]` by `StrIndex` in Yan (D3).
- 17: `StrIndex`, `rfind`, `char_indices`, `after`, `before`, `start`, `end`, `index_at_byte`, `index_at_char`, `byte_offset`, `slice_bytes`, `get_bytes`, `is_char_boundary` (D2, D5, D7).
- 25: E504's fix (D6).
