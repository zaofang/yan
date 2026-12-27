# 0209: Packed places at every depth, and generic fixed layouts

- Status: accepted (2026-12-24, under standing acceptance #2437; issue #2160)
- Research: no study (no Claude Doc). The evidence is the recheck of #2160's twelve items at
  main `551d4fdd` and the repros below, run on the interpreter, Cranelift and `--ub`.
- Rows: R1508 (D1), R1509 (D2), R1510 (D3), with their conformance cases in the same PR (case
  with row, #1025). R1507 is left to the open PR #4247, which allocates it.

## Summary

RFC 0083 D5 says a field of a packed type whose alignment exceeds the packing "cannot be
borrowed, taken by `inout` or matched by reference". The L1 rule checks one form of that: an
`&x.f` argument whose `f` is a field of the packed record `x`. A place one step further down
(`&w.h.len`, where `h` sits in a `packed(1)` record) and the receiver of a `var self` method
(`w.h.grow()`) pass with no diagnostic, and both are inout borrows of a place the packing
under-aligns. This RFC states the rule as a property of the place, says which borrows it covers
and which reads are values, and fixes a false E916 that keeps a generic record from having a
fixed layout at all.

## Evidence

- **Repros at main `551d4fdd`**, the same on the interpreter, Cranelift and `--ub`:
  - `@layout(ordered) class Header` (`tag: uint8`, `len: uint32`) inside
    `@layout(ordered, packed(1)) class Wire` (`kind: uint8`, `h: Header`): `bump(&w.h.len)` with
    `def bump(var n: uint32)` runs and prints `4`. `len` is at offset 1 + 4 = 5 of `Wire`, and
    `Wire`'s alignment is 1, so an inout `uint32` there is under-aligned. `bump(&w.h)` is E917
    already: the rule looks at the last step only.
  - `def grow(var self: Header)` called as `w.h.grow()` runs and prints `4`, directly and through
    a trait method (`impl Grow for Header`); `twice(&w.h)` through a generic `var x: T` is E917.
    The receiver is an inout argument the call writes without `&`.
  - `@layout(ordered) class Pair[T]` (`tag: uint8`, `v: T`) is E916 at `v: T` ("has default
    layout"), so `mem.size_of(Pair[uint32])` and `mem.offset_of(Pair[uint32], "v")` cannot be
    asked (#2160 item 12, untested until now).
- **Where the rule looked.** `packed_borrow` (`yan-elab/src/lower/layout_query.rs`) matched
  `Attr(b, f)` and took `b`'s type from `ty_of_local`; any packed record above `b` was not seen.
  It was called for written `&` arguments only (`lower/args.rs`), not for a receiver slot whose
  parameter is `inout`.
- **Why reads need no diagnostic.** A `let` parameter may only read, and the caller's variable is
  unchanged after the call (4.1); references are second-class and safe code has no address-of, so
  a callee cannot tell a copy from the place. Pattern binders read the scrutinee the same way
  (4.2, R1068). The lowering column of 4.1 ("by pointer") is the typical lowering, not a promise
  of identity. Today no backend under-aligns anything: native code and `yan-machine` keep one
  8-byte slot per scalar (R922, RFC 0083 evidence), and the interpreter holds values. Programs
  that read a packed field (`show(w.h)`, `w.h.total()` with `self: Header`, `match w` with
  `Header(tag=t, len=n)` inside) run on every backend and print the same values.
- **Precedent.** Rust's E0793 rejects a reference to a field of a `#[repr(packed)]` struct and
  accepts a by-value use of the same field, which copies it. `#[repr(C)] struct P<T>` is legal and
  laid out per instance.
- **Existing output**: no conformance case or difftest program changes. On main `551d4fdd` with the
  change: 2,364 existing cases on the interpreter, 2,349 passing and the 15 listed failures, every case's
  result as on main; 888 difftest programs on Cranelift and the machine, 0 unexplained.

## Decisions

### D1: an inout borrow of an under-aligned place is E917, at any depth

A place's guaranteed alignment is the least packing `n` of every `packed(n)` record on its path
from the root local, through fields, tuple components and list elements. An inout borrow of a
place whose type's alignment exceeds that is E917: an `&` argument (`&x.f`, `&x.h.f`,
`&xs[i].f`) and the receiver of a method whose `self` is `var`, called on that place, directly or
through a trait. The diagnostic names the packed record and the field path from it
(`Wire.h.len`) and the place's alignment; the tightest packing on the path is the one reported.

Options weighed: keep the one-step rule and add each form as it is found (every new projection
reopens the hole); check in the Core checker (it sees no layouts, and the receiver is already an
`inout` argument there, so the rule would be the same walk on a second representation).

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1508.

### D2: a read of an under-aligned place is a value

A `let` argument, a `self` receiver that is not `var`, a pattern binder and a `let` binding of a
place a packed record under-aligns are not borrows for D1: each reads a value, and a backend whose
layout under-aligns the place gives the reader an aligned copy. No diagnostic is reported. RFC
0083 D5's "borrowed" and "matched by reference" mean the borrows D1 lists; Yan has no other way to
hold a reference to a field.

Options weighed: E917 on every borrow, as RFC 0083 D5's words read (it would reject `show(w.h)`,
`w.h.total()` and `match w` with a record pattern, though none can write the place, and force a
hand-written copy that the backend can make itself).

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1509.

### D3: a type parameter's layout is its argument's

A field of an `ordered`, `c`, `packed`, `align` or `transparent` generic record or sum whose type
mentions a type parameter is judged for E916 with each type parameter standing for a portable
type: `v: T` passes, `v: List[T]` is still E916. Each instance has the greatest class of its
instantiated fields: `Pair[uint32]` is portable and `core.mem` folds its size, alignment and
offsets; `Pair[str]` has default layout, so `mem.size_of(Pair[str])` is E914 and a `Pair[str]`
field of a fixed layout is E916.

Options weighed: E916 at the declaration for any parameter field (main; no generic type can have a
fixed layout, though RFC 0083 D1's classes are classes of instances); bounding the parameter by a
layout trait (no such trait exists, and the instance check already says what the bound would).

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1510.

## Spec changes

- 5.2, **Packed fields**: the place rule and the receiver (D1), reads as values (D2).
- 5.2, **Fixed fields**: generic fields and instances (D3).
- 25: the E917 entry names the place rule.

## Cases

- `conformance/yag/fail/types/e917_packed_nested_place.yag` (R1508, R1236).
- `conformance/yag/fail/types/e917_packed_var_self_receiver.yag` (R1508, R1236).
- `conformance/yag/run/types/packed_field_reads.yag` (R1509, R1508).
- `conformance/yag/run/types/layout_generic_record.yag` (R1510, R1232, R1234).
- `conformance/yag/fail/types/e914_generic_record_default_argument.yag` (R1510, R1232).
