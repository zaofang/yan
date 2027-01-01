# 0253: C enums

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the C standard, and what Rust, Swift, Zig and C++ do
  with an enum that C fills.
- Rows: R1646 to R1649

## Summary

12.3 says that a `@layout(c)` enum has a backing integer and is open. It does not say which sums are such
enums, how another integer is named, which integer a variant is, or what a value outside the variants
does when it is compared, shown or sent. No check and no backend did any of it: a `match` without `_`
passed, and no such value could cross.

## Evidence

- **C:** an enumerator without an initializer is one more than the one before, from 0, and has type `int`.
  The type of the enum is an integer type that the implementation picks, `int` or `unsigned int` in the
  C ABIs of our targets. C23 has `enum E : unsigned char`. An object of the type may hold any value of
  that integer, and libraries add enumerators in minor releases.
- **Rust:** a `repr(C)` enum with a value outside its variants is undefined behavior, so `bindgen` writes
  integer constants unless told otherwise, and the crate `open_enum` exists for this case.
- **Swift:** an imported C enum keeps an unknown raw value, and a `switch` over one that is not frozen
  needs a default.
- **Zig:** `enum(c_int) { a, b, _ }` is open, and a `switch` on it needs `else` or `_`.
- **C++:** a value outside the range of an enum without a fixed type is undefined behavior.

## Decisions

### D1: which sums are C enums

1. A `@layout(c)` sum none of whose variants has a field (recommended). C has no other use for one: with
   fields it is the `{uint32 tag, union}` of 12.7, which Yan writes and reads, so it stays closed.
2. A mark of its own, `@c_enum`. It says twice what the layout says.

- Decision: 1
- Row: R1646

### D2: its integer and its numbers

1. `c_int`, or the one that `c(tag: u8)` names, as `ordered(tag: u8)` does; variants count from 0 in
   order (recommended). It is C's rule and C23's `: type`.
2. The smallest integer that holds the variants, as `-fshort-enums` does. It is not the ABI of our targets.

A value written on a variant, C's `A = 4`, needs syntax on three surfaces and is a proposal of its own
(#5105).

- Decision: 1
- Row: R1646

### D3: a value that no variant names

1. It is valid and kept, and every `match` needs a `_` arm (recommended, and what 12.3 says). Equality
   compares the integers, the order puts such a value after the variants, by its integer, and it shows
   with its integer, `<unnamed>(value=7)`, so a log tells which value came.
2. A panic where it arrives. A library that adds an enumerator then stops programs that never read it.
3. Undefined behavior, as in Rust and C++. Safe code could then not read what C wrote.

After the checks the compiler gives the sum one more variant that holds the integer, in the bytes of the
enum itself, as `None` is null in the `Option` of a pointer. So each backend compares, shows, copies and
stores one as it does any sum.

- Decision: 1
- Row: R1647

### D4: crossing

As the integer, everywhere a C integer crosses: parameters, results, callbacks, fields of records by value
and elements of views.

- Decision: as above
- Row: R1648

### D5: `Wire`

1. `@derive(Wire)` is E282 (recommended). A variant is written by its name, and 7 has none. The program
   converts to a sum of its own, and decides there what an unknown value means.
2. Write the integer. Then the numbers of a C header are part of a wire format, and differ between
   versions of the library.
3. Fail or panic while writing. The type says that it can be written.

- Decision: 1
- Row: R1649

## Spec changes

12.3, 5.2, and E282 and E918 in 25.
