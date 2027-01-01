# 0271: The C header that `yan bind` writes

- Status: accepted
- Research: the header generators of other languages, below
- Rows: R1697, R1698

## Summary

12.7 says that `yan bind --lang c` writes a C header with `_Static_assert` on every size, alignment and offset. It does not
say what the types are called, what C reads about failures and about memory to free, or which C the header is. This RFC
does, and the program writes the header (#3536).

## What others do

Read on 2027-01-01.

- [cbindgen](https://github.com/emilio/cbindgen/blob/master/docs.md) writes the headers of Rust libraries. It "does not
  understand Rust's module system or namespacing", and for two items with one name its "behaviour is unspecified". A user
  may set a prefix for every name. Its guide has no check that the C types lie as Rust's do.
- [Diplomat](https://manishearth.github.io/blog/2026/06/14/diplomat-multi-language-ffi-for-rust-libraries/) names functions
  by type and method (`MyObject_new`), and wants to "generate a ready-to-use library, not low level bindings".
- C libraries put their own name before each of theirs (`sqlite3_stmt`, `curl_easy_init`), since C has one space of names
  for a whole program.

## Decisions

### D1: the command

`yan bind --lang c [-o FILE] FILE.yn` writes the header of the library that `yan build --emit staticlib FILE.yn` builds: every
export of the file and of the modules linked with it. A program with an error, or with an export that native code has no C
form for, gets its diagnostic and no header.

### D2: what a type is called

The library's name, the modules below it, and the type's: `shapes_Point`, `shapes_plane_Box`. The library's name is that of
the package, or the file's where there is none. The variants of a sum are `shapes_Color_Red`.

Options: the type's own name, and more only where two collide, as cbindgen would have it. But then a second `Point`
anywhere in the library renames the first one in every C program. Or an error for two of one name, which a library cannot
always solve, since one may be a dependency's. Taken: the long name always. It is what C libraries do by hand, and no later
change to another type moves it.

Types that are Yan's own have names that every header shares, each behind a guard of its own: `yan_str`, `yan_list_i64`,
`yan_option_shapes_Point`, `yan_tuple2_f64_i8`. A program that includes the headers of two libraries has one `yan_str`.

### D3: what the header says of each function

Its prototype with the names of the parameters, and as a comment: its doc in Yan, which parameter it takes the memory of,
what its status means, and which function frees what it wrote. The address for a result is `result` and that for an error
`error`. A name that C or C++ keeps for itself gets `_` after it.

### D4: which C

C99 and C++11. Sizes, alignments and offsets are checked with `_Static_assert` in C11 and `static_assert` in C++. In C99 an
array of negative length checks sizes and offsets, and alignment is unchecked. A type without bytes is left out of structs,
and its address is a `void *`, since C has no such type.

Options: C11 alone. Microsoft's compiler had no C11 before 2020, and the host of a library is often the older program of the
two.

### D5: worlds

Where an export takes a `yan_world` (RFC 0266) the header has the functions that make one, with what each grants.

## Spec changes

12.7's line on bindings gets a paragraph for C, and 18.1 the command's form.

## Checks

The C programs of `c_library` include the headers in place of declarations written by hand, and run with the archive and the
shared library. Each header compiles without a warning as C99, C11 and C++11, included twice. A conformance case has the
whole text of one.
