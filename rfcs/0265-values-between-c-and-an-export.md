# 0265: Values between C and an export

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the C ABIs of our targets, the canonical ABI of the
  WebAssembly component model, and how UniFFI, ctypes and libffi pass such values.
- Rows: R1676 to R1678

## Summary

The table of 12.7 gives the C form of a list, a text, an option, a sum and a failure, and native code
refused an export that had one (RFC 0254). This RFC says how each gets to the function and back: what is an
argument of its own, what is an address, who frees what, and what happens when C passes bytes that are no
value. Capabilities (`yan_world`), closures and opaque types are later parts of #4841 and stay refused, and
so does a parameter that the function changes in place.

## Evidence

- **Structs by value have four ABIs on our targets:** System V x86-64 splits one of at most 16 bytes over
  registers by field class, AArch64 treats four equal floats as one kind, Apple's arm64 packs stack
  arguments, and Windows x64 passes an address of a copy when the size is not 1, 2, 4 or 8.
- **Unions by value have less:** libffi, which Python, Ruby and others call C through, has no type for a
  union. Its manual has the caller make up a struct that the target passes alike. A sum is a union here, so
  a by-value sum could not be called from those languages without care for each target. An address can be
  passed from every language that calls C.
- **The component model** lowers a list and a string to two core values, the address and the length, in the
  arguments, and returns anything wider than one core value through an address. It traps on a string that is
  not UTF-8, a discriminant that no case has, and a `char` above `0x10FFFF` or in the surrogates. A
  `post-return` function for each export frees what its result holds.
- **UniFFI** passes an address of a call status as the last argument of each function that can fail, with
  its error's bytes there, and a function of the library frees each buffer.
- **SQLite, zlib, libgit2, OpenSSL:** a function that fails returns an `int` that is 0 when it worked, and
  the result goes through an address.
- **One callback rule:** a callback is already consecutive C arguments, its function and its context (12.5,
  R1585).

## Decisions

### D1: arguments

1. A number, a boolean, a `char`, a sum without fields and a pointer are C arguments by value. A view is two
   arguments, the address of its elements and an `int64_t` count. Anything else is the address of its C
   form (recommended).
2. Each form by value, as the table could be read. It needs the four ABIs above, and every caller that is
   not a C compiler needs them too.

The form at an address is the table's. `StrView` is a view too, with its bytes as elements. The elements of
a `View[T]` are of T's form: when that is the bytes that Yan has for a number, the function reads C's own
memory, and otherwise it reads a copy. What the function writes to a `MutView` of numbers is in C's array;
a `MutView` of anything else is refused until the copy is written back.

- Decision: 1
- Row: R1676

### D2: who owns an argument

1. C keeps what it passes, and the function works on a copy, unless the parameter is `take`: C then gives
   up the memory, the function has the value, and C's struct is empty after the call (recommended).
2. The function works on C's memory. A `str` or a `List` of Yan is a block with a header that C cannot
   make, so each use would have two forms.

What C gives up must be memory of the library: what an export gave it. Memory of `malloc` is not.

- Decision: 1
- Row: R1676

### D3: bytes that are no value

1. A `conversion` panic, which ends the process as any panic in an export does (recommended). It is what
   the component model does.
2. Undefined behaviour. C and Python callers would get wrong results or broken memory from one wrong
   length.
3. A status. A function that cannot fail has none.

The checks are those that cost a comparison or one pass: text is UTF-8, a count is not negative, a tag is
of a variant, a `char` is a Unicode scalar value. A boolean is true for any byte but 0. An address that is
not valid is the caller's error, as everywhere in C.

- Decision: 1
- Row: R1676

### D4: results and failures

1. A result of a type that is an argument by value is the C result. Any other is written at an address that
   C passes after the arguments. A function with `fail E` returns an `int32_t`, 0 when it worked, with the
   result at an address whatever its type is (recommended).
2. A result by value, with the ABIs above.

The status of a failure is 1 and up, by the variant of E in declaration order, and 1 when E is no sum. When
E has more to say than which variant, the error is written at a last address. C passes `NULL` for what it
does not want, and the function drops that value. What is not written keeps its bytes.

- Decision: 1
- Row: R1677

### D5: what frees a result

1. An export `f` whose result holds memory gets a function `f_free(T *)`, and one whose error does
   `f_free_err(E *)`. Each frees what is there and leaves the lists and texts empty, so a second call does
   nothing (recommended).
2. One `yan_free(void *)` for a block. C would have to walk a list of texts itself, and the variants of a
   sum.
3. C's own `free`. The runtime's heap then has to be `malloc` for good, and the walk stays C's.

The two names belong to `f` whatever its type is, so that a new type of one function takes no name from
another: an export or a foreign function with one of them is E909, and `f` itself is E907 where `f_free` is
a name of the C library (`pkey`).

- Decision: 1
- Row: R1678

### D6: what is a type of the C profile

A sum or record that names itself in a field is not, since C has no struct that holds itself: E907. Until
now `yan check` overflowed its stack on one (#5159). The error type of an export crosses too, so one that is no type
of the profile is E907. A record or a sum with `@layout(c)` keeps the layout that it has (12.3).

- Decision: as written
- Row: R1676, R1677

## Spec changes

12.7 gets three rows after the table, and 12.8's E909 the names of D5.

## Checks

A C program calls an export for each form, once with the archive and once with the shared library
(`crates/yan-cli/tests/c_library/values.c`), and passes each of the bytes of D3. Valgrind finds no
block definitely lost there, and no wrong access. `tools.llvm_lto` runs the same program against a library that LLVM made.
