# 0270: What `yan ffi import` writes

- Status: accepted
- Research: the importers of other languages and the annotations of C, below
- Rows: R1691 to R1696

## Summary

12.6 says in one paragraph that `yan ffi import` reads a header with libclang and writes `ffi/name.yn`. It does not say
which items of the header become part of the module, what each type of C becomes, when a function is `safe`, or what
happens to what Yan has no form for. This RFC writes that down and the program does it (#3536).

## What others do

Read on 2027-01-01.

| Tool | Reads C with | A pointer is | Annotations | Takes |
| --- | --- | --- | --- | --- |
| [bindgen](https://rust-lang.github.io/rust-bindgen/allowlisting.html) (Rust) | libclang | `*mut T`, every function `unsafe` | none | all that the unit includes, unless a list narrows it |
| [Swift](https://www.swift.org/documentation/cxx-interop/safe-interop/) | Clang | `UnsafeMutablePointer` | `__counted_by` with `__noescape` gives an overload that takes a `Span`, by default since 6.4 | modules |
| [jextract](https://github.com/openjdk/jextract/blob/master/doc/GUIDE.md) (Java) | libclang | `MemorySegment` without bounds | none | all, with filters by name |
| [`zig translate-c`](https://ziglang.org/download/0.16.0/release-notes.html) | Aro, since 0.16.0 | `[*c]T` | none | all |

- Swift is the evidence that two words of a header, a count and that the callee keeps nothing, are enough for a safe
  signature.
- Mistakes at this boundary are not in the C code alone. McCormack et al. ran the tests of Rust libraries that call
  C: 43 of the 46 faults they report were fixed in Rust or in the bindings (arXiv 2404.11671v8, Table I).
- Clang knows `__counted_by` on a parameter only in Apple's `-fbounds-safety` mode
  ([design](https://clang.llvm.org/docs/BoundsSafety/index.html)), so headers define the words away elsewhere. The
  importer reads them from the tokens of the declaration, which keeps them.

## Decisions

### D1: which items

`yan ffi import HEADER... --lib NAME [--link LINK] [-I DIR] [-D MACRO] [-o FILE]`. The module has the functions,
variables, enums, records and object-like macros of the named headers. What these include is read, and a type of an
included header comes along only where an item of a named header needs it.

Options: everything that the unit includes, as bindgen does by default, or the named headers alone. `zlib.h` declares 81
functions and, with what it includes on Ubuntu 24.04, 191. Taken: the named headers, since each function becomes part of
what the library's capability allows (12.2).

### D2: what a type becomes

| C | Yan |
| --- | --- |
| a number | its `core.ffi` name, or `i32` and such for `int32_t`; `size_t` is `c_size` |
| an enum numbered 0, 1 and up | a `@layout(c)` sum |
| any other enum | constants of its integer type |
| a `struct` of numbers, pointers, enums and such structs | a `@layout(c)` record |
| a union, or a struct with a bit field, an array or a part without a name | `Ptr[c_void]`, a constant of its size, and functions that read and write each part |
| an incomplete type, `void`, a function | `Ptr[c_void]` |
| `T *` | `Ptr[T]?`, or `Ptr[T]` where the header says that it is never NULL |
| a macro with the value of a number or a string | a constant, as the C compiler evaluates it |

Names are those of C in Yan's shape (`Z_OK` is `z_ok`, `z_stream` is `ZStream`), since E110 to E112 hold for a generated
module as for any other. The functions and variables of the library keep their C names, in backticks where Yan has no such
name, because that is the name to link.

### D3: what an annotation becomes

| The header says | The parameter is |
| --- | --- |
| `__counted_by(n)` and `__noescape` | `View[T]` or `MutView[T]`, and `n` is its bound count (R1280) |
| `__sized_by(n)` and `__noescape` | `View[u8]` or `MutView[u8]`, and `n` its bound count |
| `__null_terminated` and `__noescape` on `const char *` | `CStr` |
| `__single` and `__noescape` | `MutView[T]` of one element |
| `access(write_only, i)` without a size, and `__noescape` | an out-parameter: as above, with a wrapper (D8) |
| `__lifetimebound` | nothing: C's result is an address without a length, so it is a `Ptr`, and who uses it is in `unsafe` |
| `_Nonnull`, `nonnull`, `static` in an array parameter | no `Option` |
| `malloc(f)` on a function | its result is `Owned[T, f]` |
| `const` on a function | `uses none` |

`__noescape` is needed for a view, since a view is lent for the call alone (12.5). GCC's `access` attribute says how many
elements a function touches and not that it keeps none, so it gives no view.

`pure` is not `uses none`: such a function may read memory that its arguments point to and globals, which 12.2's claim of
a deterministic, cacheable call does not allow.

### D4: when a function is `safe`

Only when each of its pointer parameters is a counted view or a `CStr`, no pointer is inside a record or an element that
it takes, and it takes no variable arguments. A result never
makes it unsafe, since to have a pointer is harmless and to use one is unsafe already. Everything else is `unsafe`. The
annotations are the library's word, as `safe` in a block written by hand is its author's (12.1).

### D5: what has no form

An item that Yan cannot declare (a `static inline` function, which has no symbol; `long double`; `va_list`; a function
that returns twice, E906) is left out, and the command prints one line for each with the reason. The import succeeds.

### D6: where libclang comes from

The command loads a libclang that the system has, LLVM 16 or later: `YAN_LIBCLANG`, else the usual names and places. No
other command needs one. Options: to ship libclang with the toolchain (60 MB more for a command that a package runs once
a year), or a C parser of our own (the cost is clear from `zig translate-c`). Rejected for now; the release may still
bundle it later without a change to this.

A libclang without its compiler lacks the five headers of C that come with the compiler (`stddef.h`, `stdarg.h`,
`stdbool.h`, `limits.h`, `float.h`). The command has its own, behind those of the system. LLVM 18 and 22 write the same
modules for the five libraries below.

### D7: modules under `ffi/` use each other

A module under `ffi/` may `use` the modules of its package, as one under `src/` does. Without it a hand-written safe
layer, which has to be under `ffi/` to be allowed `unsafe`, could not name the imported module.

### D8: out-parameters

A function with out-parameters keeps its declaration, and the module gets a function beside it, `NAME_out`, without these
parameters and the bound counts. It returns what C returns, then what C wrote, in a tuple where there is more than one
value. It is safe where the out-parameters are all that made the function `unsafe`. An out-parameter needs the word of the
header or the overlay that C writes it and does not read it: `int *` alone may be read, or point to more than one. Each
starts as 0, `False` or `None`, so one that C leaves alone is no unwritten memory. A record has no such start and gets no
wrapper.

Options: to replace the declaration by the wrapper, which takes from the user the call that passes the same place twice; or
to return an `Option` that says whether C wrote, which C does not say.

### D9: the overlay

`ffi/NAME.overlay.yag` is read where it exists, or the file of `--overlay`. It is Yan Agent with one `def` for a function:

```python
@pure
def crc32_combine(crc1: Any, crc2: Any, len2: Any) -> Any: ...


def crc32(crc: Any, buf: Counted[len], len: Any) -> Any: ...
```

The words of a parameter are `Counted[n]`, `Sized[n]`, `Text`, `One`, `Out`, `NonNull` and `Any`, which says nothing. All but
the last two also say that C keeps nothing of it. A result is `Owned[f]`, `NonNull` or `Any`. A name that no header or
function has, and any other word, ends the import with the line: a typo must not leave a function as it was. Words of the
header that the overlay does not contradict stay.

Options: a copy of the header with the words added, which has to be merged by hand when the library changes; or the API
notes of Clang, in YAML, which have no word for a count by another parameter's name in LLVM 18. The form of a Yan Agent
declaration is one that its parser reads already.

### D10: what is pinned

The import writes one `[[c_import]]` table for the module in `yan.lock`, before the packages: the module, the digest of its
text, each header's name and digest, and the overlay's digest. So an import is a command that writes the lock (R896), and the
others keep its tables. It prints the name of each header that is not as it was at the last import.

`yan audit` prints `imported MODULE: ...` for a module whose text is not as the import wrote it, and for one whose overlay
changed since. It is a line of the audit and no error: the module still compiles, and what is wrong is that the next import
undoes the edit. A build reads no header, since it may run where the library's headers are not installed.

## Spec changes

12.6 in place of its paragraph, 18.1 for the command, 19.1's rule on who writes the lock (R896), and appendix A.

## Checks

Conformance cases with headers of their own: the module as text, one with an overlay, the lock and the audit, and a program
that calls the C library through an imported module from a safe layer under `ffi/`. By hand, on Ubuntu 24.04: `zlib.h`,
`expat.h`, `sqlite3.h`, `bzlib.h` and `math.h` give modules that check without a diagnostic, and a program that
compresses with zlib through its module gives the bytes that Python's zlib does.
