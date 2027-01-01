# 0254: C libraries

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what Rust, Go, Swift and Zig do for a library that C
  loads, and what the linkers of our targets offer.
- Rows: R1654 to R1656

## Summary

12.7 says that an `@export` function with no capability "is a plain C function". Until now `@export` was
only checked: no program had the C name, and `yan build` could make nothing but an executable. This RFC
says what file C links with, which names it has, what runs before the first call, and which names a
function can have. What crosses besides numbers and addresses, `fail E` and `yan_world` are later parts of
#4841, and each is refused until then.

## Evidence

- **Rust:** `staticlib` is an archive with the program's code and all of std; `cdylib` exports the
  `#[no_mangle]` functions of every crate in the link and hides the rest by a version script. Neither
  installs the signal handlers that a Rust `main` does.
- **Go:** `-buildmode=c-archive` and `c-shared`. Each exported function waits for the runtime's own start.
  The runtime puts its handlers for synchronous signals in front of the host's, and cgo's documents spend
  a page on what goes wrong then.
- **Zig:** `build-lib`, with `-dynamic` for a shared one. A panic ends the process.
- **Linkers:** two shared libraries that export one name are bound to the first that was loaded. An ELF
  version script and Mach-O's `-exported_symbols_list` give a library that exports only what it says. A
  definition in the program itself comes before the one of a shared library, libc included.
- **A name of C's own:** programs that only print a line, each with one safe export, built for Linux at
  f9423445 (2027-01-01). With `free`, `malloc` or `memcpy` the program hangs; with `exit` it prints and then
  has a segmentation fault; with `write` it prints nothing and ends with status 0. Rust made `no_mangle`,
  `export_name` and `link_section` unsafe attributes in its 2024 edition for this reason (RFC 3325).
- **The standard:** C23 7.1.3 reserves every identifier that starts with `_` at file scope, and every
  external name of its library whether or not the program includes the header. POSIX.1-2024 2.2.2 does the
  same for its functions.

## Decisions

### D1: the files

1. `yan build --emit staticlib` and `--emit cdylib`, with the words that Rust uses (recommended). A static
   library is one archive that holds the runtime too, so C links one file. A shared one is a file that the
   platform loads.
2. An object file, with the runtime beside it. C then has to link two files that must be of one version.

Both give every module the same rule: the file has no `main`, and a `main` in the module is left out. The
module needs at least one `@export` function among those linked.

- Decision: 1
- Row: R1654

### D2: which functions

1. The `@export` functions of every module linked with the root, in its package or another (recommended).
   It is the set that E909 already compares (12.8), and a function keeps its name when it moves from the
   root to a module that the root uses.
2. Those of the root alone. A package with two modules could then export from one of them.

An executable has none of the names. Nothing could use one today: no C source is linked into a program,
and a library that the program loads doesn't see its names. So a name there could only take the place of
another. C calls back through a function value (12.5). When the `native` table takes C sources (12.8), its
row says which names they see.

- Decision: 1
- Row: R1654

### D3: what a shared library shows

1. The exports and no other name (recommended). Two Yan libraries in one process each have a runtime of
   their own, and neither takes the other's.
2. Everything. The second library would use the first one's runtime, which may be of another version.

An archive cannot hide a name from the program it is linked into, so one program can hold one static Yan
library.

- Decision: 1
- Row: R1654

### D4: before the first call

1. Each export starts the library on its first call, from whichever thread it comes (recommended). C has
   nothing to call first and nothing to forget.
2. A `yan_init` that C calls. A call before it would read texts that are not there.
3. A constructor that the loader runs. Its order against other constructors is the linker's choice, and a
   static archive drops one that nothing names.

Threads of the host can also be the first to use a top-level `Lazy` at once. One runs its initializer and
the others wait (R1323). Where two initializers on two threads need each other, the second is a deadlock
(R396).

- Decision: 1
- Row: R1655

### D5: panics and signals

A panic in an export writes its message and ends the process with status 101, as in a program: 12.5 has no
unwinding through C. A library installs no signal handler, since those are the host program's. So an
overflow of the stack ends the process by the signal of the guard page, without the message that a Yan
program writes.

- Decision: accepted
- Row: R1655

### D6: the names

An export is safe code, so no export may change what other code of the program does. A definition of
`free` does: the runtime, and the code that a compiler writes, call it by that name.

1. A C identifier in ASCII that C and the runtime don't have already, by one fixed rule for every target
   (recommended). It starts with no `_`, and it is no keyword of C, not `main`, no name in the list
   `crates/yan-core/src/c_names.txt`, and none that starts with `yan_rt_`, `blake3_` or `cr_`. Anything
   else is E907.
2. The same, where the names are read from the runtime's archive and the program's object when it is built.
   No list is needed, but a program that `yan check` accepts would fail in `yan build`, and one that builds
   on Linux could fail on macOS, whose archive needs other names. A new version of Rust's library could
   refuse a program that the last one built.
3. An unsafe attribute, as in Rust. A program that needs to take the place of `malloc` could, but each
   library for C would need `unsafe` for a name that harms nothing, and a reader learns nothing from it. A
   program has its own way to bind an allocator (#2324).
4. Any text. An assembler takes more than C does, but C could not write the call.

`tools/c_names.py` writes the list: what the C libraries of the machine define (glibc's `libc`, `libm`,
`libresolv` and the unwinder), what the `libc` crate declares for Linux and macOS, which is how the runtime
reaches C, and what the runtime's archive defines or needs. The list only grows, and a name added to it
later is a change that the notes of a release name. Two libraries in the runtime, BLAKE3 and CORE-MATH,
have other names on other processors, so their prefixes are refused. A test compares the built archive
with the rule, so a runtime that needs a new name fails it until the list has the name.

The list costs names that harm nothing, such as `link` or `time`. `@export(name = ...)` gives such a
function another C name, and C code that used the name would get C's own function from the header.

A library that the program itself binds is not in the list. An export with the name of a function or
static of an extern block is E909, in the module or in any other that is linked with it: the calls of that
block would reach the export.

In Yan Core the function carries `@export("name")`, which the surfaces' `@export` elaborates to with the
name written out. It is an item attribute of 3.5, so a wrong place or argument is E146, a name that the
surfaces refuse too, and a name that two functions have is E909.

- Decision: 1
- Row: R1656

## MIR text

A line `export "name" fnN` for each export follows the line of `main` (RFC 0097), and a library's text has
no line of `main`.

## Spec changes

12.7 (files, start, names), 3.5 (the attribute), 18.1 (`yan build`), 22.4 (the text).
