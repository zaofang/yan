# 0143: Symbol names, `yan demangle` and the backtrace format

- Status: accepted
- Research: #2211, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1272 to R1274

## Summary

18.7 says "symbol mangling is specified and demanglable", but no scheme exists: the Cranelift backend names a function `yan.{i}.{name}` from its index, which changes when an unrelated function is added. 8.3 says a panic prints "the panicking task's stack trace" without saying how, so no case can assert it (#2061), and the native backends print none. This RFC fixes a symbol scheme built on Yan's content hashes, ships `yan demangle`, makes the backtrace format normative, and sets split debug info as the default.

## Decisions

### D1: symbol names

Recommended: every function that is not exported under a C name (12) gets the symbol

```
symbol  = "_Y0" "P" ident segment+ ["I"] "h" hex16
segment = ident | "T" ident | "G" kind decimal "_"      kind: c closure, g generator, s shim
ident   = decimal ["_"] plain | "e" decimal ["_"] escaped
```

`P` names the package as its manifest spells it (`main` for a file run without a package). The segments are the module path and the item path; a method of a trait impl has the impl's self type, `T` and the trait, then the method. `plain` is bytes in `[A-Za-z0-9_]`. `escaped` writes every other byte, `_` included, as `_` and two lowercase hex digits; package names use it for `@`, `/`, `.` and `-`. The decimal counts the bytes that follow; a `_` follows it when those bytes start with a digit or `_`. `I` marks a monomorphized instance. `hex16` is the first 64 bits of the item's salted hash (3.6), and for an instance the hash of that hash and the canonical text of its stage-0 arguments.

The hash makes the symbol unique and stable: the same source and toolchain give the same symbol in every build, a change to an item changes only its own symbol and its dependents', and generic arguments never need a textual encoding because the instance hash already distinguishes them. Using the salted hash means objects from two toolchain versions never link by accident. The path is there for people and tools reading the symbol; nothing resolves through it.

Prior art: Rust's v0 mangling (RFC 2603) has the same shape (a `_R` prefix, length-prefixed identifiers, a crate disambiguator hash) but spells generic arguments, because Rust has no content identity for instances. Swift's mangling spells full types and is much longer. Go uses readable package paths with no hash and relies on one version per package in a binary, which Yan does not have (19, R635). Alternative: spell generic arguments as Rust does; rejected, because the hash already identifies the instance and spelled types make symbols long without adding uniqueness.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1272

### D2: `yan demangle`

Recommended: `yan demangle SYMBOL...` prints each symbol as the package, `:` and the path in Yan's spelling, `@acme/http:client.Point[Show].show.{closure 0}`; a trait segment prints as `[Trait]` after the self type, a generated item as `{closure N}`, `{generator N}` or `{shim N}`. With no arguments it reads standard input and replaces every well-formed symbol in each line, leaving all other text as it is, so it can filter `perf`, `nm` or a debugger's output. `--hash` appends ` [hHEX]`, or ` [instance hHEX]` for an instance. A string that is not a well-formed symbol prints unchanged. `yan_core::mangle` is the one implementation of both directions.

Prior art: `rustfilt` and `c++filt`, which filter text the same way.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1273

### D3: the backtrace format

Recommended: after the `panic(kind): message` line of 8.3, the panicking task's frames follow on stderr, innermost first, one per line: two spaces, `at`, a space, the function's path, a space, and `file:line:col` of the panic or of the call in that frame. The path is the module path and item path within its package (`gen.boom`, `Point.norm`, the bare name for a file run without a package), prefixed with the package name and `:` for a function of a dependency; `file` is relative to the package root, or as given for a file run without a package. A `par` branch's frames continue into the function that opened the `par`, because the branch is part of that call. A task started by `spawn` or an actor adds `  spawned at file:line:col` and then the spawning task's frames from that point. A frame with no Yan location prints `  at <foreign> NAME`, with the C symbol or the hexadecimal address. When there are more than 100 frames, the first 50 and the last 50 print with `  ... N more frames` between them. Every backend prints the same lines for the same panic, so a case can compare stderr whole.

This is the format the interpreter already prints (`at gen.boom src/gen.yn:2:3`); the native backends print it from frame pointers, which every build keeps (18.7), and the DWARF line table.

Prior art: Go's panic traces (function, then file:line, `created by` for the spawning goroutine); Rust's `RUST_BACKTRACE` output. Both are informal. Making it normative lets conformance check it, as the diagnostic line format already is (18.2).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1274

### D4: split debug info by default

Recommended: `yan build` writes debug info beside the binary by default: a dSYM on macOS, a `.dwp` on Linux, a PDB through lld-link on Windows; `--debuginfo=split|embedded|none` chooses. Every binary carries a build id so a debuginfod server can serve its debug info. Release binaries stay small without losing symbolication.

Prior art: Rust's `-C split-debuginfo` (packed by default on macOS and Windows); Go embeds DWARF and strips it with `-ldflags=-w`; Fedora and Debian ship split debug info through debuginfod.

Not implemented here, and no row yet: the spec text and row land with the implementation, item 3 of #2350.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)

## Spec changes

- 8.3: the stack trace follows 18.7.
- 18.7: symbols (R1272), `yan demangle` (R1273), backtraces (R1274).
- 18.1: `yan demangle` in the command table.

## Implementation

`crates/yan-core/src/mangle.rs` encodes and decodes symbols; `yan demangle` uses it. The interpreter already prints the D3 format for the cases here. The native backends still name functions by index and print no frames; adopting D1 in codegen, native backtraces and D4 are #2350, and `conformance/cli/panic-backtrace-machine` is listed under it in `tools/conform_xfail.toml`.
