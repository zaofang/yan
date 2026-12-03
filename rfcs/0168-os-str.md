# 0168: OsStr, the platform string, and the `fs` calls that take it

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437)
- Research: none beyond the prior art below; the gap is #2266, split from the decision of #2198; decision #2743
- Rows: filled in when the rows land

## Summary

`Path` is UTF-8 (R587), and `fs.list_dir` fails `NotUnicode` on a host name that is not (R591), so
today a file whose name is not UTF-8 cannot be listed or read at all. #2198 decided that `OsStr` is
the lossless platform string for environment values, arguments and directory entries that are not
UTF-8, that `fs` gains calls taking it and `DirEntry.name_os`, and that no such value is dropped
silently. This RFC fixes the representation of `OsStr`, the `fs` calls, the test handler and what
`env` does with a value that is not UTF-8.

## Prior art

- Rust: `OsStr`/`OsString` are opaque platform strings, raw bytes on Unix and WTF-8 on Windows.
  `to_str() -> Option<&str>` and `to_string_lossy()` read them as text; `as_encoded_bytes()` and
  `from_encoded_bytes_unchecked()` expose the encoding (stable since 1.74). `fs::read_dir` yields
  `DirEntry` with `file_name() -> OsString` and `path() -> PathBuf`, so every entry is reachable.
  `env::args()` and `env::vars()` panic on a value that is not Unicode and point to `args_os()` and
  `vars_os()`; `env::var()` returns `Err(VarError::NotUnicode(OsString))`, and `var_os()` is
  lossless.
- Python: PEP 383 decodes a name that is not UTF-8 with `surrogateescape`, smuggling each bad byte
  as a lone surrogate (U+DC80 to U+DCFF) in a `str`; `os.fsencode` and `os.fsdecode` convert, and
  `os.environb` and `bytes` paths give the raw bytes. `os.scandir` gives `DirEntry.name` and `.path`.
- Go: a `string` is any byte sequence, so `os.ReadDir`, `os.Args` and `os.Getenv` never fail and
  never need a second type. `os.ReadDir` returns entries sorted by file name.

## Decisions

### D1: `OsStr` is a std record over its encoded bytes

`OsStr` is a std class in `std.encoding` with one public field, `bytes: bytes`: the platform
string's encoded bytes, the raw bytes on Unix and WTF-8 on Windows (Rust's encoded bytes). It is
built as `OsStr(bytes=b)` and from text as `OsStr(bytes=s.bytes())`, and read as text by
`o.bytes.decode_utf8()` (fails `EncodingError` at the first bad byte) or `decode_utf8_lossy()`.
It has `Eq`, `Hash` and `Show` as a std record has, and `show` prints `OsStr(bytes=b'...')`,
which reads back through the byte literal (R1275). There is no implicit conversion to or from
`str`.

Options weighed:
- Python's surrogateescape: lossless inside `str`, but a Yan `str` is valid UTF-8 and a lone
  surrogate is not a scalar value, so it would break every `str` invariant. Rejected.
- Go's byte strings: Yan's `str` would lose its UTF-8 guarantee. Rejected.
- An opaque built-in type as in Rust: the same information behind accessors, at the cost of a new
  value kind in every backend. A record of one `bytes` field already lays out as one `bytes` block
  natively, is equal, hashed and shown on every backend (measured on interp, machine and Cranelift
  before this RFC), and needs no new runtime type. Its field is the encoding Rust exposes through
  `as_encoded_bytes`. On Windows a value that is not WTF-8 fails at the `fs` boundary.

Recommendation: accept.

- Decision: accepted, 2026-12-03 (standing acceptance, #2437)
- Row: lands with this RFC

### D2: `fs.read_dir` gives every entry as a `DirEntry`

`fs.read_dir(path: str) -> list[DirEntry] fail FsError` lists a directory as `list_dir` does
(R1109: no `.` and `..`, sorted by name in byte order as Go's `os.ReadDir`, entries not followed,
`not found` and `not a directory`, attenuated by `fs.only` and `fs.sub`), but never fails on a
name. `DirEntry` (a std class in `std.fs`) has `name_os: OsStr`, the name as the host gives it,
and `path_os: OsStr`, `path`'s bytes joined with `/` and the name (a trailing `/` not doubled).
`list_dir` keeps R591: it still fails `NotUnicode`, so a program that wants every entry says so
by calling `read_dir`.

Recommendation: accept.

- Decision: accepted, 2026-12-03
- Row: lands with this RFC

### D3: `fs.read_os` reads a file named by an `OsStr`

`fs.read_os(path: OsStr) -> str fail FsError` is `fs.read` for a path given as a platform
string, so an entry from `read_dir` is reachable whatever its name. `/` separates its components
on every host (R588), and `fs.only` and `fs.sub` resolve it by the same lexical rules over its
bytes (R674). The `path` of its `FsError` is the path decoded with U+FFFD in place of each bad
sequence: the field is text for a person, and the program still holds the `OsStr` it passed.

Recommendation: accept. Listing a directory whose own path is not UTF-8 (`read_dir_os`) and the
write calls follow when `fs` gains them (gap issue).

- Decision: accepted, 2026-12-03
- Row: lands with this RFC

### D4: `fake_fs` takes names that are not UTF-8

`fake_fs(files: dict[str, str], os_files: dict[OsStr, str] = {})`: `os_files` adds files named
by platform strings, so a test makes a name that is not UTF-8 without a host. A name in both
maps holds its `os_files` content. Every operation sees the fake's names as the host's: `read_dir`
and `read_os` reach such a file, and `list_dir` over it fails `NotUnicode`. One constructor keeps
the simulated-test handler list of R1082 as it is.

Recommendation: accept.

- Decision: accepted, 2026-12-03
- Row: lands with this RFC

### D5: `env` keeps every value that is not UTF-8

`env.args_os() -> list[OsStr]` and `env.var_os(name: str) -> OsStr | None` are lossless. `args()`,
`vars()`, `var()` and `secret()` meet a value that is not UTF-8 by panicking with `value`, naming
the argument's index or the variable and the `_os` call, as Rust's `env::args()` and `env::vars()`
do; `var` is `None` only for an unset variable. This replaces R686's `None` for a value that is not
valid Unicode and `vars()` leaving such a variable out, which drop it silently. A typed failure,
as Rust's `env::var` has, was weighed and not taken: `var`'s `str | None` result is in every
caller, and the lossless route is `var_os`. `fake_env` takes such values for tests.

Recommendation: accept; the code and its rows land with the env slice (gap issue), so that a row
lands with its case.

- Decision: accepted, 2026-12-03
- Row: with the env slice

## Spec changes

- 17.3: a paragraph on platform strings with D1 to D4; the `fs`, `std.encoding` and `test` rows of
  the module table.
- 17.3 Env (R686): D5, with the env slice.
