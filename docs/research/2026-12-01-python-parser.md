# Replacing rustpython-parser in `yan import --python` (#1637)

Study S2, 2026-12-01. yan at main 66eebd06. Crate data from the crates.io API on 2026-12-01.
Spike: PR #2419 (commit 162f262f).

## Question

`yan import --python` (spec 17.8, `crates/yan-cli/src/pyimport.rs`, 1,050 lines) parses Python with
`rustpython-parser 0.4`. That crate pulls six unmaintained rust-unic crates that cargo-deny flags
(RUSTSEC-2025-0075, -0080, -0081, -0090, -0098, -0100), ignored in `deny.toml` since #1636. Which
parser should replace it?

## What yan needs

- A full Python 3 parser that rejects invalid input (import is a converter, not an editor: no error
  recovery wanted), with byte ranges for line numbers in messages.
- A typed AST: `pyimport.rs` matches about 146 node shapes (imports, defs, classes, assignments,
  loops, comprehensions, literals, calls, comparisons).
- Current syntax: models and users write 3.12+ code (PEP 695 generics, PEP 701 f-strings), and soon
  3.14 t-strings and lazy imports.
- Licence in the `deny.toml` allowlist, no copyleft linked into `yan`, MSRV at most 1.97.

## Candidates

| | Maintenance (2026-12-01) | Licence | Syntax | API fit | Cost to adopt |
| --- | --- | --- | --- | --- | --- |
| rustpython-parser 0.4 (today) | last release 2024-08-06; RustPython itself now uses a fork of Ruff's parser | MIT | to about 3.11: 3.12 f-strings and 3.14 t-strings fail to parse; PEP 695 type parameters parsed but `pyimport` silently drops them | typed AST | none, but six advisories stay ignored |
| **ruff_python_parser** (Astral) | released weekly with Ruff (0.0.23 on 2026-11-19); owners `charliermarsh`, `astral-crates-bot`; 1.9M recent downloads | MIT (one dependency adds Unicode-DFS-2016, already allowed) | current: 3.14 t-strings, PEP 810 `lazy import` | typed AST, same shape family as rustpython's (Ruff forked from it) | 126-line diff, spike done |
| rustpython-ruff_python_parser | republished fork by one RustPython maintainer, 0.16.10 on 2026-10-07 | MIT | current | same as Ruff's | same as Ruff's, but a single-person fork behind upstream |
| littrs-ruff-python-parser | third-party republish, 0.6.2 on 2026-03-02, 9k recent downloads | MIT | months behind | same | same, with less maintenance |
| tree-sitter-python | 0.25.0 on 2025-09-11; tree-sitter org | MIT | current | untyped concrete syntax tree, error-tolerant | rewrite every match as string node kinds; adds a C build; tolerance hides invalid input |
| Our own parser | ours | ours | whatever we keep up with | exact | thousands of lines, and tracking every Python grammar change forever, for a converter that rejects most of the language anyway |

## Spike

`pyimport.rs` ported to `ruff_python_parser =0.0.22` (the newest with MSRV 1.97; 0.0.23 needs 1.98).
The changes are mechanical: literal nodes split by kind, `elif` chains as clauses, call and class
arguments in one struct, comparison operands in one slice.

Results, release builds at 66eebd06:

- Unit tests: the 13 `pyimport` tests pass.
- Differential run over 8,486 Python files (this repo plus every `site-packages` file on the machine,
  Python 3.14 packages included), old and new binaries, comparing exit code, stdout and stderr:
  - 8,379 identical (311 converted, 8,068 rejected with the same message).
  - 106 differ only in the line a decorator or method error names: Ruff starts a decorated `def`
    at its decorator, so the message now points at the decorator, which is what it names.
  - 1 better message: an `async def` is now "an async function", not "top-level statement".
  - 0 files change between converted and rejected.
- Newer syntax (hand cases): PEP 701 f-strings and 3.14 t-strings now parse and get the typed-subset
  message instead of a raw parse error; `def f[T]` and `class C[T]` are now rejected ("a generic
  function", "a generic class") where rustpython's port emitted `def f(x: T)` with `T` undeclared, a
  silent fallback (practice 13).
- Speed (callgrind, `yan import --python` on mypy's `checker.py`, 10,110 lines, 458 KB, minus the
  empty-file baseline): 221.4M instructions with rustpython, 39.2M with Ruff, 5.6 times fewer.
- Binary: 46.77 MB to 45.10 MB.
- Dependencies: the six rust-unic crates, rustpython's four, `lalrpop-util`, `getopts`,
  `unicode_names2` and the duplicate `itertools 0.11`, `phf 0.11` and `rand 0.8` go; 28 crates come in
  (six `ruff_*`, `compact_str`, and the `get-size2` derive stack). Every licence is in the allowlist;
  `THIRD_PARTY.md` regenerated.

## Risks

- Astral says the crate's Rust API "is unstable and will have frequent breaking changes" (its
  README). Mitigation: pin with `=`, take updates as their own PRs, and gate them on the 13 unit tests
  plus the differential corpus above. The spike's port took 126 changed lines, which bounds the
  likely size of a breaking update.
- MSRV moves with Ruff (0.0.23 needs 1.98). yan updates its toolchain on its own schedule; the pin
  waits for it.

## Recommendation

Adopt `ruff_python_parser`, pinned exactly, now. It is the upstream that the other Ruff-derived
crates copy, it is maintained by a funded team on a weekly cadence, it parses the Python people write
today, it is faster, and the port is already done and tested.

Migration plan:

1. PR #2419 (code only, auto-merge on green): the swap, `deny.toml` loses the six rust-unic ignores,
   `THIRD_PARTY.md` regenerated.
2. Keep `pyimport` behaviour fixed: add the differential corpus run as a selftest over the repo's own
   Python files and a few pinned third-party files, so a parser update that changes output fails CI.
3. Updates: bump the pin when yan's toolchain reaches the new MSRV, one PR per bump.

Not part of this study: the other half of #1637, `chrono` through `parquet` (RUSTSEC-2026-0543).
`parquet 60.2.0` still depends on `chrono` unconditionally; yan uses `parquet` in one file
(`crates/yan-cli/src/schema.rs`). That stays ignored until parquet drops chrono or yan reads Parquet
another way; it needs its own decision.

Decision: accepted by the lead, 2026-12-01 ("Accept").
