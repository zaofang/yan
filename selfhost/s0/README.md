# S0: compiler-shaped readiness program (#852)

`lex.yag` lexes the source files named on its command line into an arena of tokens, counts token
kinds in a dict and prints a sorted summary. It exercises `fs.read`, `env.args`, lists of records,
dict updates and string/char iteration under native AOT.

```sh
files=$(find conformance/yag/run -name '*.yag' | sort)
yan run selfhost/s0/lex.yag -- $files > interp.out
yan build selfhost/s0/lex.yag -o lex && YAN_REPORT_LIVE=1 ./lex $files > native.out   # live: 0
cmp interp.out native.out
```

Heap elements read out of a list must be copied before they are stored (`arena.append(t.copy())`);
see the open hole on #852.

## Readiness programs (#1505)

They are the run cases of `conformance/yn/run/selfhost`, so every backend runs them on every
change. `selfhost/SUBSET.md` lists what compiler sources may use, each with its case.

## A program the size of a compiler (#1739)

`uv run python -m tools.scale_probe --modules N` writes a package of N copies of the Yan Core
reader below, checks and builds it, runs it both ways and compares the outputs. On main 57a1d72e,
2026-12-31, Linux x86-64, four cores with other work on them:

| Lines | Modules | Check | Build | Peak memory of the build | Interpreter, check included |
| --- | --- | --- | --- | --- | --- |
| 2,407 | 2 | 2.8 s | 7.6 s | 200 MB | 8.1 s |
| 4,810 | 3 | 6.9 s | 17.5 s | 349 MB | 16.1 s |
| 9,616 | 5 | 13.1 s | 35.4 s | 634 MB | 24.8 s |
| 19,228 | 9 | 24.9 s | 85.4 s | 1,204 MB | 56.8 s |

Time and memory grow in line with the program. The one limit it met is by design: a package
declares each variant name once.

Lexing the 368 files of `conformance/yir` (322 KB) with the native `core_lex.yn` takes 6.51 billion
instructions (callgrind, same commit). That is about 20,000 for each byte. S0 sets no limit on
speed.

## Yan Core reader (#1505)

The reader is split into files that `tools.selfhost_parity` concatenates, `main` file first. The tool
builds each program, runs it over `conformance/yir`, `lex_edge/` and `parse_edge/`, and requires the
bytes the Rust reader prints and `live: 0`; `--interpreter` runs it under `yan run` too. When the
Yan Core grammar changes, the reader here changes with it.

Slice 1, `core_lex.yn` and `core_lex_main.yn`: the lexer of `yan-core`, token for token, positions in
bytes, against `crates/yan-core/examples/lex_dump.rs`.

Slice 2, `core_parse.yn` (AST and parser) and `core_parse_main.yn` (S-expression dump): the AST of
`ast.rs` and the parser of `parser.rs`, including error recovery and diagnostics, against
`crates/yan-core/examples/parse_dump.rs`. `parse_edge/` holds every grammar form, and one file per
error family.

The Yan AST keeps statement lists, types, right-hand sides and functions in `Pools` and refers to them by index.
Natively a type is expanded inline at every use and its drop and copy glue with it; the nested tree needed more than
10 GB to build, the pooled one 1.1 GB. Struct values are moved out of a `let` parameter or a field only after a
`.copy()`: the compiler does not reject the move and the native binary frees twice.

Slices 3 and 4, `core_print.yn` (printer) and `core_main.yn` (driver): the canonical printer of
`printer.rs`, against `crates/yan-core/examples/print_dump.rs`. Each argument of the driver is a
`.yir` file or a directory, walked with `fs.list_dir`. Every file is read with `fs`, lexed, parsed
and printed, then the printed text is parsed and printed again; a file whose second print differs,
or whose printed text has diagnostics, fails the run with the list of files.
