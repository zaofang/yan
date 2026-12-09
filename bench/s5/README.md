# S5: what second-class views cost against Rust's stored borrows

Four programs that Rust writes with stored borrows, each in idiomatic Rust and in Yan (`.yn`) under
today's rule (spec 4.5 to 4.7, 5.5), in two Yan variants: the Rust shape as far as Yan accepts it,
and the usual workaround (offsets or indices, the source passed as a `let` parameter). Every run's
stdout must equal Rust's. All figures: main `17d8a76`, 2026-12-01.

| program | Rust | Yan variant A | Yan variant B |
|---|---|---|---|
| `lexer` | `Token<'a> { text: &'a str }`, `Lexer<'a>`, `HashMap<&str, _>` | `copy.yn`: token owns a `Bytes` slice | `idx.yn`: token is offsets |
| `csv` | `Record<'a>` of `&str` fields, `HashMap<&str, _>` | `split.yn`: `splitlines`/`split`, owned `str` fields | `idx.yn`: fields are offsets |
| `iter` | `Windows<'a> { xs: &'a [i64] }` held in `Rising<'a>` | `viewfield.yn`: record with a `View[int]` field, windows returned `from` it | `idx.yn`: cursor records, list passed per step |
| `graph` | `Node<'a> { adj: RefCell<Vec<&'a Node>> }` in a `Vec` arena, BFS x4 | `arena.yn`: `Arena`, edges `Ref[Node]` | `idx.yn`: `List[List[int]]` |

Inputs: `gen.py` (seed 20261201) writes a 1 MB token stream (201,933 tokens) and a 60,000-row CSV
(2.7 MB) to `data/` (not committed); `iter` (400,000 ints, windows of 16) and `graph` (40,000 nodes,
200,000 edges) generate their data in the program with the same LCG in both languages.

## Method

```sh
cargo build --release -p yan-cli -p yan-rt      # libyan_rt.a must sit beside yan for `yan build`
S5_YAN=target/release/yan uv run python bench/s5/run.py    # all; or name programs
uv run python bench/s5/run.py table                         # results.json as the table below
S5_YAN=target/release/yan uv run python bench/s5/probes.py  # probes/*.yn -> probes.json
```

The Yan variants are also in the callgrind baseline, `bench/results/baseline-callgrind.json`, as
`s5/<program>/<variant>` (`bench/callgrind.py`, #3081); figures for a Fast-stage claim come from there.

Executors: `interp` is `yan run` (includes the front end; `yan run` of a one-line program is 102M
instructions); `machine` is `yan run --backend machine`, the checked abstract-byte machine (an
interpreter of MIR, not native code); `cranelift` is the executable from `yan build --release
--backend cranelift` (`yan build` always uses Cranelift); `rust` is `rustc -C opt-level=3 -C
overflow-checks=on`, the repo's bench convention (Yan checks overflow too). Instructions are
callgrind totals, wall is the median of 5 (1 run above 60 s), allocations are dhat totals (host
allocations for `interp` and `machine`), LOC are non-blank, non-comment lines, binary size is the
stripped executable (Yan's includes the static runtime). valgrind 3.22, rustc 1.97.1, Linux x86_64,
4 vCPU; valgrind runs three at a time, wall runs alone. Raw data: `results.json`.

## Results (main `17d8a76`, 2026-12-01)

| program | variant | executor | status | instructions | wall ms | allocs | alloc MB | LOC | stripped KB |
|---|---|---|---|---:|---:|---:|---:|---:|---:|
| lexer | main.rs | rust | ok | 75M | 15 | 55 | 14.9 | 79 | 355 |
| lexer | idx.yn | cranelift | ok | 723M | 70 | 1,599,646 | 45.0 | 68 | 6,413 |
| lexer | idx.yn | interp | ok | 73,293M | 6,981 | 16,257,444 | 55,942.8 | 68 | - |
| lexer | copy.yn | cranelift | ok | 911M | 89 | 2,003,511 | 42.3 | 64 | 6,413 |
| lexer | copy.yn | interp | ok | 72,272M | 7,072 | 13,731,051 | 55,682.3 | 64 | - |
| csv | main.rs | rust | ok | 117M | 19 | 60 | 16.8 | 56 | 383 |
| csv | split.yn | cranelift | ok | 1,566M | 143 | 3,130,997 | 70.4 | 35 | 6,413 |
| csv | split.yn | interp | ok | 13,066M | 1,400 | 23,813,967 | 2,220.5 | 35 | - |
| csv | idx.yn | cranelift | ok | 811M | 70 | 1,691,062 | 50.3 | 62 | 6,413 |
| csv | idx.yn | interp | ok | 21,046M | 2,350 | 33,337,512 | 2,678.9 | 62 | - |
| iter | main.rs | rust | ok | 44M | 7 | 11 | 3.2 | 54 | 337 |
| iter | viewfield.yn | cranelift | ok | 1,647M | 119 | 2,799,945 | 203.6 | 36 | 6,409 |
| iter | viewfield.yn | machine | ok | - | 197,112 | - | - | 36 | - |
| iter | idx.yn | cranelift | ok | 359M | 42 | 50 | 8.4 | 39 | 6,409 |
| iter | idx.yn | machine | ok | 55,443M | 5,056 | 38,302,592 | 4,755.4 | 39 | - |
| graph | main.rs | rust | ok | 59M | 21 | 64,884 | 8.0 | 50 | 338 |
| graph | arena.yn | cranelift | ok | 785M | 251 | 2,542,435 | 112.3 | 56 | 6,409 |
| graph | arena.yn | machine | ok | 31,082M | 12,766 | 25,500,954 | 2,605.2 | 56 | - |
| graph | idx.yn | cranelift | ok | 373M | 93 | 600,531 | 32.9 | 50 | 6,409 |
| graph | idx.yn | machine | ok | 21,337M | 4,124 | 17,532,061 | 1,823.3 | 50 | - |

Not measured, with the reason recorded in `results.json`:

- `machine` on `lexer` and `csv`: `yan: not supported yet: runtime function ReadAll in the machine`
  (`io.read_all`; `io.read_line` works there, probe `p20`).
- `machine` on `iter/viewfield`: 197 s wall, so no callgrind or dhat (cap 30 s). It grows faster
  than linearly (25k ints 0.66 s, 50k 2.3 s).
- `interp` on `iter` and `graph`: quadratic, so only a scaling series at reduced sizes (iter n =
  2k/4k/8k: viewfield 0.19/2.05/6.14 s, idx 0.10/0.62/3.06 s; graph nodes 1k/2k/4k: arena
  0.47/1.74/9.55 s, idx 0.43/1.81/8.47 s). The interpreter deep-copies every `let` argument of list
  type, std calls such as `xs.len()` included (`yan-interp` `vm.rs`, `ArgC::Val` is `dup`, a
  `Vec` clone; probe `p22`), and copies a record field passed `inout` (`&r.inner`) out and back.

## What the probes show is allowed today

`probes/*.yn`, results per backend in `probes.json`. The headline: `View[T]` exists only as a
name for `List[T]` (`yan-elab` lowers it so, `lib.rs` "A view is a borrowed list"), and `StrView` and
`MutView` are not implemented.

| probe | result |
|---|---|
| record with a `StrView` field (`p01`), `StrView` parameter (`p03`) | E017 `type StrView: not supported by this toolchain yet` |
| record with a `MutView` field (`p23`) | E017 `type MutView: not supported` |
| record with a `View[int]` field (`p02`, `p10`) | accepted; the field is a `List[int]` |
| such a record returned `from` a parameter (`p04`) | accepted; the elaborator inserts `copy xs` (deep copy) |
| the same without `from` (`p05`), or holding a view of a local (`p06`) | accepted; 4.5 asks for E414 |
| the record built while the source is used again (`p24`) | E413 `xs is used again later; use xs.copy()` |
| a `List[View[int]]` returned `from` (`p12`) | E413 on the second `append(xs)` |
| a tuple of views returned `from` (`p25`) | accepted; each slice is a copy (`slice_clamped`) |
| slicing a view (`p09`) | a new list; W823 `View[int] v is inferred as List[int]` |
| non-escaping closure capturing a view (`p08`) | accepted |
| escaping closure capturing a view (`p11`) | E406 |
| `Bytes` passed as `View[u8]` (`p15`) | E201 `expected List[u8], found Bytes` |
| `Ref` stored in an arena record, returned `from arena` (`p13`, `p14`, `p16`) | accepted |
| storing a `Ref` still used later (`p17`) | needs `copy r`; the copy aliases (O(1)), it is not deep |
| `r.get()` (`p18`, `p19`) | deep-copies the target every call (`yan-mir` `lower/arena.rs`, #2308): 2,000 gets of a 100k-element node take 2.2 s interp |

## Cost drivers

Per variant, what the rule forced beyond the Rust program (static counts from `yan view --as yir`
are under `yir` in `results.json`):

- `lexer/idx`: tokens are offsets; the source is a parameter, not a lexer field; one whole-input
  copy (`str.bytes()`); one `Bytes` slice per identifier (101,020) as the map key, since a map
  cannot hold a borrowed key. Algorithm unchanged. `copy` adds a slice per token and a key copy per
  identifier: +404k allocations, +26 percent instructions.
- `csv/split`: about 12 string copies per row (line, 6 fields, 3 `copy` into the record because a list
  element cannot be moved out, 2 key copies); 52 allocations per row against Rust's 60 in total.
  `csv/idx` halves the instructions; offsets in an `Array[7, int]`, since a `List[Span]` element
  cannot be moved out either (E413), and two key slices per row remain.
- `iter/viewfield` is the Rust design and compiles, but each window is a 16-element slice copy (2.8M
  allocations): 4.6x the instructions of `iter/idx`, which carries no view at all and needs no
  copies; the algorithm is unchanged.
- `graph/arena`: adding an edge is `get()` (copies the node and its adjacency list), `append`,
  `set()`; reading a neighbour's id in BFS copies the whole neighbour. 2.1x `graph/idx`. `graph/idx`
  itself pays one inner-list copy per edge: `adj[a].append(b)` elaborates to `var t = copy adj[a];
  append; adj[a] = t`.

Most of the gap to Rust is not the rule: `lexer/idx` and `iter/idx` force almost no copies and still
run 9.6x and 8.1x Rust's instructions on Cranelift (about 8 runtime allocations per token in
`lexer/idx`). The rule's own cost shows as the A/B ratio: 1.26x (lexer), 1.93x (csv), 4.6x (iter),
2.1x (graph). LOC: the Yan workarounds are no longer than the Rust, which spends lines on lifetimes,
`impl Iterator` and `RefCell`.
