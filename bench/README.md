# Benchmarks

The benchmark set of spec 23 (R389), which decides the M2a gate, is `gate/` (below). Each directory under `programs/` holds one program in
Yan Core text (`main.yir`), typed Python (`main.py`) and Rust (`main.rs`). All three use the same
algorithm and input size and assert the same result, so a wrong answer fails the run instead of
producing a fast time.

```sh
cargo build --release -p yan-cli
uv run python bench/run.py            # all programs, 5 runs each after a warmup
uv run python bench/run.py fib sieve  # a subset
uv run python bench/run.py --json bench.json
```

`bench/run.py` times four executors: the Yan interpreter (`yan`), Yan native (`native`, `yan
--backend cranelift run`, JIT compile included), CPython (`py`) and Rust (`rs`).
Times are median wall times minus the median time of the same language's `startup/` program.
Rust is built with `-C opt-level=3 -C overflow-checks=on`, matching the gate's "overflow checks on".
Below about a millisecond the Rust time is timer noise, and the report marks those ratios as lower
bounds.

## The M2a gate

`gate/` has eight programs in Yan, Rust, C and Zig, each with an input to tune on, one to check with, and one that
decides, which is drawn from the hash of the measured commit ([RFC 0269](../rfcs/0269-the-m2a-benchmark-gate.md)).
`gate/run.py` builds a program in each language for release, compares what they print, and then takes the wall time
of the whole process in rounds of them all. A mean passes where the upper end of its interval does (RFC 0269 D3).

```sh
python bench/gate/run.py --zig path/to/zig                      # the tuning inputs, 11 runs
python bench/gate/run.py --zig path/to/zig --set check --runs 21   # other sizes and seeds
python bench/gate/run.py --zig path/to/zig --set verdict --runs 21 # the inputs that decide: once a verdict
python bench/gate/run.py --langs yan --callgrind lexer          # instructions, for work on the compiler
```

It needs the repository's rustc 1.97 (LLVM 22.1.6), Zig 0.17.1, whose `zig cc` is clang 22.1.8 and compiles the C
programs, and a `yan` with its release generator beside it. Run it on a host that does nothing else. A second
figure against Rust, with a fast hash in the programs that hash, decides nothing (RFC 0269 D4).

| Program | Exercises |
|---|---|
| `nbody` | floats in records, square roots |
| `matmul` | floats in flat lists, nested loops |
| `sieve` | a list of flags, strides |
| `query` | tables as a list a column: a filter, a hash join, two groupings, a sort |
| `json` | a service: reads a request a line, keeps state, writes an answer |
| `lexer` | a parser without copies over bytes |
| `graph` | `Pool` and `Handle`, a search from many starts |
| `ring` | a ring buffer |

<!-- coderabbit-ai-generated:v1 -->

<!-- coderabbit-ai-generated-section:v1:ad35948ecf0c78a640572f4e317f313ba51804df22351dae77372dfbef6b246c -->

## Running generated Python

The R567 Python arm and S4 require Linux, Bubblewrap (`bwrap` in the system executable path), and user namespaces. The shared worker has an isolated network and process namespace, reads only the selected Python runtime and staged inputs, and writes to temporary mounts. Install Python and the benchmark dependencies in a dedicated runtime; files in that runtime are visible to generated code. If isolation cannot start, the driver reports an error.

Run the worker regression checks with `uv run python -m unittest discover -s bench -p test_python_worker.py`.

## Programs

<!-- /coderabbit-ai-generated:v1 -->

| Program | Exercises | Size |
|---|---|---|
| `fib` | non-tail calls, `decreases` | fib(27) |
| `loop` | a counted loop with checked integer ops | 1,000,000 iterations |
| `collatz` | `become` tail calls, `requires` on every call | starts 1 to 10,000 |
| `mandel` | `f64` arithmetic, strict floats | 100 x 100 grid, 100 iterations |
| `sieve` | `List[bool]` push, index read and write | primes up to 500,000 |
| `ring` | a 64-slot ring buffer over `List[i64]` | 500,000 rounds |

Sizes are set so each program takes one to two seconds under the M0 interpreter. Raise them when
native code generation lands, since the Rust times are near the timer floor today.

## Instruction-count baseline

Performance claims are callgrind instruction counts against the committed baseline
`results/baseline-callgrind.json` (DL10); wall times are advisory. `bench/callgrind.py` runs every
program, and `startup`, once under `valgrind --tool=callgrind` on the interpreter, on native, and
on `native-release`, native at `--level release` (8.5 `unchecked-proven`; RFC 0203 D11, #4141), and
takes the total Ir of the process. `--executor NAME` measures only the executors named. The
programs run unchanged at the sizes in the table above, so each still asserts its result. The
`bench/s5` view workloads (#3081) are in the same baseline, one row per Yan variant, named
`s5/<program>/<variant>`: stdin from `s5/gen.py` (seeded), stdout checked against the program's
Rust version. An executor a workload cannot run on today is listed
under the table with its reason (`SKIP` in `callgrind.py`).

```sh
cargo build --release -p yan-cli
uv run python bench/callgrind.py check            # compare with the baseline; exit 1 over budget
uv run python bench/callgrind.py check fib sieve  # a subset
uv run python bench/callgrind.py check s5/iter/viewfield s5/iter/idx
uv run python bench/callgrind.py check sieve --executor native --executor native-release
uv run python bench/callgrind.py record           # new baseline, and the table below
```

`check` fails when a count rises over its baseline by more than its executor's tolerance and lists
counts that fell by more than it, which call for `record`. The tolerances, as fractions, are 0.001
for the interpreter and 0.01 for native and `native-release` (`--tolerance` sets one for all). They
come from the run-to-run spread, measured on commit 092fc5a8cb7f on 2026-12-02 (3 runs of every program on the
interpreter, 8 on native): the interpreter moved by at most 0.00005 of its count; native by up to
0.0058 (fib, two modes 157k Ir apart), 0.0013 (sieve, mandel) and under 0.0005 elsewhere. The
native spread is glibc `malloc_consolidate` during the JIT compile; the generated code ran the
same instructions in every run. Each budget is about twice the worst spread.
The `s5/` workloads allocate heavily and move more on the interpreter: five runs of one build
(commit 1fc3d492ce30, 2026-12-09) spread by up to 0.00144 (lexer/copy; lexer/idx 0.00134,
graph/arena 0.00065), so their interpreter budget is 0.003. Native keeps 0.01; in two runs of every
s5 workload it moved by at most 0.00083 (graph/idx).
`native-release` runs the same JIT compile in the same process; in two runs on commit 834fd9cc on
2026-12-24 it moved by 0.00036 (fib) and 0.00066 (sieve). A baseline recorded before it existed
has no `native-release` figures, and `check` lists them as not in the baseline until `record`.
A rebaseline is its own commit: `record` writes the commit, date, host, rustc and valgrind versions into
the JSON file and rewrites the table below.

<!-- callgrind:begin (generated by bench/callgrind.py record) -->
Commit 5ca9f9c4322e, 2026-12-11, valgrind-3.22.0, Intel(R) Xeon(R) Processor @ 2.10GHz. Millions of instructions (Ir) per run; net is the figure minus `startup`.

| program | interp Ir (M) | native Ir (M) | interp net (M) | native net (M) |
|---|---:|---:|---:|---:|
| startup | 2.8 | 5.8 |  |  |
| collatz | 1,964.9 | 71.9 | 1,962.0 | 66.2 |
| fib | 1,023.1 | 31.6 | 1,020.3 | 25.9 |
| loop | 584.4 | 43.4 | 581.5 | 37.6 |
| mandel | 305.2 | 20.6 | 302.3 | 14.8 |
| ring | 1,059.0 | 72.2 | 1,056.2 | 66.4 |
| sieve | 1,690.7 | 86.4 | 1,687.8 | 80.7 |
| s5/lexer/idx | 15,114.7 | 964.3 | 15,111.8 | 958.6 |
| s5/lexer/copy | 14,430.7 | 1,151.2 | 14,427.9 | 1,145.5 |
| s5/csv/split | 5,936.2 | 1,810.9 | 5,933.3 | 1,805.2 |
| s5/csv/idx | 13,010.7 | 1,072.8 | 13,007.9 | 1,067.0 |
| s5/iter/viewfield | 28,057.7 | 509.8 | 28,054.9 | 504.1 |
| s5/iter/idx | - | 471.8 |  | 466.1 |
| s5/graph/arena | 13,682.2 | 1,001.9 | 13,679.3 | 996.1 |
| s5/graph/idx | 3,669.8 | 391.0 | 3,666.9 | 385.3 |

`s5/` rows are the bench/s5 view workloads; their stdin is from bench/s5/gen.py (seed 20261201). Not measured:
- s5/iter/idx on interp: quadratic: each step makes a View of the 400,000-element list, which copies it on the interpreter (#2990); over 120 s without valgrind.
<!-- callgrind:end -->

## M0 baseline

Linux x86_64 (4 vCPU Xeon, 2.1 GHz), CPython 3.14.6, rustc 1.97.1, `yan` with #16 (lists read
by reference), 11 runs.

| program | yan ms | python ms | rust ms | yan/python | yan/rust |
|---|---:|---:|---:|---:|---:|
| collatz | 2032.6 | 46.7 | 1.6 | 43.5x | 1243x |
| fib | 674.6 | 12.1 | 1.6 | 55.7x | 435x |
| loop | 774.1 | 30.8 | 0.9 | 25.1x | > 774x |
| mandel | 512.1 | 17.1 | 1.1 | 30.0x | 470x |
| ring | 1122.8 | 36.8 | 0.3 | 30.5x | > 1123x |
| sieve | 1311.8 | 25.8 | 2.1 | 50.8x | 628x |

Geometric mean, yan/python: 37.6x. Python times here are tens of milliseconds over a ~20 ms startup,
so they move by up to 2x between sessions on a shared host; read the Python ratios as 20x to 60x.

## Register VM

Same host and session as the walker rerun beside it; `yan` with the register bytecode VM (each
function compiled to slot-resolved registers, typed ops for the scalar intrinsics), 5 runs.

| program | walker ms | VM ms | speedup | python ms | VM/python |
|---|---:|---:|---:|---:|---:|
| collatz | 2918.2 | 154.9 | 18.8x | 46.9 | 3.3x |
| fib | 1032.1 | 76.0 | 13.6x | 17.3 | 4.4x |
| loop | 1267.1 | 41.4 | 30.6x | 39.2 | 1.1x |
| mandel | 782.1 | 19.1 | 40.9x | 21.3 | 0.9x |
| ring | 1769.7 | 64.7 | 27.4x | 43.9 | 1.5x |
| sieve | 1956.4 | 212.8 | 9.2x | 33.4 | 6.4x |

Geometric mean speedup over the walker: 20.8x; yan/python: 2.3x.

## VM fast paths

Instruction counts (callgrind, millions), which are stable where wall times on a shared host are
not. Fused compare-and-branch, `if c { break }` as one branch, frames laid out without cloning,
std calls on the argument registers in place and starting at the dispatch stage that last
handled the call site, i64 division on the hardware path.

| program | before | after | change |
|---|---:|---:|---:|
| collatz | 2500 | 1825 | -27% |
| fib | 1113 | 775 | -30% |
| loop | 568 | 503 | -11% |
| mandel | 270 | 253 | -6% |
| ring | 949 | 892 | -6% |
| sieve | 1761 | 1277 | -27% |
