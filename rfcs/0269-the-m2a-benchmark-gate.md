# 0269: The M2a benchmark gate

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R389, as changed here

## Summary

R389 holds M2a to the speed of Rust, C and Zig on a set of programs. Two of its workloads need `table` and
`http`, which come with M2b (#3086), nothing keeps the inputs we tune on apart from those that decide
(#3889), and what is measured was not said. This fixes the set, `bench/gate`, before any figure on the
inputs that decide it is known; the limits of R389 stay as they are. The figures on the tuning inputs were known.

## Decisions

### D1: table queries and a JSON service without `table` and `http`

Options: (a) move both workloads to the M2b gate; (b) keep them, over what M2a has.

Under (a) the gate would be two numeric kernels, a parser, a graph and a ring buffer: hash maps, sorting,
text and allocation, where most programs spend their time, would be measured first in M2b. In (b) the query
program holds its tables as one list a column, which is how `table` will hold them, and does a filter, a
hash join, two groupings and a sort. The service reads its requests from standard input, one a line, so that
what is measured is the decoding, the state and the encoding, and not the kernel's sockets.

- Decision: (b), 2027-01-01. M2b adds both over `table` and `http` to its own gate.
- Row: R389

### D2: the inputs

Options: (a) one input a program; (b) a tuning input and a held-out one.

With (a) an optimization can fit the input that is measured. Rattle's zlib (anthropics/rattle at 3237c149)
was tuned on one set of files and reports its speed on 42 others. Ours are made from a size and a seed, so a
held-out input is another size and another seed, committed with the set and before any result on it.

- Decision: (b), 2027-01-01. The gate reads the held-out inputs alone.
- Row: R389

### D3: what is compared

Options: (a) instructions, which repeat exactly; (b) wall time of the whole process.

Instructions say nothing of cache misses, of mispredicted branches or of how many run at once, and a
vectorized loop has few that each do more. A user waits for the wall time. It varies, so a figure is the
median of rounds. A round runs every program in every language once, in a random order, on a host that does
nothing else. A run that took one program after the other gave Yan 0.97 of Rust's time, and another of the same
code 1.08, since a shared host has slow minutes.

A program's input is a file on its standard input. Through a pipe, the program would wait for the script that
fills it, which took 3.5 ms of a run of the lexer's 17, the same for each language.

So a mean has an interval too: the middle 95% of the means of as many rounds, drawn again from those that were run.
The gate passes where the upper end is within the limit. A figure goes with its rounds, the host, the compilers,
how they were called, the commit and the date, which `run.py` prints. Instructions are recorded beside it
(`--callgrind`), for work on the compiler.

- Decision: (b), 2027-01-01
- Row: R389

### D4: the builds

Each language has its release build for the same processors, x86-64-v3 or Armv8, with the whole program in one
unit, optimized again at level 3 when it is linked: `yan build --release`; `rustc -C opt-level=3
-C overflow-checks=on -C lto=fat -C codegen-units=1 -C panic=abort`; `clang -O3 -flto -ffp-contract=off`; `zig build-exe -O ReleaseFast`. Yan and Rust check
overflow and bounds, and C and Zig do not. No language's floats are relaxed.

The programs use the algorithm of the Yan one and the library of their own language. Where C has none, for hash
maps and JSON, the program has its own. Rust and C read JSON with a reader written for the two types, as a
derive would make it, since the set has no packages. Each prints its result, and `run.py` takes no time
before all print the same.

- Decision: as above, 2027-01-01
- Row: R389

## Spec changes

23 (M2a, the benchmark set).
