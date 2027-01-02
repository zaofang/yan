# 0269: The M2a benchmark gate

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01; D2 and D4 changed 2027-01-02, before the set landed)
- Research: none; the evidence is in the items
- Rows: R389, as changed here

## Summary

R389 holds M2a to the speed of Rust, C and Zig on a set of programs. Two of its workloads need `table` and
`http`, which come with M2b (#3086), nothing keeps the inputs we tune on apart from those that decide
(#3889), and what is measured was not said. This fixes the set, `bench/gate`, and how the inputs that decide
are drawn, before they can be known. The limits of R389 stay as they are.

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

Options: (a) one input a program; (b) a tuning input and another, fixed one that decides; (c) a tuning input, and
one that decides which is drawn when nothing can be tuned any more.

With (a) an optimization can fit the input that is measured. Rattle's zlib (anthropics/rattle at 3237c149)
was tuned on one set of files and reports its speed on 42 others. Ours are made from a size and a seed, so
another size and another seed make another input.

(b) was the first choice, and it failed within a day. On 2027-01-01 at 22:41 UTC the eight programs were timed
on the inputs that were to decide, on main at 530c24af in 21 rounds: 1.04 of Rust's time, 1.08 of C's and 1.04 of
Zig's, with a figure for each program. Graph and then the lexer were chosen for the next work from that table.
Nobody tuned on those inputs, but the work was picked by their result, so they can no longer say how Yan does on
an input that nobody has seen. They stay as `--set check`, to see that an optimization holds for another size.

Under (c) a verdict measures the merge commit of the last pull request before it that changes the speed of a
program. Each size lies between the one of the tuning input and one and a half times it, and a seed between 1 and
100,000. SHA-256 of that commit's hash, the program's name and the value's number, modulo the range, picks the
value (`drawn_from` in `run.py`). The hash does not exist before the code that it is for has merged.

`run.py --set verdict` takes no commit with changes, and none that is not on main. It builds `yan` from it
first. The set is run once for a verdict, and the result is reported whatever it says. After a failed one the
next verdict measures a new merge commit of a change in speed, and so has new inputs.

- Decision: (c), 2027-01-02. The gate reads `--set verdict` alone.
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
-C overflow-checks=on -C lto=fat -C codegen-units=1 -C panic=abort`; `zig cc -O3 -flto -ffp-contract=off`, which is
clang; `zig build-exe -O ReleaseFast`. Yan and Rust check overflow and bounds, and C and Zig do not. No
language's floats are relaxed.

All four go through one major version of LLVM, and `run.py` takes no time where C's differs from Rust's, whose
LLVM Yan links. An older one would flatter Yan against C: on the tuning input the nbody of C executes 744 million
instructions from clang 18 and 660 million from clang 22. Rust's executes 538 million and Yan's 579 million, and
that gap stays. Medians of 15 rounds were 118 ms, 114 ms and, for Rust, 94 ms. The source is the same step by step,
but LLVM works on two pairs of bodies at once in Rust's and Yan's, and on most of C's one after the other.

The programs use the algorithm of the Yan one and the library of their own language. For Rust that is `std`'s
`HashMap`, which hashes with SipHash, so that nobody can choose keys that flood it. Yan's dicts resist a flood
too, in another way: they use a fast keyed hash, and SipHash once an index shows signs of a flood (R387).
Where C has none, for hash maps and JSON, the program has its own. Rust and C read JSON with a reader written
for the two types, as a derive would make it, since the set has no packages. Each prints its result, and
`run.py` takes no time before all print the same.

The C, Rust and Zig programs free all that they allocate before they end. A release build of Yan leaves what
`main` still holds at its end to the system (RFC 0274), as they could, so a figure has that difference in it.

Hashing is much of `query`, and some of `lexer` and `json`. A Rust program may choose a fast hash and give up the
resistance, so `run.py` also builds these three with the algorithm of foldhash (`fold.rs`), which is keyed, and prints
what the mean against Rust would be with it. That figure decides nothing, and a verdict gives both.

- Decision: as above, 2027-01-01, with the compiler of C and the second figure of 2027-01-02
- Row: R389

## Spec changes

23 (M2a, the benchmark set).
