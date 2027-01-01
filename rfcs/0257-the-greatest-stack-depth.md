# 0257: The greatest stack depth of an embedded program

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what three stack tools do, the linked papers, and
  measurements on the suite.
- Rows: R1660

## Summary

R321 asks for a sound greatest stack depth of a program with profile `embedded`, in what `yan build`
prints. This RFC says what the figure is read from, what it covers, and what a program gets that has none.

## Evidence

- **StackAnalyzer and Stacktool** read the machine code of the finished program. Regehr, Reid and Webb
  ("Eliminating Stack Overflow by Abstract Interpretation", ACM TECS 4(4), 2005) give the reason: the
  depth depends on what the compiler, the assembler and the linker did. Stacktool's authors name indirect
  calls and jump tables as what defeats it.
- **GNATstack** and **cargo-call-stack** read what the compiler writes down for each function. Both
  need help for code that the compiler didn't make (assembly, a library that is built already), and
  cargo-call-stack says that its list of what an indirect call reaches can lack entries, since LLVM's
  types of pointers no longer say.
- **GNATstack** takes the missing figures from a file that the user writes. Nothing checks them.
- **The suite.** The greatest depth of most small programs is a panic in the runtime, whose text Rust's own
  library writes. A list made by Yan's code generators has none of that.

## Decisions

### D1: what the figure is read from

1. The machine code of the executable that `yan build` made, before its symbols are stripped
   (recommended). It counts what runs: each push, the slots of a register allocator, the arguments of a
   call, a frame that an optimiser merged into another. It is the same work for Cranelift, for a release
   build and for the runtime, and none of them has to be trusted.
2. The frame sizes of each code generator. Cranelift and the release generator each give a list, and the
   runtime, which Rust compiles, needs a third. A jump that leaves its frame (`become`) and what a caller
   pushes are in no list.
3. Running the program. A run shows a depth that is reached, never the greatest.

Each function is followed from its first instruction, with the depth, and the function whose address each
register holds. An instruction that no path reaches doesn't count, and neither does what comes after a
call that never returns. A function that would return at another depth than it started at has no figure:
it shows that the reading went wrong.

- Decision: 1
- Row: R1660

### D2: what a call through a pointer reaches

1. In the program, every function whose address it takes and whose slot types are those of the call, from
   its MIR (recommended). It is the set of a `dyn` call in R321: the deepest counts. In the runtime, a
   list in `crates/yan-stack/src/runtime.rs` that says for each such call what it reaches; one that is
   missing there gives no figure. The list is a claim, so it is short, and each line gives its reason.
2. Every function whose address is taken. It is sound with no list, and almost no program has a figure,
   since the runtime's formatter then reaches the program.

What the runtime enters again with a smaller part of its input (a sort, the product of two big integers, a
key made of keys) counts as often as the size of the memory, or the program's own types, allow.

- Decision: 1
- Row: R1660

### D3: what the user sees

`yan build` prints `PROGRAM: N bytes of stack at most`. A program with no figure is E321, which names
the program's functions around the cycle, or the runtime's function where the program has none there.
No executable is kept, as R321 asks: the promise of the profile is the figure.

`yan check` still finds a cycle of plain calls, with its place in the source (E321). `yan build` finds
what only the machine code shows: a cycle through function values, and a value of a type that contains
itself, which is dropped by a function that calls itself. An optimiser can take such a cycle away, so a
release build can have a figure where a debug build has none. `yan run` and `yan test` need no figure.

- Decision: as above
- Row: R1660

### D4: what the figure covers

Everything from the first instruction of the program, which runs `main`, to the end of the process. It
includes a panic at the deepest place, with its message and the handler that `abort` names. A program on
this board has one stack: a task of a `par` block runs on its parent's, and no interrupt exists.

A board's own interrupts, and a manifest's stack reserve (E322, #1894), come with the boards (R326, M4).

- Decision: as above
- Row: R1660

## What is checked

- `tools.board_depth` makes programs with call graphs at random. Where one path runs, the figure is the
  depth of the run, measured at each instruction. Where values choose the path, no run is above it.
- The board leg of `tools.difftest` compares the figure with the depth that each program of the suite
  reaches.

## Spec changes

17.1 (a paragraph after the stack bound).
