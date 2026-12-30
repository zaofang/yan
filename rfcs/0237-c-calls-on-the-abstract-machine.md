# 0237: C calls on the abstract machine

- Status: accepted
- Research: none; the options and measurements are below
- Rows: R1582

## Summary

`yan run` sends a program that reads memory through a pointer to `yan-machine`, whose memory is abstract (6.1). The machine called only a closed table of `libm` functions, so a program that both used a pointer and called C had no reference result. A hosted machine run makes those calls for real, over host copies of the allocations they reach.

## Decisions

### D1: how C reaches abstract memory

C takes real addresses. Options:

1. **Mirrors.** Each allocation a call can reach, directly or through pointers stored in memory, has a host block. The machine's bytes are written to it before each call, with every pointer translated to the block it names, and the bytes C changed come back after. A pointer C returns or stores that names a block becomes a pointer into the allocation again.
2. **Real addresses for every allocation.** The machine would allocate in host memory and keep its abstract bytes beside it. Each load and store pays for two memories, and a stray C write lands in both.
3. **Keep refusing.** The acceptance of #1524 asks for the interpreter's output of each FFI feature, and most of them return or keep pointers.

Miri's native-library mode chose option 2, because its allocations already are host blocks. Here they are not, and C calls are rare beside loads, so option 1 costs only the programs that use it.

A block keeps its address for the whole run, since C may keep a pointer between calls (`putenv`), and every block is written and read back at every call for the same reason. Memory C allocated has no block: the machine reads and writes it in place, where the program's `unsafe` asserts it is live.

- Decision: option 1 (standing acceptance, #2437, 2026-12-30)
- Row: R1582

### D2: when

Only when `yan run` chose the machine in the interpreter's place, since the interpreter makes the same calls. `--ub` and `--backend machine` keep the closed table: a checked run cannot see what C reads, and those runs execute generated and mutated programs, which must not reach the host (the capability review of 2026-11-16).

`yan run` also sends a program to the machine when it only looks through a pointer or at its address. The pointer may be C's, and the interpreter passes C a copy of a view, so an address in it means nothing.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1582

## Spec changes

6.1: a sentence on C code and what a checked run does with it.
