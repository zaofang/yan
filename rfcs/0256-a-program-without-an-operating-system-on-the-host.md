# 0256: A program without an operating system, built for the host

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what Rust, Zig and the embedded test tools do, the
  System V and Linux interfaces, and 17.1.
- Rows: R1659

## Summary

Section 23 asks for a freestanding binary in the conformance suite for M2a. The boards of R326 are M4, so
this one is for the processor that the suite runs on. Until now `yan build` linked a package of profile
`embedded` with the C library, its loader and a runtime for an operating system. This RFC says what it
makes instead.

## Evidence

- **Rust** builds such a program for a target without a system (`x86_64-unknown-none`) or with
  `-nostartfiles` and an own `_start`. The targets without a system use no vector registers, which passes
  a float another way than the rest of the toolchain.
- **Zig** (`-target x86_64-freestanding`) gives an ELF file with the program's own `_start` and no library.
- **Tests of embedded code** run on the host too (`embedded-test`, Zephyr's `native_sim`), since a
  processor at hand finds most faults faster than a board. What they read is the program's output over a
  debugger (semihosting, RTT), not a system call of the program.
- **The Linux kernel** starts a static ELF file at `_start` with the stack at a multiple of 16. It needs no
  loader and no library for it.

## Decisions

### D1: what `yan build` makes of a package with profile `embedded`

1. An executable for the kernel alone: static, at a fixed address, with no library, no loader and no
   symbol left over, on the runtime without an operating system that WebAssembly builds have (#4724)
   (recommended). It shows that a program of the profile needs nothing else, which a check alone can't.
2. What a hosted program gets. The profile would promise what nothing tests.
3. A flag. The manifest says already what the program is for.

The runtime asks the kernel for two things: the board's memory as it starts, and the end of the process
with the status of R1619. It never reads or writes a file, so what the program says stays in its memory,
as on a board. A test reads it there when the program ends.

- Decision: 1
- Row: R1659

### D2: the memory of this board

R1616 and R1622 give a program without an operating system no heap but its own. So it has to know where
its memory is.

1. 256 MiB at `0x2000_0000`, zeroed, for the program alone (recommended). It is where Arm's Cortex-M has
   its memory, so a handler of `alloc` written for one runs on the other. The runtime keeps its own state
   elsewhere.
2. `Global`, as on WebAssembly. A board has no memory that grows, and the host would hide that.

- Decision: 1
- Row: R1659

### D3: which hosts

x86-64 Linux. macOS starts no program without its system library, and 64-bit ARM Linux waits for someone
who needs it. `yan build` says so there, and `yan run` and `yan test` run the package everywhere.

A call of a foreign function is refused too, since the board has no library to call. What links one is
the manifest's `native` table (12.7), which is not built yet.

- Decision: as above
- Row: R1659

## Spec changes

17.1 (a paragraph after WebAssembly).
