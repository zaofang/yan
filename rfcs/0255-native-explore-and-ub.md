# 0255: `--explore` and `--ub` on native builds

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is how CHESS, Shuttle, loom, Miri and the LLVM
  sanitizers work, and a comparison of both engines on the conformance suite's concurrent programs.
- Rows: R1657, R1658

## Summary

Section 23 lists "`yan test --ub` and `--explore` on native builds" for M2a. Both were refused with
`--backend`. This RFC says what each means there. `--explore` runs the compiled test under every schedule
that the interpreter would try. `--ub` runs the checked machine on the MIR that native code is made of.

## Evidence

- **Explorers run compiled code.** CHESS (Musuvathi and others, OSDI 2008) puts a scheduler of its own
  under a compiled program and starts the program again for each schedule. Shuttle and loom do the same for
  Rust. Each gives control back at every synchronizing operation and nowhere else.
- **Checkers of undefined behaviour don't.** Miri interprets Rust's MIR, because the rules are about
  values that machine code no longer has: provenance, borrows, uninitialized bytes. LLVM's sanitizers
  instrument the code. Each finds one family (addresses, threads, uninitialized memory), two of them can't
  be in one build, and each needs a runtime of its own and every linked library built for it.
- **MIR is the last IR that the compiler owns (R1048).** A code generator only translates it. So what the
  checked machine says of a program's MIR, it says of the program that native code is made of.

## Decisions

### D1: `--explore` with a native backend

1. The explorer of the interpreter chooses each schedule of the native test (recommended). The test is
   built with a yield before each synchronizing operation, one list of operations for both engines. Each
   schedule is a process of its own, as each native test is (R1653), and the scheduler in it asks the
   explorer which task runs next. Counts, bounds, shrinking, the saved schedule and the failure are then
   the interpreter's by construction.
2. An explorer inside the program. It would be faster, and a second implementation of `explore`, `pct`,
   estimates and shrinking that can drift from the first.
3. Exploring on the interpreter only. A fault of the native scheduler, channels or actors would stay
   unseen.

A `par` in an explored test runs its arms as tasks of one thread and not on the pool, since the explorer
chooses the order. What the pool does is the subject of R1072's own tests.

- Decision: 1
- Row: R1657

### D2: `--ub` with a native backend

1. The same run as without `--backend`: the checked machine on the program's MIR (recommended).
2. An instrumented native build. It would find fewer of the items of 6.7, for the reasons above, and need
   LLVM's sanitizer runtimes in the toolchain. It would see what C code does, which the machine can't. That
   is a reason for a flag of its own later, not for another meaning of `--ub`.
3. A refusal. The user would learn that a check is missing that isn't.

So `--ub` has one meaning, `yan --backend cranelift test --ub` reports what `yan test --ub` does, and its
repro is that command.

- Decision: 1
- Row: R1658

## Spec changes

18.4 (native tests, UB-checked tests, schedule exploration), R1381 and R1653 (what is refused).
