# 0210: Stack overflow is a panic

- Status: accepted (2026-12-24, under standing acceptance #2437; decision recorded in issue #2204
  on 2026-11-30); D5 deferred
- Research: no study (no Claude Doc). The evidence is the runs below, at main `758e0985`, and the
  rule of Rust, Go and Java.
- Rows: R1512 (D1), R1513 (D2), R1514 (D3), R1515 (D4), with their conformance cases in the same
  PR (case with row, #1025).

## Summary

Spec 6.7 closes the list of undefined behaviour and its "not UB" line names leaks, deadlock and
overflow, but not a stack that runs out; 8.3 lists no panic kind for it. Only the embedded profile
bounds the stack (17, static stack bound) and only `std.evented` coroutines get a guard page
(9.7). So a hosted program that recurses too deep does whatever the host does: the toolchain's
own Rust runtime reports it when the program runs inside `yan`, and an executable from
`yan build` dies of SIGSEGV with nothing on stderr. This RFC makes an overflow a panic of a new
kind `stack` on every backend, keeps every other memory fault as it is, and puts the depth at
which it happens in the nondeterministic tier.

## Evidence

- **What main does.** `down(n) = down(n - 1) + 1` called with `n = 100000000`, after printing
  `start`, at `758e0985`:

  | Engine | Exit | stderr |
  | --- | --- | --- |
  | `yan run` (interpreter) | 134 (SIGABRT) | `thread 'main' (…) has overflowed its stack` / `fatal runtime error: stack overflow, aborting` |
  | `yan run --backend cranelift` | 134 | the same, thread `main` |
  | `yan run --backend machine` | 134 | the same, thread `<unknown>` |
  | `yan run --ub` | 134 | the same, thread `<unknown>` |
  | `yan build` (Cranelift or machine backend), then the executable | 139 (SIGSEGV) | nothing |

  The four in-process engines report through the Rust runtime of the `yan` binary, which is not
  a Yan panic: no `panic(kind)` line, status 134 as for `shutdown`, and a message that names a
  Rust thread. The executable has no handler at all. The interpreter, on the main thread's 8 MiB
  stack, overflows between depth 2,000 and 5,000 (it uses 2 to 4 KiB of host stack per Yan call);
  native code at depth 80,000 still runs.
- **No crate installs a handler or a guard.** Pool workers get 256 MiB stacks
  (`crates/yan-rt/src/pool.rs`) with glibc's one-page guard; Cranelift is built without stack
  probes (`enable_probestack` defaults to false), so a frame larger than the guard can step over
  it and write below the stack.
- **Prior art.** Rust: a guard page on every thread, a SIGSEGV and SIGBUS handler on an
  alternate signal stack that compares the fault address with the faulting thread's guard
  range, prints `thread '…' has overflowed its stack` and aborts; any other fault restores the
  default disposition and repeats. Rust also emits inline stack probes for every frame larger
  than a page on x86-64 and AArch64, so no frame steps over the guard. Go:
  stacks grow until 1 GB, then `runtime: goroutine stack exceeds 1000000000-byte limit` and
  `fatal error: stack overflow`, exit 2, never recoverable. Java: `StackOverflowError`, an
  `Error` that programs are told not to catch. Each makes an overflow a defined, loud end of the
  thread or process, and none fixes the depth.

## Decisions

### D1: an overflow is a panic of kind `stack`, never UB

A thread that runs out of stack panics with kind `stack`, which joins the closed list of 8.3:
`panic(stack): the stack overflowed`, status 101, no operand fields (the depth is not
deterministic, D4, so it is no field and not in the message). It is not undefined behaviour:
6.7's "not UB" line names it beside overflow and division by zero. The kind comes from the one
table every engine reads (`yan_rt::panic_kind::KINDS`) and its text from `yan_rt::panic_text`,
so `ex f(…) panics stack` is checked against the same list as every other kind (8.4).

Options weighed: a `fail` value (a recoverable error, as Java's `StackOverflowError` can be
caught) is rejected, since the code that would handle it runs on the stack that has run out and
8.3 makes bugs panics; UB is rejected, since safe code can recurse without bound. Recommended
and taken: a panic.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; recorded in
  #2204 on 2026-11-30)
- Row: R1512

### D2: native code: a guard region, stack probes and a handler on an alternate stack

Native code runs with a guard region below the stack of the main thread and of every thread Yan
starts (the kernel's stack guard gap below the main thread's stack, glibc's guard pages at the
low end of a thread's mapping), and every frame larger than a page touches its pages in order
(Cranelift's inline stack probes), so an overflow faults in the guard region first and never
writes past it. The runtime installs a SIGSEGV and SIGBUS handler with an alternate signal
stack for every thread Yan starts: a fault the kernel raised at an address inside the faulting
thread's guard region writes the panic line of D1 and exits with status 101. Any other fault,
and a SIGSEGV or SIGBUS another process or `raise` sent, restores the disposition that was there
before and returns, so the fault repeats and ends the process as it did before this RFC. A
native executable installs the handler at start; `yan run` installs it after compiling and
before running the program, so an overflow of the toolchain itself keeps the toolchain's report.

Linux is the target where the runtime knows each thread's guard region. On another host the
handler cannot tell an overflow from another fault: it writes one line saying the process died of
a fault it could not classify, then lets the signal end the process (fail loud, no silent
death and no false `stack` panic).

Options weighed: Go's growable, copied stacks need moving pointers into the stack, which Yan's
views and `Ptr` forbid; a depth counter in native code costs a compare per call and still misses
an overflow in a foreign or runtime frame. Recommended and taken: Rust's design, with probes.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; recorded in
  #2204 on 2026-11-30)
- Row: R1513

### D3: the interpreter and the checked machine: a red zone at each call

The interpreter and the checked machine are Rust code that recurses once per Yan call. Each
raises the D1 panic at a Yan call when less than a red zone of the host thread's stack is left:
512 KiB, or an eighth of a smaller stack. It is a regular panic there: the interpreter prints its
frames as for any panic (18.7, past 100 frames the first and last 50), and `yan test` reads its
record like any other. The D2 handler backs both up, for an overflow inside one runtime
operation.

Options weighed: a fixed Yan call depth would make the interpreter's limit deterministic but
differ from native code anyway (D4), and would still let a deep runtime operation overflow the
host; the red zone measures the resource that runs out. Recommended and taken: the red zone.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; recorded in
  #2204 on 2026-11-30)
- Row: R1514

### D4: the depth is nondeterministic, the panic is not

The depth at which a stack overflows depends on the backend, the build mode, the thread and the
host's limits, so it is in the nondeterministic tier of 7.7, like the schedule of tasks. That a
program that recurses without bound panics `stack` is deterministic. `ex f(…) panics stack` names
a kind of the list, so it is no E620; under `yan test` the step and depth budgets of an example
(R309) end an unbounded recursion first, deterministically, as they do today. Nothing runs after
the overflow: no drop, no flush of held output; in native
code the process ends in the handler, and output a `par` block held for arms not yet joined is
not written.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; recorded in
  #2204 on 2026-11-30)
- Row: R1515

### D5: the static bound for hosted code (deferred)

The decision of #2204 makes R321's static stack bound an opt-in proof attribute for hosted code,
so a function can be proven never to panic `stack`. It needs a sound per-frame stack size for
native code, which only the backend knows after register allocation, and a reserve to compare it
with on each host thread. That is a backend pass of its own; this RFC records the decision and
leaves it to a follow-up issue, with no row.

- Decision: accepted, implementation deferred to a follow-up issue (standing acceptance, lead
  2026-11-30, #2437)
- Row: none

## Spec changes

- 6.7: the "not UB" line names a stack overflow (D1).
- 7.7: the depth at which a stack overflows is in the nondeterministic tier (D4).
- 8.3: kind `stack` joins the list of R1338; a paragraph gives D1 to D4.
- 9.7: unchanged; its coroutine guard page is the D2 guard region of a coroutine's stack.
