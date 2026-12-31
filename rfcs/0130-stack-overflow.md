# 0130: Stack overflow is a panic of kind `stack`

- Status: accepted, replaced by RFC 0210
- Research: #2204, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: none; RFC 0210 decides the same points and lands them (R1512 to R1515); the static bound is deferred (#4261)

## Summary

Stack overflow on a hosted target is not in the closed list of undefined behaviour, not in its "Not
UB" line (6.7), and not a panic kind (8.3). Only the embedded bound (R321) and the evented
coroutine guard page (9.7) mention stacks. What happens today, measured on main 65f793f with
`f(n) = if n == 0 then 0 else 1 + f(n - 1)` called with 10^8:

| Backend | Result |
| --- | --- |
| interpreter (`yan run`) | the interpreter's own Rust stack overflows: `thread 'main' has overflowed its stack`, exit 134 |
| Cranelift JIT (`yan run --backend cranelift`) | the same Rust message, exit 134, since the code runs inside `yan` |
| native executable (`yan build`) | `Segmentation fault`, exit 139, no message |

None of them is a Yan panic, and the built program dies with no record. This RFC makes overflow a
panic with its own kind on every backend.

## Decisions

### D1: overflow panics with kind `stack`

Recommended: running out of stack is a panic of kind `stack` (8.3), never undefined behaviour; 6.7's
"Not UB" line names it. It aborts as every panic does: `panic(stack): message` on standard error,
the record-and-replay ring buffer written if one is bound, exit status 101, no unwinding and no
drops. The message names the task path and the thread's stack size. The stack trace is printed as
far as frame pointers can be walked from the handler; the kind and the status are exact. RFC 0128's
closed list of kinds gains `stack`.

Options weighed: Rust prints "has overflowed its stack" and aborts (SIGABRT, 134); Go grows stacks up
to 1 GB and then stops with a fatal error; Java throws `StackOverflowError`, which can be caught.
Yan has no catch (8.3), so the choice is between Rust's abort with its own message and a panic like
every other run-time stop. A panic gives tools one shape to read (exit 101, `panic(kind)`, the
record), lets `ex f(...) panics stack` test it (RFC 0128), and keeps `yan why` and the replay
buffer working.

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of
  2026-11-30 to accept the most correct long-term option (#2204).
- Row: pending, with run cases on the interpreter and native.

### D2: guard pages and a handler on native

Recommended: every thread the runtime starts (the pool's workers, actor and blocking-pool threads)
has a guard page below its stack, and the main thread relies on the operating system's guard. The
runtime installs one handler for `SIGSEGV` and `SIGBUS`, run on an alternate signal stack that each
thread sets up when it starts. When the faulting address is inside the current thread's guard
region the handler writes the panic report with `write(2)` from storage prepared at thread start
(no allocation and no lock, since only async-signal-safe calls are allowed there) and ends the
process with `_exit(101)`. Any other fault restores the default action and re-raises it, so a real
memory error still crashes as before. The alternate stack is sized from `sysconf(_SC_SIGSTKSZ)`, or
`getauxval(AT_MINSIGSTKSZ)` where present, never the fixed `SIGSTKSZ`, which glibc 2.34 stopped
treating as a constant because newer vector state does not fit it. On Windows the runtime calls
`SetThreadStackGuarantee` on each thread and handles `EXCEPTION_STACK_OVERFLOW` in a vectored
exception handler. A fault in a foreign frame (an `extern` call) is handled the same way, since the
guard does not depend on whose code touched it.

This is the mechanism Rust's standard library uses on Unix (guard page, handler on an alternate
stack, address check against the thread's guard range); Yan's native code needs it because a built
program does not run Rust's start-up code.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a native case that builds and runs a deep recursion and expects exit 101.

### D3: the interpreter checks before the host stack runs out

Recommended: the interpreter checks the space left on its own stack at each Yan call and panics
with `stack` when less than a fixed reserve remains, before the host stack overflows. The panic is
a `Stop::Panic` like any other, so `yan test` reports it and RFC 0128's fresh machine sees it. The
Cranelift JIT runs Yan code on the `yan` process's threads, so D2's handler covers it.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with the interpreter run case of D1.

### D4: the depth is not deterministic, the outcome is

Recommended: how deep a program can recurse depends on frame sizes, which differ between the
interpreter, Cranelift and LLVM, between targets and between optimization levels. So the depth at
which a run overflows is outside the bit-identical guarantee (7.7, R342), like the point at which a
bounded `alloc` handler runs out (R398). That a run which overflows ends with `panic(stack)` and
exit 101 is deterministic and the same on every backend. Conformance cases for `stack` recurse
without bound, so they overflow on every backend.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending.

### D5: a static stack bound on demand for hosted code

Recommended: `@stack_bound(bytes)` on a hosted function asks for R321's proof for that function's
call tree: the compiler computes a sound maximum stack depth by R321's rules (no recursion except
`become`, `@stack(bytes)` claims on `extern` functions, the deepest impl for a `dyn` call) and
rejects the function with a new E code when the bound exceeds `bytes` or cannot be computed. The
bound is reported by `yan build` as under `embedded`. The attribute changes no run-time behaviour;
it lets a program that must not overflow (a signal handler, a real-time task) prove it.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a pass case and a fail case for the new code.

## Spec changes

- 6.7: the "Not UB" line names stack overflow (D1).
- 8.3: the cause list and the kinds gain `stack` (D1).
- 7.7: the overflow depth joins the tier of R342 and R398 (D4).
- 22.4 (runtime support): guard pages and the handler (D2); 22.1: the interpreter check (D3).
- 10.6: `@stack_bound(bytes)` (D5); 17.1: R321 applies to it.
- 25: the new E code of D5.
- Appendix A: rows for D1 to D5.

Cases: a run case per backend that recurses without bound and expects `panic(stack)` and exit 101,
an `ex ... panics stack` case once RFC 0128 lands, and a pass and a fail case for `@stack_bound`.
