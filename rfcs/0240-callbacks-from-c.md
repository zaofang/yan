# 0240: Closures passed to C

- Status: accepted
- Research: none; the options are below
- Rows: R1585

## Summary

12.5 has `scoped fn` and `escaping fn` parameters on extern items, and 12.7 says a closure crosses as `{fn, ctx}` or `{fn, ctx, drop}`. Neither backend passed one (E017), and the spec did not say where the three words go in the C signature or what a panic in a callback does. This RFC says both (#1524 item 3).

## Decisions

### D1: the C signature

A callback parameter is consecutive C parameters: the function, then its context, and for `escaping` then the function that drops the context. The C function takes the callback's declared parameters and then the context, and returns the declared result. The drop function takes the context.

So `f: escaping (i32) -> i32` is `int32_t (*f)(int32_t, void *), void *ctx, void (*drop)(void *)`.

Evidence:

- GLib's convention is this one: a callback parameter, `user_data`, then a `GDestroyNotify`, with `user_data` the callback's last parameter. GObject introspection derives the `closure` and `destroy` links from that order.
- POSIX.1-2024 `qsort_r`, glibc's `dl_iterate_phdr` and `twalk_r`, and `pthread_create` have the function and its context side by side, and the context last in the callback.

Alternatives:

1. A context position written on the item (`ctx = 0`). It reaches the libraries that put the context first (SQLite, BSD's old `qsort_r`). It can be added later and changes nothing here. A C shim reaches them today.
2. Code made at run time, one stub per closure, so that a C function with no context parameter works (`qsort`, `signal`). It needs writable executable memory, which iOS, SELinux policies and hardened kernels refuse. No.
3. The context in thread-local storage, for the same functions. It fails when C calls from another thread, and when one callback runs inside another that C keeps. No.

A C function with no context cannot take a closure, so passing it one is undefined, as any wrong declaration of a C function is. Plain C function pointers, for functions that capture nothing, are their own item (#1524).

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1585

### D2: ownership

`scoped` lends the closure for the call. `escaping` takes it: the call is a `sink` use, so the closure captures no view, `var` or capability (E406, E306), and C drops it by the function it was given. C code that never calls that function leaks the closure, which is safe.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1585

### D3: what crosses

A callback's parameters and result are what an extern item's are, without `CStr`, views and records by value: an integer, `f64`, `bool`, `Ptr[T]` or `Option[Ptr[T]]`. A callback has at most five integer parameters, which with the context fill the six registers of System V. The bits above a small integer's width are unspecified in its register, so the entry ignores them.

- Decision: as above (standing acceptance, #2437, 2026-12-30)

### D4: panics

A panic in a callback reports as any panic and ends the process there, with its exit code. It does not unwind the C frames above it, which may have no unwind tables and would skip their own clean-up. 12.5 already forbids the other direction. A callback cannot fail (E904), so a panic is its only early exit.

- Decision: as above (standing acceptance, #2437, 2026-12-30)
- Row: R1585

### D5: the interpreter

A program that passes a callback runs on the machine under `yan run`, as RFC 0237 has it for pointers. C gets one of a few fixed entries, which reads every register, finds the closure by its context, and runs it on the machine that made the call. The machine's memory and C's are synchronized on each crossing, both ways.

One limit: the machine runs on one thread. A callback from a thread that C started, or after `main` returned, stops with "C called back into the program from outside an extern call". Native code runs it.

- Decision: as above (standing acceptance, #2437, 2026-12-30)

## Spec changes

12.5: the paragraph on callbacks says the C parameters and what a panic does.
