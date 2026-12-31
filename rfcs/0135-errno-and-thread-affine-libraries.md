# 0135: errno, GetLastError and thread-affine libraries

- Status: accepted
- Research: #2207, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1267, R1306 to R1309

## Summary

Foreign code reports most failures through a per-thread error slot, `errno` in C and
`GetLastError` on Windows, and some libraries must be called from one OS thread: OpenGL contexts
are current per thread, C thread-locals live per thread, and AppKit and UIKit accept calls only on
the process's first thread. Yan can do neither today. Spec 12 never mentions the error slot, and a
Yan read of it after an extern call can see a value written by the runtime or by another call made
between the two (allocation, a scheduler switch, a drop). Nothing pins a task to an OS thread:
`pool` branches run on any worker (6.5), and the interpreter runs `main` on a thread it starts.
This RFC adds two markers on extern items, `@errno` and `@last_error`, whose generated wrapper reads
the slot in the same native frame as the call and fails with `core.ffi.SysError`; a marker on an
extern library, `@thread_affine`, whose capability is neither `Send` nor `Sync` and whose calls
all run on the process's first thread; and a `sched` handler, `main_thread`, that runs every task
of its scope on that thread so those tasks may share the library.

## Decisions

### D1: `@errno` on an extern item

Recommended: an extern function item may carry `@errno`, with an optional failure condition:

```
unsafe extern "C" lib c link "c"
    @errno(-1)
    unsafe open(path: CStr, flags: c_int) -> c_int
    @errno(null)
    unsafe fopen(path: CStr, mode: CStr) -> Option[Ptr[c_void]]
    @errno
    safe strtol(s: CStr, end: Ptr[Ptr[c_char]], base: c_int) -> c_long uses none
```

The item's Yan type gains `fail SysError` (D3). The generated wrapper is one native function that
makes the call and reads `errno` before any other code runs, Yan or runtime: no allocation, drop,
handler, scheduler switch or check sits between the call and the read.

- `@errno(v)`, where `v` is an integer literal of the result type: the call failed when it
  returned `v`. The wrapper reads `errno` only then and fails with `SysError { code }`; otherwise it
  returns the result.
- `@errno(null)`, on a result that is a pointer, an `Option` of a pointer (12.4), or `Owned`: the
  call failed when it returned NULL.
- `@errno` with no condition: the wrapper sets `errno` to 0 before the call and fails when it is
  not 0 after it. This is the POSIX rule for functions such as `strtol` and `readdir`, whose every
  result is a valid value.

A condition whose type does not fit the result, `@errno(null)` on a non-pointer, or `@errno` on an
item with no result, a `static` or a `type` is a new E code at the marker. `@errno` and `@last_error`
on one item is the same code. The marker may be combined with `uses none`, `nonblocking`, `safe`
and `unsafe`: reading the slot changes none of those claims. A test fake of a library (12.2)
implements the item with its full type and may fail with `SysError` like any other implementation.
`yan ffi import` never adds the marker, since C headers do not say which functions set `errno`; an
overlay adds it (12.6).

Options weighed: Rust exposes `io::Error::last_os_error()`, a free read that is correct only if
nothing between the call and the read touches `errno`, which Rust leaves to the programmer. Zig's
`posix.errno(rc)` takes the return value and reads `errno` only for the failure value, the shape
of `@errno(v)`. Python's ctypes `use_errno=True` saves `errno` in the same native frame as the
call, the guarantee this RFC gives. A free `errno()` read in Yan is rejected: a Yan program cannot
promise that the runtime runs nothing between two statements (an allocation, a drop or a task
switch may), so the read must be part of the call.

- Decision: accepted as recommended, 2026-11-30, under Antonio's standing instruction of
  2026-11-30 to accept the most correct long-term option (#2207).
- Row: pending, with a run case per condition form and a fail case for the new code.

### D2: `@last_error` on Windows

Recommended: `@last_error`, with the same three forms as D1, reads `GetLastError()` instead of
`errno`, and the no-condition form calls `SetLastError(0)` before the call. Win32 functions report
through `GetLastError` and many C runtime functions on Windows through `errno`, so both markers
exist on Windows and a library uses the one its documentation names. `@last_error` on an item
compiled for a target whose OS is not Windows is the new E code of D1, at the marker; a module
that targets several systems selects its items with target-conditional code (#2203).

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a fail case.

### D3: `core.ffi.SysError`

Recommended: `core.ffi` gains `record SysError { pub code: i32 }` with `Eq`, `Hash`, `Show` and
`Wire`, whose `show` prints `os error <code>`; like every record it is copied with `.copy()`. The code is the slot's value as the OS gives it:
an `errno` value, or a `GetLastError` value read as `i32` (the bit pattern of the `DWORD`, as Rust's
`raw_os_error`). `show` never calls `strerror`, whose text depends on the locale and the C library,
so output stays deterministic (law 7); the names of codes are later library work.

The name is not `OsError`: `ProcReason` and `NetReason` (17) already have a variant `OsError()`,
and one name for a record and for two variants that mean something else would make every
`OsError` in a program ambiguous to a reader.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending.

### D4: `@thread_affine` libraries

Recommended: an extern block may carry `@thread_affine`:

```
@thread_affine
unsafe extern "C" lib gl link "GL"
    unsafe glClear(mask: c_uint)
```

Then the library's capability (12.2) is neither `Send` nor `Sync` (6.4): it enters the auto-trait
table of R1040 as `Rc` does, so a `par` branch, a `par for` body, an actor, a spawned task or an
escaping closure that uses it is E415 or E417 at the use, by the existing checks. Every call through
it is therefore made by the task that `main` runs in, the root task, which is the only task that
receives it. The root task runs on the process's first thread from the start of `main` to its end,
under every std `sched` handler and on every backend: native code calls `main` on the thread the
loader started, and the interpreter runs every call into a thread-affine library on that thread
(it may run the rest of the program on another, sending each such call to the first thread and
waiting for it). A `@thread_affine` marker anywhere but on an extern block is the new E code of D6.

The rule is all a C thread-local, an OpenGL context or a main-thread toolkit needs: one task makes
every call, and that task never leaves the first thread. Options weighed: Go's
`runtime.LockOSThread`, a run-time call that pins the calling goroutine, which the programmer must
remember and which the type system does not check; Swift's `@MainActor`, a global actor that
isolates declarations to the main thread and is checked at compile time; Rust, where such handles
are `!Send` and frameworks such as winit require the event loop on the main thread at run time.
The recommendation is the Rust and Swift shape, checked by the Send rules Yan already has.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a fail case for E415 and one for E417 on a thread-affine capability, and a
  run case.

### D5: the `main_thread` handler

Recommended: std gains `main_thread`, a handler of the `sched` capability (9.1) that runs every
task of its `with` scope cooperatively on the process's first thread, switching at blocking
operations and choosing the runnable task by task path as `sequential` does (R390, R398). It
implements `Concurrent`, so `par concurrent` works under it (E708). Under a scope whose bound
`sched` handler is `main_thread`, resolved as E708 resolves it, the checks of D4 treat a
thread-affine capability as `Send` and `Sync`, because every task of the scope runs on the same OS
thread; exclusivity still holds, so an exclusive use in two branches is E402. A GUI program runs its
event loop in one branch and its other work in others, all on the first thread.

`main_thread` may be bound only in the body of `main`, outside any `par` block, `par for` body,
actor or closure, where the root task runs; any other binding is the new E code of D6, at the
binding, so no scope ever waits for a thread that is busy elsewhere.

Options weighed: a `main_thread.run(f)` operation callable from any task, which hands `f` to the
first thread (the Go `mainthread` package pattern, macOS `DispatchQueue.main.sync`). It needs the
root task to service a queue while it blocks, it deadlocks when the root task waits on the caller,
and a closure sent between threads cannot capture the thread-affine capability anyway. A program
that needs that pattern builds it with a channel to the root task. Rejected for 0.1.0.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending, with a run case and a fail case for the new code.

### D6: diagnostics

Recommended: two new E codes of the FFI family (25): one for a malformed `@errno` or `@last_error`
(D1, D2), one for a `@thread_affine` marker that is not on an extern block or a `main_thread`
binding outside the body of `main` (D4, D5). Each carries a fix: the accepted condition forms for
the first, and the place the marker or binding may go for the second.

- Decision: accepted as recommended, 2026-11-30 (same instruction).
- Row: pending; codes are taken in the PR that writes the spec.

## Spec changes

- 12.1: the markers of D1 and D2, the wrapper guarantee, and `@thread_affine` (D4).
- 12.2: a thread-affine library's capability and the root-task rule (D4).
- 12.6: `yan ffi import` never adds `@errno`; an overlay may.
- 6.4: the auto-trait table gains thread-affine library capabilities (D4) and the `main_thread`
  exception (D5).
- 9.1: the `main_thread` row of the handler table, and the root task on the first thread (D4, D5).
- 13.2 and 15.2: `{attr}` before an extern block.
- 17 (`core.ffi`): `SysError` (D3); (`std.sync`) `main_thread` (D5).
- 25: the two new E codes of D6.
- Appendix A: rows for D1 to D5.

Cases, one per row: run cases for `@errno(-1)` (a failing `open`), `@errno(null)` and `@errno` with
no condition (`strtol` out of range), a `@thread_affine` library called from `main`, and a
`main_thread` scope with two `par concurrent` branches using one; fail cases for a malformed
`@errno`, `@last_error` on a non-Windows target, a thread-affine capability in a `par` branch
(E417) and sent on a channel (E415), and `main_thread` bound outside `main`.
