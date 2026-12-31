# 0251: The abort handler of a freestanding program

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what Rust, Zig, Ada and C++ do, 7.1, 8.3 and 17.1,
  and `yan-rt` as it stands.
- Rows: R1617 to R1619

## Summary

17.1 (R324) says that a program for platform `freestanding` binds an `abort` handler, and 7.1 that
`abort` is a platform setting and no runtime capability. Neither says how it is written, what it is
given, or what happens when it is done. Today a panic of such a program prints a report on a standard
error that the platform does not have.

## Evidence

- **Rust:** a `no_std` program has exactly one `#[panic_handler]`, `fn(&PanicInfo) -> !`, in any crate of
  it. Boards pick one through a dependency (`panic-halt`, `panic-reset`, `panic-semihosting`). A program
  with none does not link.
- **Zig:** the root source file may declare `panic`. Without it the default of the target is used.
- **Ada (GNAT):** a zero-footprint runtime calls `__gnat_last_chance_handler`, one symbol for each
  program, with the text and the line. It must not return.
- **C++:** `std::set_terminate` binds a function at run time; the program ends if it returns.
- **7.1 and 7.4:** what the platform gives a program is named in `package.yag`, beside `platform`.
- **R1616:** a freestanding program may have no heap, so what a handler gets cannot need one.

## Decisions

### D1: `abort` names a function in the manifest

1. `abort="board.stop"` in the root's `package.yag`, the dotted path of a function, as `bins` names a
   module (recommended). One place says it, a reader of the manifest sees it, and a program has one.
2. An attribute, `@abort`, on a function anywhere. Rust's form. Two of them clash at link time, and a
   dependency may bring one unseen.
3. `with abort = h`. 7.1 rules it out: a panic before the block, or in another task, has no handler.

The manifest being the one place is a rule of Yan Core too, which has the call that gives the function to the
runtime. The runtime keeps the function for the whole run. A closure with captures would outlive what it
holds, and a call on a platform with a host would hide the report of every panic. So the call is E200
anywhere but at the start of a freestanding `main`, and there with a function that captures nothing.

### D2: it is given the kind and the message

`fn(kind: str, message: str)`: the two parts of the report of 8.3. The text is the runtime's and lives
until the program ends, and a `let` parameter takes no block and frees none, so a program with no heap can
read it and pass it to `io.eprint`. A `StrView` would have to be copied for that, which needs a heap.
Where the panic happened is in no part of the report that every backend has; it can be a third parameter
once R324's deferred log is specified.

### D3: when it returns, the program halts

1. It returns nothing, and the program halts then: no code of it runs again (recommended). A handler that
   resets the chip or waits for a debugger does so itself and never gets there. Forgetting to is safe.
2. Its result type is `Never`. The checker then asks for a proof of what the last line of most handlers
   is anyway.

A run on a host ends the process, with the exit status that 8.3 gives the panic, and prints nothing of its
own. A panic inside the handler halts at once: status 134 on a host. A stack overflow leaves no stack to
call a handler on, so the program halts without it. Two tasks can panic at once. The first one's panic is
the program's, and the second waits for the end: status 134 is for a panic of the handler, or of a task
that the handler started.

### D4: it starts with nothing bound

It is called as `main` is: no capability is bound, so it binds what it writes to, and an expression that
needs memory outside a `with alloc` block is E301 (R1616). It may use a foreign library, whose handler is
its extern block.

### D5: a program without one

R324 says that the program binds one, so a `main` for `freestanding` whose manifest names none is an error.
That needs a change of the existing cases for `freestanding`, which name none, so it is a step of its own
(#4743).

## Consequences

- The compiler gives the function to the runtime before the first line of `main`. The interpreter, the
  machine and native code each call it where they would print the report.
- `yan test` runs a test with no such handler: a panic is a failed test there, as it is on every platform,
  also in a test that calls `main`.

## Spec changes

17.1 (R1617 to R1619), 19.1 (the field `abort`).
