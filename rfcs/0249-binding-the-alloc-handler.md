# 0249: Binding a handler of `alloc`

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what C++, Rust, Zig and Odin do, the rules of 5.5
  and 6.7, and `yan-rt` as it stands.
- Rows: R1612 to R1615

## Summary

RFC 0150 makes `Allocator` the interface of the `alloc` capability and says that `Global` forwards to
the bound handler. It does not say what happens to a block that outlives the binding, who may free it
from another task, or which allocations a handler sees. As written, this is a use after free in code
that has no `unsafe`:

```
make() -> List[int] =
  with alloc = Slot(base: buffer, cap: 4096)
    return [1, 2, 3]          -- the block is the handler's
use() =
  let xs = make()             -- the handler is gone
  io.print("\(xs[0])")        -- and `xs` is freed into another heap
```

## Evidence

- **C++ `std::pmr`:** a container keeps the `memory_resource` it was made with and frees through it. The
  resource must outlive the container; nothing checks it.
- **Odin:** `context.allocator` is bound for a dynamic extent, as `with alloc` is. A dynamic array keeps
  the allocator that made it, and frees through that one.
- **Rust:** `#[global_allocator]` is one static for the program, so the question does not arise; a
  collection over another allocator owns it (`Vec<T, A>`), and `A` may be an `Arc`.
- **Zig:** no implicit allocator. The caller passes the same one to `deinit`, and the debug allocator
  reports a wrong one.
- **`yan-rt`:** a program that binds no handler must pay nothing. Its blocks have no word to spare for
  an owner, and most are made by Rust collections, which give the size and the alignment back at the
  free. So the owner of a block can be kept beside the heap, and only while some handler has blocks.

## Decisions

### D1: a block goes back to the handler that made it

1. A block belongs to the handler that made it. It grows and is freed through that one, whatever is
   bound then (recommended). This is what C++ and Odin do.
2. A value made under a binding may not leave it, as one over an arena may not (E414). It is checked
   with no cost at run time, but every value made in the extent becomes second-class, results too, so
   a function could not run its work under a limit and return the answer.
3. Only `main` may bind `alloc`, once. It is safe and simple, and it rules out a limit on a part of a
   program, which `Limited` (5.5) exists for.

### D2: a handler lives while it has blocks

1. `with alloc = h` moves `h` into a shared cell. The cell is dropped, and `h` with it, when the extent
   has ended and the last block has gone back (recommended).
2. `h` ends with the extent, and a block that is left is a panic. It is a run-time error for an
   ordinary `return xs`.

### D3: a handler of `alloc` is Send and Sync

A block may be freed in any task, and `Global` is Send and Sync (R1287), so the handler behind it must
be too. `with alloc = h` calls a std function with the bounds `Allocator + Send + Sync`, so a handler
that lacks one is E221 (10.2) at the handler, and one that holds a `Ptr` says that it may be shared with
`unsafe impl Send` and `unsafe impl Sync`, as R1606 has it. In Yan Core the
handler is what that function returns, one function value for every operation, so that the runtime needs
no impl to call.

A Yan Core program can write such a function itself, and nothing in its type says that its blocks are
good or that another task may call it. The runtime writes the next text or list where it says.

1. In Yan Core the binding is an unsafe operation, E903 outside `unsafe` (recommended). Its contract is
   that of an `unsafe impl Allocator` (R1284) of a type that is Send and Sync. The surfaces' `with` becomes
   the binding in an `unsafe` block of its own, which the bounds of the std function justify. That block
   must not cover the body, or an unsafe operation of the program's there would go unreported, so an
   `unsafe` block with nothing but the binding in it is for the binding alone.
2. A type for the handler that only an unsafe operation of std makes. It would be one more built-in type
   in every backend, for the same promise.
3. Accept only the result of the std function. A Yan Core module holds the std functions it uses as items
   of its own, so it could hold another function of that name.

The operations of a handler run with the handler that was bound outside, so an allocator can use a collection of its
own, and `Global` in it is the outer one.

### D4: what a handler serves

1. Every allocation of Yan values in the extent, in the same task and in those it starts (recommended).
   What an operation of another capability needs for itself, such as the buffer of `print`, is the
   host's and comes from the process's heap.
2. Everything the process allocates there. The first `print` would then fail under a full handler.

An actor belongs to the block that starts it, so its handler calls, messages and restarts run with the
handler bound there. A `Lazy` item's value lives for the whole run and its initializer never runs under
the bindings of the task that touched it (R393), so it is the process's.

How many requests a value makes stays unobservable (R385), so a handler that counts sees numbers that
may change with the compiler.

### D5: exhaustion

An allocation with no memory left panics with kind `alloc`, whose text is "out of memory", on every
backend and with the process's heap as with a handler. RFC 0150 says that it aborts the process, and a
panic does (8.3); this gives it a kind and the same exit code everywhere. No allocator of the runtime may
unwind, so in native code an arm of a `par` that has no memory left ends the program there, as one that
has no stack left does (RFC 0210), and what other arms wrote is not shown. `try_append`, `try_insert` and `try_reserve` of a list fail
`OutOfMemory` and leave it as it was: they ask for the room first. The siblings of the other operations
stay rows of 5.5 with no implementation (#4811).

A freestanding program has no heap of its own (R1598). What it takes to serve one from a handler alone
stays on #4742.

## Consequences

- The runtime keeps the owner of each block in a table beside the heap, used only once a handler has been
  bound. From then on, every allocation and free takes its lock. An owner in the block's header would be
  faster for such a program and would cost every other one a word a block.
- `--ub` asks the handler for a block for each one the machine makes, so the contracts of R1284 hold for
  the requests that the compiler sends too. It found that the default `remap` read bytes that were never
  written; it copies them as they are now.

## Spec changes

5.5 (R1612 to R1615, and R1286 panics where it aborted), 8.3 (the kind `alloc`).
