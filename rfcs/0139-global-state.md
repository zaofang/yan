# 0139: Global state: no mutable globals, a top-level `Lazy`

- Status: accepted
- Research: #2206, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1323 to R1325; code E344

## Summary

A top-level `let` is a stage-0 constant (R444), and `static` exists only in an extern block (12). Yet R1100 exempts allocations "reachable from a `static`" from the leak report, `Once` and `Lazy` exist (6.3) with nowhere to put a process-wide one, and nothing says whether mutable globals are a non-goal. This RFC makes "no mutable globals" a stated non-goal with its own diagnostic, allows one kind of top-level value that is not a stage-0 constant, a `Lazy` with a pure initializer, and gives it a Yan Core form.

## Decisions

### D1: no mutable globals

Recommended: a top-level `let` never holds a value with interior mutability (6.3): one whose type reaches a `RawCell` other than through a top-level `Lazy` (D2), such as `Cell`, `Atomic`, `Mutex`, `RwLock` or `Once`, or a record holding one. Such a `let` is E344, in every surface. Recorded as a non-goal in 26.2. A mutable global would carry authority past the parameters that the capability law routes it through (7.1), and a write to it is a state change replay does not see.

Prior art: Rust allows `static` with `Mutex` and `LazyLock`, and a `static mut` only under `unsafe`; Go package variables and Swift globals are mutable. Each is a channel of ambient authority and of hidden coupling between tests. Haskell has no mutable top-level values except through `unsafePerformIO`, which is documented as unsafe. Alternative: allow a top-level `Mutex` under `uses nondet`; rejected, because every reader would need the effect and the value would still bypass capability passing.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1323; code E344

### D2: a top-level `Lazy`

Recommended: `let NAME: Lazy[T] = Lazy(f)` at top level (Yan Agent: `NAME: Lazy[T] = Lazy[T](f)`), where `f` names a function with no parameters, is the one top-level value that is not a stage-0 constant. `f` runs once, at the first `force()` from any task; another task that forces it meanwhile waits for the result. `f` is reachable from more than one task, so it may use no capability except `alloc` (R393, E714), and `T` is `Sync` (E344 otherwise). The value lives until `main` returns. Because `f` is pure, the value does not depend on which task forced it first, there is no initialization order to define, and replay needs nothing recorded.

Prior art: Rust `LazyLock` in a `static`; Swift's lazy, thread-safe globals (initialized with `dispatch_once` on first access); Go's package `init` order, which these avoid by having no order.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1324

### D3: the Yan Core form

Recommended: in Yan Core a top-level `Lazy` is the item `lazy Path: Type = Path`, where the first `Type` is `T` and the second `Path` names the initializer. A function reads it by calling the item, `Path()`, which returns a `let` view of the value; the view is valid for the whole run, so it may be kept anywhere a `let` view may. The item is part of the hashed text as a `const` is. Allocations reachable from a top-level `Lazy` are not leaks, and R1100 says so beside a `static`.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1325

## Spec changes

- 3.5: the `lazy` item in the Yan Core grammar (R1325).
- 6.3: top-level `Lazy` and E344 (R1323, R1324).
- 6.9: R1100 names a top-level `Lazy` beside a `static`.
- 15.2: the `constdef` comment names R1324.
- 25: E344.
- 26.2: no mutable globals.

## Implementation

Implemented in #2326 (D1 to D3). The elaborator turns a top-level `Lazy` of Yan Agent or Yan into the Yan Core `lazy` item and refuses any other top-level `let` whose type reaches a `RawCell`; `yan-check` checks the item and the Core `const`; the interpreter, native code and the checked machine run it. Both refusals ask one fold, the Freeze and Sync facts that Send and Sync use, through one function in `yan_core::auto_traits`. The decisions below were taken under the standing acceptance where the spec is silent.

### D4: the type of a read

A call `Path()` of a `lazy` item has the Yan Core type `View[T]`, and that view is of the whole value, not of a run of elements: where a `let` argument of type `T` is expected it is read as the `T`, and `copy` of it is an owned `T`. The conformance case for D3 spells the read so (`let v: View[List[i64]] = TABLE()` passed as `let v` to `std.list.len[i64]`), and Rust's `LazyLock<T>` derefs to `&T`, a shared borrow of the whole value. Only a binding of the call, or a binding of such a binding, is that view; the checker keeps the value type on the binding, so the slice reading of `View` is unchanged everywhere else.

### D5: the initializer takes no capability

The initializer of a top-level `Lazy` may use no capability but `alloc`, `nondet` included, because the read passes none and any task may be the first to force it (6.3). In Yan Core that is a function with no value parameters and no `cap` parameter but `alloc`, returning `T` and unable to fail; the refusal has a message of its own, since the message for a local `Once` or `Lazy` offers `uses nondet`. Swift's lazy globals and Rust's `LazyLock` likewise run an initializer that takes no arguments.

### D6: one block per item, the `Lazy` protocol

In native code each item has a block that the runtime allocates zeroed at the first request and keeps for the process (`yan_rt_lazy_slot`, by the item's index in the module): a state word and the value. A read runs the protocol of a `std.sync.lazy` cell: a compare-exchange claims the block, a release store publishes it and a read that finds it set acquires, as `std::sync::Once` and `dispatch_once` do. The atomic state keeps a function that reads an item off the worker pool, so the tasks that force an item are cooperative; an initializer suspends on nothing it may use, so a second reader never meets one running except inside that initializer, which is the deadlock of a local `Lazy`. The interpreter keeps one cell per item the same way.

### D7: what an item reaches is not a leak

At the return of `main` the checked machine excludes from the leak report every allocation reachable from an item's block: through each initialised word that is the base of a live allocation, and from a list or map handle to its storage. The scan is conservative, as a collector's root scan is: a word that equals a live allocation's address by chance hides that allocation from the report, and never reports a false leak. Native code has no layouts at run time, so its count of live blocks leaves out the item's block and the blocks its initializer took and had not freed when it returned, which native code brackets for the runtime. Nothing drops the value at exit, as Rust drops no `static` and Swift deinitializes no global, so a `Drop` with an effect never runs at the end of a run on one engine and not another.

### D8: Yan Agent and Yan read an item with `force()`

`NAME.force()` reads a top-level `Lazy` and copies the value out, as `force()` of a local one returns it. Any other use of the name, such as passing the `Lazy` to a function, is not supported yet and fails loud.
