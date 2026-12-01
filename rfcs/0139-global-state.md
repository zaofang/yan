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

Partly implemented: Yan Core parses, prints and hashes the `lazy` item (D3), and `yan check` reports it as E017 until it is checked and run. A top-level `let` that is not a literal is E017. The cases are listed in `tools/conform_xfail.toml` under #2326, which implements D1 to D3.
