# 0246: What holds a pointer stays in its task, unless its author claims it

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #4792, the spec's own rows on
  pointers, arenas and unsafe traits, and what Rust, Swift and C++ do.
- Rows: R1605 (D1), R1606 (D2, D3), with their conformance cases in the same PR (case with row, #1025).

## Summary

6.4 says that a `Ptr` is neither Send nor Sync, and 5.5 (R1287) that a type holding one is neither
until it writes `unsafe impl Send` or `unsafe impl Sync`. The compiler took a pointer for both, so
two `par` branches could write through one with no error, and it ignored the claims. This RFC says
which other std types are pointers in this sense, and which instances of a type a claim covers.

## Evidence

- **What main does (#4792, 31c8de34).** Two branches of one `par` call `bump(p)`, which writes
  through the `Ptr[int]` they share, and `yan check` accepts it. The `unsafe` block in `bump` says
  that the target is live, and nothing says that no other task writes it.
- **It needs no `unsafe` at all.** `Ref.set` takes the reference by `let` and writes the target
  (R1002). Two branches that call `r.set(2)` and `r.set(3)` on one `Ref` pass `yan check`, so safe
  code has a data race, which 6.5 rules out.
- **An `Arena` was both.** R1287 makes it Send and not Sync. Two branches could allocate in one.
- **How much code it touches.** Of the 3,537 programs under `conformance/`, `examples/` and
  `selfhost/`, four change, all in `conformance/ub/`. They share a `Ptr` between tasks to show the
  machine a race, or an order that rules one out, and now claim `Sync` for the record that holds it.
- **Prior art.** In Rust `*const T`, `*mut T` and `NonNull<T>` are neither, an `unsafe impl<T: Send>
  Send for C<T> {}` holds where its bounds do, and it claims one trait and not the other (the
  Rustonomicon, "Send and Sync"). Swift 5.6 took `Sendable` away from
  `UnsafePointer` and its relatives (SE-0331), and a type that holds one says `@unchecked Sendable`,
  with a `where` clause for its parameters. C++ has no such check, and its Core Guidelines (CP.2, CP.3) ask for it by review.

## Decisions

### D1: an `Owned` and a `Ref` are neither Send nor Sync

Options for `Owned[T, f]`: (1) both when `T` is; (2) Send and not Sync; (3) neither.

An `Owned` is a pointer that C allocated (12.4), and `raw()` gives it out by `let`. Whether the
library lets another thread use the object, or free it, is in the library's manual and not in the
type. A `@thread_affine` library (R1267) refuses it, and others lock. Options 1 and 2 answer for the
library. Option 3 is chosen: the binding's author writes the claim, beside the declaration it
rests on.

Options for `Ref[T]`: (1) not Sync, and Send when `T` is; (2) neither; (3) make `set` take the
reference `inout`.

Option 3 changes R1002 and every program that writes through a `Ref`, and a `Ref` copies, so two
copies would still write one target. For the same reason option 1 is not enough: a branch that
takes a copy and one that keeps the other race. Option 2 is chosen. A `Ref` cannot leave its arena
(E414), so the only place this shows is a `par` that uses one from outside.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1605

### D2: a claim covers the instances its bounds hold for, and one trait

Options: (1) a claim for `C[T]` covers every instance; (2) it covers the instances that its for-type
matches and whose arguments meet its bounds, as any generic impl does (10.2); (3) a claim is allowed
only on a type without parameters.

Under option 1 `unsafe impl[T: Send] Send for C[T]` would send a `C[Rc[int]]`, though its author
wrote the bound to refuse that. Option 3 leaves out every collection over a pointer. Option 2 is
chosen. A claim of Send says nothing of Sync, nor the other way round: a type may move to a task and
still not be shared, as a `Cell` is. What no claim covers is computed from the type's parts (R1040).

An `unsafe impl` belongs in an ffi module (R1288), and a module that uses the type reads the claim
with it.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1606

### D3: a claim asks `Send`, `Sync` and what the type asks

`unsafe impl[T: Plain] Sync for C[T]` names a trait that the computation of R1040 knows nothing of,
so a claim that ignores the bound shares a `C[No]` whose `No` is not `Plain`. Options: (1) resolve
every bound where a claim is read; (2) allow the bounds that are `Send`, `Sync` or on the parameter
in the type's own declaration, and refuse the others at the impl.

Option 1 makes the auto traits depend on every impl of the program. A type is then sent or not by
what its module can see, and Yan Core cannot answer for a std trait at all, since a derive leaves no
impl there (R1373). Option 2 is chosen. A type that needs `Plain` says so in its declaration, where
E221 holds each use of the type to it, and the claim may repeat it. Option 1 can still come later:
it accepts more, and breaks no program that option 2 takes. The code is E924.

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1606

## Open

- A claim is trusted. `yan audit` lists it (6.4), and `run --ub` still reports a race it hides.

## Spec changes

6.4 (D1 to D3); 10.2 (D2); 25 (E924).
