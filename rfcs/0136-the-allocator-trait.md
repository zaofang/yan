# 0136: The Allocator trait

- Status: accepted
- Research: #2210, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`); RFC 0083 (`size_of`, `align_of`)
- Rows: R1264 to R1270; code E920; implementation #2324

## Summary

Section 5.5 gives every `alloc` collection a parameter `A: Allocator = Global` and section 7.1 gives the `alloc` capability the operations `alloc`, `realloc` and `free`, but nothing says what an `Allocator` is: its methods, how size and alignment are passed, what a zero-size request does, whether a reallocation may move, what fails, which handles cross tasks, or what a wrong implementation does. The code has no `Allocator` at all (main `63988c7`, 2026-11-30). This RFC fixes the trait on the Zig model, makes it the interface of the `alloc` capability so one interface describes allocation, and states the contracts the `--ub` checker enforces.

## Prior art

- Zig `std.mem.Allocator`: a vtable of `alloc`, `resize` (in place only, returns bool), `remap` (may move, returns null on failure) and `free`, each taking length and alignment separately; the public wrappers handle zero length and the vtable never sees it. Allocators are passed explicitly as values.
- Rust: `GlobalAlloc` (`unsafe trait`, `alloc(Layout)`, `dealloc`, `realloc`) and the unstable `Allocator` (`allocate`, `deallocate`, `grow`, `shrink`, returning `AllocError`); `Vec` calls `handle_alloc_error`, which aborts, and `try_reserve` reports the error instead.
- C++ `std::pmr::memory_resource`: `do_allocate(bytes, alignment)`, `do_deallocate(p, bytes, alignment)`, sized deallocation.
- C11 `aligned_alloc` and `free_sized`/`free_aligned_sized` (C23): sized and aligned frees.

All four pass the size and alignment of the block to the free; Zig and C++ pass them as two values rather than a record.

## Decisions

### D1: the trait

Recommended: `core.mem.Allocator` is an unsafe trait with four methods:

```
unsafe trait Allocator
  alloc(self, size: int, align: int) -> Ptr[u8] fail OutOfMemory
  unsafe resize(self, block: Ptr[u8], size: int, align: int, new_size: int) -> bool = false
  unsafe remap(self, block: Ptr[u8], size: int, align: int, new_size: int) -> Ptr[u8] fail OutOfMemory
  unsafe free(self, block: Ptr[u8], size: int, align: int)
```

`self` is taken by `let`: an allocator is a shared handle, and one with state keeps it in a `RawCell` or an atomic, as `Arena` does (R441). `resize` grows or shrinks in place and never moves; its default refuses. `remap` may move; its default tries `resize`, then allocates, copies `min(size, new_size)` bytes and frees. An implementation therefore needs only `alloc` and `free`.

Size and alignment are two `int` arguments, the values `size_of` and `align_of` give (RFC 0083 D3, R1232), not a record. `std.meta.Layout` carries field offsets, which an allocation does not need and which would make a request allocate; a second size-and-alignment record would be a second representation of a pair every call already has (practice 12). Zig and C++ pass the pair the same way.

Implementing `Allocator` is `unsafe impl` (L6), legal only in std and `ffi` modules (E901) and listed by `yan audit`, because a wrong implementation breaks memory safety of every safe container over it (D2). Using an allocator, as the `A` of a collection or through `arena.allocator()`, is ordinary code at L4. Yan Agent has no `Allocator`: its collections take `Global` and the parameter is not written.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1264

### D2: contracts, and a wrong implementation is UB

Recommended: each method states its caller's obligations as `pre` lines, and the implementation's obligations are the trait's contract.

The caller: `size > 0` and `new_size > 0`; `align` is a power of two; `size` rounded up to `align` is at most the largest signed value of the target's address width. For `resize`, `remap` and `free`, `block` is a live block this allocator returned (from `alloc`, a successful `resize` or a successful `remap`), and `size` and `align` are its current size and the alignment it was allocated with. Breaking a `pre` is UB item 16 (R1014).

The implementation: `alloc` and a successful `remap` return a block of at least the requested size, aligned to `align`, inside one live allocation's provenance, disjoint from every other live block of the same allocator, with contents `Uninit` beyond what `remap` preserved. `resize` returning true leaves the block at the same address with `new_size` bytes and its first `min(size, new_size)` bytes unchanged; returning false changes nothing. A successful `remap` preserves the first `min(size, new_size)` bytes, and the old block is dead unless the result is the same address; a failed `remap` leaves the old block live and unchanged. Breaking this is a new UB item 17, which the 6.7 preamble already admits ("a wrong `unsafe impl`").

`yan test --ub` records the live blocks of each allocator value and reports item 17 at the return of a block that is misaligned, outside a live allocation, or overlapping another live block of the same allocator, and item 16 at a `resize`, `remap` or `free` of a block the allocator does not hold live with that size and alignment.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1265

### D3: zero size

Recommended: an allocator never sees a zero-size request (D2's `pre`). Callers go through three `core.mem` functions, which collections and `Rc` use:

- `allocate[A: Allocator](a: A, size: int, align: int) -> Ptr[u8] fail OutOfMemory`: for `size == 0`, `Ptr.dangling(align)` without calling `a`.
- `reallocate[A: Allocator](a: A, block: Ptr[u8], size: int, align: int, new_size: int) -> Ptr[u8] fail OutOfMemory` (unsafe): from or to zero it is `allocate` or `deallocate`; otherwise `a.remap`.
- `deallocate[A: Allocator](a: A, block: Ptr[u8], size: int, align: int)` (unsafe): nothing for `size == 0`.

`Ptr.dangling(align)` is non-null and aligned to `align` and has no provenance: an access of zero bytes at it is defined, any other access is item 2. This is Zig's split between the allocator interface and its callers, and Rust's `NonNull::dangling`; it keeps zero-size types free of allocator calls (R385 already lets the optimizer remove them).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1266

### D4: the `alloc` capability is an Allocator, and exhaustion fails

Recommended: the interface of the `alloc` capability (7.1) is `Allocator`, so its operations are `alloc`, `resize`, `remap` and `free`; `realloc` is retired. `Global` is a zero-size `Allocator` that forwards each method to the bound `alloc` handler. `OutOfMemory` is the only failure. A handler reports exhaustion as `fail OutOfMemory`; the abort on exhaustion belongs to the infallible container operations (`append`, `insert`, `extend`, `reserve`, `with_capacity`, `read_all`, `read_to_str`), whose `try_` siblings return the failure instead.

5.5 says today that the default handler aborts. That leaves the `try_` siblings nothing to report, since the abort happens below them. Rust has the same layering (`Global` returns `AllocError`, `Vec` aborts through `handle_alloc_error`, `try_reserve` does not). Options weighed: a second capability interface beside `Allocator` (two interfaces for one thing, practice 12), or keeping the abort in the handler (the `try_` API could not be implemented).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1267

### D5: which allocators cross tasks

Recommended: an allocator type is Send and Sync by the one structural computation of R1040, like any type. A collection `C[T, A]` is Send iff `T` and `A` are, and Sync iff they are. `Global` is Send and Sync. An allocator that holds a `Ptr` is neither until it states `unsafe impl Send` (its blocks may be freed from another task) or `unsafe impl Sync` (its methods may run at once), at L6 and listed by `yan audit`. `Arena` is Send and not Sync.

No new rule is needed for this beyond naming the allocator in the fold, which is what keeps a `List[T, Arena]` from crossing a `par` boundary while the arena is borrowed by another branch (E415, E417).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1268

### D6: unsafe traits

Recommended: `unsafe trait` declares a trait whose impls assert a contract the compiler cannot check. An impl of an unsafe trait MUST be written `unsafe impl`, and `unsafe impl` of a trait not declared `unsafe` is refused; both mismatches are E920. `Allocator`, `Send` and `Sync` are unsafe traits. Declaring an unsafe trait is legal only in std and `ffi` modules (E901), as `unsafe fn` is (R1011).

Rust has the same pair of errors (E0199, E0200). Without the marker, `impl Allocator for T` would read as safe code that nothing audits.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1269

### D7: unsafe methods in a trait

Recommended: D1 needs `resize`, `remap` and `free` to be unsafe to call, since a wrong block breaks memory safety, while R1010 says a trait signature and an impl method are never `unsafe`. Amend R1010: a trait signature may be `unsafe`, and an impl's definition of it is `unsafe` exactly when the signature is (E298 otherwise). A call of an unsafe method is an unsafe operation (E903), and its `pre` lines are checked under `--ub` as any `unsafe fn`'s (R1014). A method an impl adds beside the trait's and a generator are still never `unsafe`, and an unsafe method is not a value (E912).

Rust allows `unsafe fn` in a trait with the same matching rule. Options weighed: the three methods safe to call, with the contract only in prose (a safe call could then cause UB, which 6.7 rules out); or the three as free `unsafe fn`s in `core.mem` over hidden trait methods (the trait methods stay callable by anyone who names them).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1270

## Spec changes

- 5.5: D1 to D5, replacing the sentence that the default handler aborts.
- 6.7: item 17 (D2); 6.9: what `--ub` checks of an allocator (D2).
- 7.1: the `alloc` row's interface and operations (D4).
- 10.2: unsafe traits (D6); 25: E920.
- 3 and 15.2: unsafe methods in a trait (D7).

## Implementation

Nothing exists today: no `Allocator`, no `unsafe trait`, `unsafe impl` is E017 in Yan (`yan-yn/src/lower.rs`), collections take no allocator parameter, and the `--ub` machine knows only the runtime heap. The cases are listed in `tools/conform_xfail.toml` under #2324, which implements this RFC, until it lands.
