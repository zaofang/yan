# 0258: `RawCell` and `Uninit`

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1661 to R1663

## Summary

The spec names `RawCell[T]` (6.3) as the one way to write through a `let` borrow and `Uninit[T]` (3.5)
as memory without a value, and the toolchain refuses both (#4835). This gives each its functions, its
rules and its place in memory.

## Decisions

### D1: what `RawCell` offers

Three functions: the constructor, `as_ptr` by `let` and `into_inner` by `take`.

Options: (a) those three; (b) `get` and `set` besides, in `unsafe`; (c) a place `c.value`. Every read and
write through a shared borrow is an unsafe act on an address, which `Ptr` has already (`read`, `write`,
`take`, `offset`, `cast`, its checks under `--ub` and its codes). (b) and (c) would say the same acts a
second time, with rules of their own. Rust came to the same small set: `UnsafeCell` has `new`, `get`,
which returns a pointer, and `into_inner`, with `get_mut` for an exclusive borrow, which `as_ptr` serves
here. `as_ptr` itself is safe, as `List.as_ptr` is: it reads nothing.

Not Sync and not Freeze follow from 6.3 and 6.4, and a type's author claims Sync with `unsafe impl`
(R1606), as for a record with a `Ptr`.

- Decision: (a), 2027-01-01
- Row: R1661

### D2: where the value lies

Options: (a) in the bytes of the record that holds the cell, which then passes by address under `let`;
(b) in an allocation of its own, which the cell names.

`Atomic`, `Mutex`, `Once` and `Lazy` are (b) in every backend, and the observable rules of 6.3 hold in
both: no trivial copy, one address for every borrow, and no frozen bytes. (b) gives one more: the address
stays when the cell moves. With it the Cell retag of 6.6 has nothing to do, because no retag of a record
reaches the value's allocation, and the LLVM generator claims nothing read-only about it. (a) saves an
allocation and needs every backend to pass records with a cell by address; it can come later under the
same rows, since R1661 promises the address only until the cell moves. What a program
could see of the choice, the layout of a type that holds a cell, stays refused (E017), as for `Atomic`.

- Decision: (b), 2027-01-01
- Row: R1661

### D3: what `Uninit` offers

The constructor, `write` and `as_ptr` by `inout`, and `assume_init` by `take`.

Options for the read: (a) `assume_init` takes the memory and returns the value; (b) a read that leaves the
memory. After (b) the value would be owned twice, by the reader and by the memory. Options for the drop:
(a) never drop a value; (b) remember whether there is one. (b) is `Option[T]`, with its tag. Rust's
`MaybeUninit` is (a) in both, and so is this. `write` needs no `unsafe`: writing is always defined, and a
value it covers is leaked, which 6.7 does not count as undefined.

The checked machine holds the rule exactly: the allocation starts with no byte written, and a read that
meets such a byte is `ub(6)`, also when a write through `as_ptr` covered only a part.

- Decision: (a) and (a), 2027-01-01
- Row: R1662

### D4: a `Ptr` to an owned value

`as_ptr` of a cell, an `Uninit` or a list whose `T` has its own `Drop` or is `@linear`, a copy of the
pointer and `take` were E428, since a `Ptr[T]` counted as holding a `T` (#5147).

Options: (a) a `Ptr[T]` holds no `T`, as the arena reference `Ref[T]` does not; (b) keep the refusal. A
resource type inside a cell is what an `ffi` module needs a cell for, and under (b) its value cannot be
reached. A copy of a raw pointer duplicates no value in C or Rust either. What copies the value is `read`,
which stays E428 under (a) as the body of any function that copies it does.

- Decision: (a), 2027-01-01
- Row: R1663

## Spec changes

6.3 and 3.5, one paragraph each.
