# 0088: Tree Borrows check under `--ub` (item 5)

- Status: accepted
- Research: code reading for #1661 (no study; the facts are cited below)
- Rows: numbered with the cases of the first slice (CASE WITH ROW), as the final commit after merging main

## Summary

Spec 6.7 item 5 is "a Tree Borrows aliasing violation" and 6.6 says where retags happen: function
entry for `inout` and by-address `let`, and creation of a `View` or `MutView`. The checked machine
(`yan-machine`) has no aliasing state, and today it could not use any: `yan-mir` passes `inout` as
extra results and `let` by value (`lib.rs` header), `View` and `MutView` have no lowering, and a
`Ptr` is two words (address, allocation it derives from; `lower/ptr.rs`) whose only sources are
`Ptr.of` and `as_ptr`, neither a retag. So no MIR program can reach item 5, and no case can fail
under it. This RFC adds the checker so that it is complete when the retag sites appear, and
names the one site that exists now. Stage claimed: working, then right.

## Decisions

### D1: a codeless `Inst::Retag`, the tag in the pointer's second word

`yan-mir` gets two codeless instructions (like `Inst::Move` and `Inst::Arm`), emitted at the 6.6
sites only. `Inst::Retag { ptr, prov: Local, bytes, kind, protected }` with
`RetagKind = Unique | Frozen | Cell` rewrites the local `prov` with the new tag (a backend keeps
the old value, which it ignores). `Inst::Access { ptr, prov, bytes, write }` judges the loads or
stores that follow through the tag in `prov`: `Load` and `Store` carry only an address, so they
cannot name a tag, and an access that no `Access` precedes is an access through the allocation's
root. The `Ptr` provenance word becomes
allocation id and tag packed (`alloc << 32 | tag`; 0 stays none), so a derived `Ptr` inherits its
place's tag with no work, as 6.6 requires, and `Ptr` equality still compares addresses.

Alternatives weighed:

- *Shadow table keyed by address.* Two pointers to one address with different tags are
  indistinguishable. Rejected: wrong for exactly the case being checked.
- *Tag in the high bits of the address word.* Every address use must strip it, in all backends.
  Rejected: native code would see the tag.
- *Provenance word (this proposal).* The slot exists, native code already ignores it, and
  derivation is a copy. Recommended.

- Decision: (lead)
- Row: numbered in the first slice

### D2: a tree per allocation, tag GC at function exit

`Memory` keeps, per allocation, a tree of tags with per-byte-range permission state (Reserved,
Active, Frozen, Cell, Disabled) and the foreign and child access rules of Tree Borrows. A read
or write through `Memory::read` and `write` with a pointer's tag is an access; a violation is
`Stop::Ub(5, ...)` naming the tag's retag site. Protectors end at function exit. Tag GC runs
there too: a tag with no live pointer word (frame locals, memory words holding a `Ptr`) and no
live child is removed and its parent absorbs it, which bounds the tree by live borrows.

The collector's roots are the current frame's locals, each calling frame's locals and arguments,
and every initialised word of memory, matched conservatively against live tags; it runs at a
retag and at a return once the trees pass a threshold that doubles with what survives.

Alternative: never collect. Rejected: a loop that calls a function with an `inout` argument one
million times builds a million-node tree.

- Decision: (lead)
- Row: numbered in the first slice

### D3: the first slice emits the one retag site that exists, and no more

Slice 1 is the machine (tree, access check, GC) and the two MIR instructions. A provenance
word of 0 is the allocation's root, so `Ptr.of` and `as_ptr` need no retag. No violation is
reachable from lowered programs, so the slice carries unit tests and hand-built MIR tests in
`yan-machine` and no conformance case. Each later
site (by-address `let` and `inout` when native passes them by address, `View`, `MutView`) adds
its retag and its `conformance/ub/` case in its own PR, CASE WITH ROW. The alternative of
implementing views first is not this RFC's to decide.

Alternative: add an `unsafe` retag intrinsic so a case can fail today. Rejected: it adds
surface to the spec for a checker-only need (6.6 says there is no retag on `Ptr` operations).

- Decision: (lead)
- Row: numbered in the first slice

## Spec changes

Known simplification: a protected `Reserved` word has no "conflicted" bit, so some protected-write
sequences real Tree Borrows flags go unreported; nothing it accepts is reported.

6.6: the tag representation is not spec; 6.9 lists item 5 as checked once the first view site
lands, and says which sites are covered, so the report does not claim more than the machine
checks. No change to 6.7.

## Amendments

- 2026-12-30, D1's provenance word (#1524), decided under the lead's standing acceptance (#2437). The machine keeps a pointer's provenance itself: beside the address in a value, and with each of the pointer's 8 bytes in memory. `Ptr` is one word in MIR, `Inst::Ptr` says how each pointer derives from another, `Inst::Retag` retags the pointer in a local, and a load or store through a pointer is judged by its tag, so `Inst::Access` is gone. D1's word cost 8 bytes in memory that C does not have, so a list of pointers, a `@layout` record holding one and `size_of[Ptr[T]]` disagreed with 5.2 and 12.4 and were refused. D1 rejected a shadow table by address, because two pointers to one address have different tags; this is no such table, since the provenance goes with the pointer's own bytes, as Miri keeps it. Alternatives: (a) keep the word and refuse those programs; (b) keep the word in locals and drop it in memory, which loses the provenance that 6.6 says a byte copy preserves. The word was always 0 in lowered programs, so `--ub` could not judge item 2 for a pointer into another live allocation or with no provenance; it does now.
- Known limits of the same date: an integer's bytes read as a `Ptr` are a pointer of unknown provenance, which the machine does not judge, where 6.6 says it has none; so is a pointer that the runtime copied as a word, such as a map's value.
- 2026-12-30, D3's view sites (#1661). `View` and `MutView` of a list retag its elements where they are made, in a program that takes a pointer into a list; a slice of a view inherits the tag, so a write between two slices of one view goes unreported. The tag travels with the list block's address, and the element addresses that `ListAt` gives carry it. Function-entry retags wait until native code passes `inout` and `let` by address: today it passes values and handles, and there is no address to tag. The collector counts a tree's bytes, not its tags, because each tag keeps a permission for every byte of the allocation.
