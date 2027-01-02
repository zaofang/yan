# 0272: Fewer steps to a pool's values and to a short list

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1699

## Summary

The graph program of the M2a gate (RFC 0269) reads, for each edge, the value of a handle and a short list in
it. In Yan each of the two took one step more than it has to, and a step can miss the cache:

- a `Pool` went from the handle to a slot, and from the slot to a list of the values;
- a list was a header and, apart from it, its elements.

This puts a pool's values in its slots, for which it adds a place inside an `Option`, and the elements of a
short list behind its header. Both hold for every program.

## Decisions

### D1: a place for the value of an `Option`

Options:

- (a) A wrapper with a place inside, for std alone, such as a slot of raw memory and a flag. Its `Drop` and
  its copy would be unsafe code that each user of it gets right again.
- (b) A `match` arm that binds a place, in the whole language. A place would then end where the arm ends,
  which 4.3 has no rule for, and the `yield` of a subscript would have to stand in the arm.
- (c) In Yan Core, `o.value` of an `Option[T]` is the place of its value. It panics where the option is
  `None`.

(c) is what a `MutexGuard` has (R1035), and the checks of moves and borrows follow it like a field. Its panic
makes it safe without a proof, and where the program has just looked, the optimizer removes the second look.

Nothing moves out of this place, since an option without its value would be neither `Some` nor `None`: that
is E413. It can be read, copied, lent and written.

Yan and Yan Agent have `match` and `else` for an option and get no second way to reach into one. Only std
writes `o.value` there, for the places that its subscripts yield.

- Decision: (c), 2027-01-01
- Row: R1699

### D2: a `Pool` keeps each value in its slot

Options: (a) as now, the values in one list and a slot with the position of each; (b) a slot with its value
or none.

(b) finds a value in one step. Its cost is the room of an empty slot, which has the size of a full one, and
that a walk over all values passes the empty ones. A program that needs neither has `DensePool`, which stays
as it is. `slotmap` of Rust makes the same split between `SlotMap` and `DenseSlotMap`.

What a program sees stays the same: the order of the handles, when a handle goes stale, and that a slot at
its last generation holds no value again (RFC 0263 D2 to D4).

- Decision: (b), 2027-01-01. It replaces D1 of RFC 0263 for `Pool`.
- Row: none; no program can tell.

### D3: a short list lies in one block

A list owns a block with its header (the address of the elements, their number and the room for them), and
the elements lay in a second block. Every list that is not empty cost two allocations and two cache lines.

Options:

- (a) As now.
- (b) The header in the place that holds the list, as a `Vec` of Rust has it. It saves the most and changes
  what a list is everywhere: three words in each record, in each argument and in the C header of a library.
- (c) Room for 48 bytes of elements behind the header. A list that outgrows it moves its elements to a block
  of their own, as before.

(c) keeps the address of the header and the address in it, so that no code that reads a list changes. A list
that starts empty has this room from the start, in a block of 96 bytes, a size that the allocator keeps
ready; before, the header took 48 and the first element a second block of 32 or more. A list whose elements
the program names has room for just those, up to 208 bytes. The cost is at a list that stays empty: it takes 96
bytes where it took 48.

(b) stays open. In copies of the graph program in Rust, it was worth 6 percent there over (c).

- Decision: (c), 2027-01-01
- Row: none; no program can tell.

## Measured

Time of the graph program on the tuning input of the gate, 60,000 nodes and 300,000 edges, in milliseconds, of 41 runs
in a random order on one host (Linux x86-64, 4 cores, shared, 2027-01-02):

| | fastest | median |
|---|---|---|
| before (827a5816) | 76.5 | 79.7 |
| D2 and D3 | 62.6 | 67.9 |
| Rust | 55.0 | 58.9 |
| C | 48.6 | 51.0 |

D3 alone took the median from 79.2 to 77.6 in an earlier run; the rest is D2.

## Spec changes

4.4, row R1699.
