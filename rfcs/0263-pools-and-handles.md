# 0263: Pools and handles

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1671, R1672

## Summary

5.6 names `Pool[T, Tag]`, `DensePool[T]` and `Handle[T]` and says how a handle goes stale. It gives no
operations (#4836). This does, and settles two rules that the types need: what a subscript and a contract
may name when another module uses them.

## Decisions

### D1: how the values lie

Options: (a) a list of slots, each with its value or none; (b) the values in one list without holes, and a
list of slots that say where each is; (c) (a) for `Pool` and (b) for `DensePool`.

(a) saves one index per access and keeps a value where it is. (b) reads only values when it goes through
all of them, and its memory has one `Option` less for each. The Rust crates `slotmap` and
`generational-arena` offer both, the first as `SlotMap` and `DenseSlotMap`.

A subscript of Yan cannot yield what is inside an `Option` (E423), since no place is there before a match
has looked, so under (a) `at` could not give the value as a place. That decides for (b) in both types. What
tells them apart is what a program sees: the order, which a `DensePool` gives up for a view of its values,
and a `Pool` keeps. Neither promises an address, so `Pool` can take (a) later without a change to a program.

- Decision: (b) for both, 2027-01-01. RFC 0272 gives (a) to `Pool`, now that there is such a place.
- Row: R1671

### D2: what the argument of a handle is

5.6 writes `Handle[T]` beside `Pool[T, Tag]`. Options: (a) both pools give a `Handle[T]`, and the tag is only
in the type of the pool; (b) a `Pool[T, Tag]` gives a `Handle[Tag]`, and a `DensePool[T]` a `Handle[T]`.

Under (a) the handles of two pools of the same values have one type, and a mix-up is a wrong value or a
panic at run time. Under (b) it is E201. The tag is there for that.

- Decision: (b), 2027-01-01
- Row: R1671

### D3: a slot at its last generation

5.6 says that the slot retires. It is emptied 4,294,967,296 times before that and costs 8 bytes from then
on. A wrap would give out a handle twice, which is what the generation exists to prevent.

The test for it runs the source of the pool with a last generation of 1, since no program reaches the real
one in a test's time.

- Decision: as 5.6 has it, 2027-01-01
- Row: R1671

### D4: reading through a stale handle

5.6 gives `get`, which returns `None`. It copies the value, which is wrong for a large one and no help to
change one. Options: (a) `get`, and a function that takes a closure for the rest; (b) `get`, and a place
`p.at(h)` that panics on a stale handle.

A list has the same pair: `xs.get(i)` and `xs[i]`. (b) needs no closure, and its condition stands in the
header as `pre self.has(h)`, which #5151 makes a check at each use. `p[h]` would be shorter still and waits
for `impl Index` of a generic type (#2273). It can come beside `at`.

- Decision: (b), 2027-01-01
- Row: R1671

### D5: copies of a handle

A handle owns nothing, but it is a record, and whether a record without an owner is copied without
`.copy()` is open (#2160). It follows what that decides. Until then a program writes `h.copy()`, as the
compiler suggests.

- Decision: no rule of its own, 2027-01-01
- Row: R1671

### D6: what code that runs in another module may name

`at` reads the private fields of the pool and stands in the code of the module that uses it. The compiler
took it for code of that module and refused the fields (E290). The same happened to a `pre` or `post` that
calls a function and so becomes a function of its own (#5156).

Who may name a field depends on who wrote the code (18.1), and not on where it runs: an inlined function
has the same rule.

- Decision: both name what the module that declares them names, 2027-01-01
- Row: R1672

## Spec changes

4.4, 5.6 and 8.5, rows R1671 and R1672.
