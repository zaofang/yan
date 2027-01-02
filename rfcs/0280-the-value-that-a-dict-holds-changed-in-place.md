# 0280: The value that a dict holds, changed in place

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: R1715

## Summary

`d[k].append(x)` took the value out of the dict, as a copy, changed the copy and stored it back: grouping
`n` rows by a key cost up to `n` squared steps (#5176). Yan Core gains a place for the value that a dict holds,
`d[key k: K]`, and both surfaces use it for each `d[k]` that is changed or lent.

## Decisions

### D1: how Yan Core names the value

Options:

- (a) `d[k]`, as an element of a list.
- (b) Two library calls around the change, one that takes the value out of the dict and one that puts it back.
- (c) A `MutView` of the one value.
- (d) A place of its own, `d[key k: K]`.

(a) is what R1562 refuses, with a case: an index is an `i64`, and a reader of Yan Core that sees `m[i]` knows
that it costs one step and that `i` is a position. (b) leaves the dict without the value while the change
runs, and a failure or a panic between the two calls would show it so, or lose the value. (c) asks the
dict's blocks to be lists, which they aren't, and gives a name that could outlive the next insertion. In (d) the
parts after the key work as after any place (`d[key k: Str].hits`, `d[key a: Str][key b: Str]`, `xs[0][key k: Str]`),
and the rules on overlap, on moving out of a place and on views come with it.

`K` is written since Yan Core infers nothing (3): it is the type with which a missing key is shown (R1495).

- Decision: (d), 2027-01-02
- Row: R1715

### D2: what a place under a key does

- The value is a `Map[K, V]` or a `SortedMap[K, V]`, and the place has type `V`. Any other value, and a key that
  is no `K`, are E201.
- A key that the dict lacks panics with kind `bounds`, as `std.dict.index` does (R884), in a read and in a write.
  So a write never inserts, and no write moves an entry while a part of it is lent.
- Nothing moves out of it, as out of an element (E413).
- Two places under keys of one dict overlap, as two elements of a list do (4.3), unless D3 tells them apart.

### D3: two values of one dict in one call

`swap(&d[a], &d[b])` is legal where `a` and `b` differ (4.3), and the compiler checks it: `exclusive_check`
takes the type of the keys, `exclusive_check[K](let a, let b)`, and panics with kind `exclusivity` if the dict
finds one entry under both. That is equality, and for floats `total_cmp`, by which a sorted dict finds them: `==` would let two names for
the value under a NaN through.

Yan Core proves no two indices distinct, so what the check shows was lost, and a pair of lists out of one list
was refused (E402) though 4.3 allows it. The loan analysis now keeps what a passed check shows of its two
operands, up to the first statement that is no other check and reads no place: the two elements, or the two
values, don't overlap there. It keeps nothing of it in a view, which may live into the next pass of a loop,
where the same check tells others apart.

### D4: what changes for a program

- A change runs on the value in the dict. `d[k].append(x)` takes as long as one look-up and one append.
- `d[k].append(f(&d))` is E402, as `xs[i].append(f(&xs))` was. It dropped what `f` changed.
- `d[k].append(f(&k))` changes the value under the key that `k` was before the call, as it did, and for lists
  too, where it was E413.
- `q[0]["k"].append(1)` and `n["x"]["y"].append(1)` are legal (they were E017).

## Measured

A release build of a program that puts `n` numbers in the lists of a dict under 16 keys, callgrind
instructions and the best time of 3 runs, on one shared host (Linux x86-64, 2027-01-02). Before is main at
8c65cf5 with twelve open pull requests that touch none of this.

| `n` | before | after |
| --- | --- | --- |
| 5,000 | 10,247,907 | 1,296,111 |
| 10,000 | 23,881,565 | 1,948,903 |
| 20,000 | 117,874,195 | 3,369,250 |
| 400,000 | 3.75 s | 0.012 s |

## Spec changes

3.5 (the grammar, R1715 beside R1562, `exclusive_check`) and 4.3 (what a passed check shows).
