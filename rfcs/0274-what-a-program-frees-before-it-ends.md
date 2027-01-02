# 0274: What a program frees before it ends

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: none; no program can tell

## Summary

When `main` returned, a program dropped each value it still held: it walked every list, map and record and
gave each block back to its heap, and then the system took the whole memory at once. This leaves the walk out.

## Decisions

### D1: the drops that go

Options:

- (a) None, as now.
- (b) Each drop with which `main` ends, whatever it does.
- (c) Of those, the ones that only free memory.

(b) is wrong: a `Drop` of the program's own writes a file or prints, and a program counts on it (5.3). When
the other values are freed cannot be told (R385), so for them (c) leaves the meaning of a program as it is.
C programs are often written so by hand. Rust runs each drop.

A value goes under (c) where nothing in it has its own `Drop` or is known outside the program: numbers, texts,
bytes, paths, and lists, maps, sets, heaps, deques, records, sums and tuples of such. A channel, an actor, a
file, a mutex or a closure drops as before.

- Decision: (c), 2027-01-02
- Row: none

### D2: who still sees them

Only a release build leaves the drops out. In one, the program asks its runtime as it ends, and frees
everything where someone looks at the heap afterwards:

- `--report-live` and `YAN_REPORT_LIVE`, with which the tests find a block that nothing frees;
- `--explore`, which runs the program again;
- a program that has bound its own handler of `alloc`, which is asked to free what it gave (5.5);
- a program without an operating system, whose host may enter it again.

The interpreter, the checked machine and a build that runs every contract (8.5) free everything, always.

- Decision: as above, 2027-01-02
- Row: none

## Measured

On the gate's tuning inputs, medians of 11 runs by turns on one shared host (Linux x86-64, 2027-01-02): the
graph program takes 78.7 ms where it took 82.7, the JSON program 73.5 where it took 74.6, and the query
program 79.6 where it took 81.3.
