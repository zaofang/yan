# 0273: Bytes that keep the buffer of a string

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1700

## Summary

`s.bytes()` copies the text, since `s` lives on. A program that reads a file to look at its bytes then holds
the text twice, and the lexer of the M2a gate (RFC 0269) spends 4 percent of its time on the copy. This lets
the bytes take the buffer.

## Decisions

### D1: the function

Options:

- (a) Only the optimizer makes the move, where nothing reads the string after `s.bytes()`.
- (b) A function that takes the string, `s.into_bytes()`, as `into_inner` takes a `Mutex` and `into_sorted` a
  heap.
- (c) Both.

Under (a) a program cannot say that it wants no copy, and an innocent line that reads `s` later brings the
copy back with no word of it. Under (b) alone, each program that exists keeps its copy. (c) costs one
function, which the optimizer then uses too: `std.text.bytes(let s)` becomes `std.text.into_bytes(sink s)`
where the block that made `s` says its name nowhere else.

- Decision: (c), 2027-01-01
- Row: R1700

### D2: the way back

`decode_utf8` checks the bytes and can fail, so a function that takes them has to say what becomes of them
then. That is a question of its own, and no program of the gate asks it.

- Decision: not now, 2027-01-01

## Spec changes

17.3, row R1700.
