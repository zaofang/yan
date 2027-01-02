# 0275: The pieces of a text, one by one

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: none; no program can tell

## Summary

`for line in text.splitlines()` built the list of all lines and then went over it, so a program that reads
50,000 lines held each of them twice. The loop now takes one line at a time (#5195).

## Decisions

### D1: where the list goes

Options:

- (a) `split` and `splitlines` give an iterator. It changes the type of a public function: `s.split()[0]`,
  `len(s.split())` and the unpacking of `a, b = s.split(",")` would each need a `list(..)` that Python
  programs do not have.
- (b) A second pair of functions that iterate, such as `s.lines()`. The usual spelling stays slow, and a
  reader has to know which of the two to write.
- (c) The list is not built where nothing but one loop or reduction reads it, as RFC 0259 has it for a
  comprehension.

Under (c) the compiler writes the call as the comprehension that it is, `[text.piece(a, b) for ..]`, and the
pass of RFC 0259 makes the loop that fills the list and the loop that reads it one. So its conditions hold
here too: a loop whose body writes the text goes over what the text held at the start, and builds the list.
A piece is made without an effect or a panic, so nothing a program does tells the two apart.

A separator that is not written in the call may be empty, which parts a text between its characters. The
list is built there.

- Decision: (c), 2027-01-02
- Row: none

### D2: what a piece is

A `str` of its own, as an element of the list was. Its block is free again before the next piece asks for
one, so the loop uses one block. A view of the text would save the copy of the bytes. In a copy of the
gate's JSON program in Rust, the copy of each line cannot be measured, and the list of lines took 5 percent.

- Decision: as above, 2027-01-02
- Row: none

## Measured

On the gate's tuning inputs, medians of 25 runs by turns on one shared host (Linux x86-64, 2027-01-02), with
RFC 0273 and RFC 0274 in the same build: the JSON program takes 68.8 ms where it took 76.0, and the same
program in Rust 72.5.
