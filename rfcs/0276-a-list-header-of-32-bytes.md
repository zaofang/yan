# 0276: A list header of 32 bytes

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: none; no program can tell

## Summary

A list owns a block with a header of 48 bytes and room for 48 bytes of elements behind it (RFC 0272 D3). The header
becomes 32 bytes, and the room 64, in the same block of 96. So fewer lists need a second block, every other list takes
16 bytes less, and a walk over many short lists waits for memory less often.

## Why

The graph program of the M2a gate visits 60,000 nodes in random order and reads the list of each. Samples of its walk
showed a third of the time at two loads: the number of elements of a list, and its first element where that lies in a
second block. Copies of the program in C, with each layout of a list written by hand, gave on the gate's tuning
input and on one with half as many nodes again (medians of 35 runs by turns, Linux x86-64, 2027-01-02):

| A list of handles | 60,000 nodes | 90,000 nodes |
|---|---:|---:|
| three words in the node, as in a `Vec` of Rust | 51.6 ms | 81.8 ms |
| 48 bytes and room for 6, as now | 56.5 | 90.0 |
| 32 bytes and room for 8 | 54.0 | 86.8 |
| 48 bytes and room for 10, blocks of 128 at the start of a cache line | 54.5 | 86.0 |
| 16 bytes and room for 6, blocks of 64 at the start of a cache line | 53.9 | 86.7 |

## Decisions

### D1: the size

Options: each row of the table.

The three words in the node stay open, for what RFC 0272 D3 says. Of the others three are equal within the noise. The
blocks of 128 bytes cost every short list a third more memory. A header of 16 bytes has no place for the capacity, the
size of an element and how its slots lie, which the runtime needs without being told.

- Decision: 32 bytes and room for 8 words, 2027-01-02
- Row: none

### D2: what goes where

The header had the address of the elements, their number, the capacity, the size of an element with the room behind the
header, how the slots of an element lie, and the `maxlen` of a `deque`. Each took eight bytes.

- The `maxlen` goes to a block of its own, with how the slots lie, for the few lists that have one. The address of that
  block is odd in the header, so that it is told from the address of a layout.
- The capacity takes four bytes. It counts words up to 2^31 of them, 16 GiB, and above that blocks of 512 KiB, to which
  the buffer is rounded up.
- The size of an element and the room share four bytes, 27 bits and 5. An element of 128 MiB or more stops the program
  with a message; no stack could hold one.

The address and the number stay first, where native code reads them. The header is aligned to eight bytes also where an
address has four (WebAssembly), since the elements behind it are words of eight.

- Decision: as above, 2027-01-02
- Row: none

## Measured

The programs of the gate, built by `yan` with this change and by `yan` of d92a0799, in random order with nothing else
running (Linux x86-64, 4 cores, 2027-01-02). Graph has 60,000 nodes in the tuning input, 83,000 in the check input
and 90,000 in the largest:

| Graph, median of 31 runs | before | now | |
|---|---:|---:|---:|
| tuning input | 71.4 ms | 67.0 ms | -6% |
| check input | 93.2 | 89.4 | -4% |
| 90,000 nodes | 105.1 | 100.7 | -4% |
| most memory, 90,000 nodes | 19.2 MB | 17.7 MB | -8% |

The other seven are within 1.1 percent of before in time, or within the noise of a program of 15 ms (lexer), and within
0.45 percent in instructions by callgrind: query 0.4 percent fewer, json 0.3 percent more.
