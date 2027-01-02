# 0278: The items of a `par for` on the pool

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: R1706

## Summary

A collecting `par for` is a call of `std.sched.par_map` (R1574), which ran its items one after the other in native
programs (#1632 item 2). Now it hands them to the workers in 16 parts, as the arms of a plain `par`. So everything RFC
0086 says of arms holds for items: the result, the output and the exit do not depend on the number of workers.

## Decisions

### D1: how items become arms

Options:

1. `par_map` in `std` is a plain `par` of 16 arms, each a loop over its part of the list (recommended).
2. A new runtime operation that runs one piece of code for each of `n` items, which workers claim one by one.
3. Two arms, each half of the list, and so on down.

The pool's rules for a failure, for output and for what a stopped arm leaves (RFC 0086 D3, D8, R1515, R1620, #5074) are
in the code of the arms and of their join. Option 1 uses them as they are, on every backend, and the interpreter reads
the same source. Option 2 needs all of them again for arms whose number is not known when the program is built. With
option 3 no more than two workers run, because a `par` inside an arm runs inline.

- Decision: option 1, 2027-01-02
- Row: R1706

### D2: how many parts

A part starts when a worker is free. More parts than workers even out items of different length, and a join costs more
with each part. Measured with 4 workers on 4 cores, best of 7 (2027-01-02), 1 worker for comparison:

| Items | 1 worker | 4 parts | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|---|
| 256, each longer than the one before | 142.9 ms | 62.9 | 48.3 | 42.4 | 39.0 | 37.7 |
| 256, the last tenth ten times as long | 213.0 ms | 134.2 | 134.6 | 95.7 | 63.2 | 61.7 |
| 256 of the same length | 144.2 ms | 38.9 | 40.5 | 39.7 | 38.5 | 39.0 |
| 64 of a few instructions, for each `par for` | 2.7 µs | 33.0 | 34.2 | 38.8 | 52.3 | 69.5 |

A build also takes longer with each part: a program with one such call takes 357 ms with 16 and 448 with 32.

- Decision: 16, 2027-01-02. A machine with more cores uses 16 of them in one `par for`, until the heartbeat of R481
  splits work by time.
- Row: R1706

### D3: the body is a function value

An arm that calls an unknown function stays inline (RFC 0086 D5), and the body reaches `par_map` as a function value.

Options:

1. An indirect call is fit for a worker when every function of its type in the program is. One that is not makes each
   `par for` with a body of that type run inline, also those far from it.
2. A function that forks and calls a parameter in its arms is copied for each function it is given, and the copy calls
   that one directly (recommended). The compiler knows the body at each `par for`.

- Decision: option 2, for `par_map` and for functions of the program of the same form, 2027-01-02. The direct call also
  lets an item after one that fails stop where it is (#4828).
- Row: R1706

### D4: the warning

W864 names a `par` that runs inline and why. In `std` the user did not write it.

- Decision: W864 is at each `par for` that calls the copy, and says what in its body keeps it from a worker. A function
  that only its copies run has none of its own, 2027-01-02
- Row: R1706

### D5: workers that stay

Each `par` started its own threads and joined them (RFC 0086 D9 item 5). On a quiet host with 4 workers a block of 2
empty arms took 117 µs so and one of 16 took 190 (commit of this RFC, 2027-01-02), which the many small `par for` of a program
would all pay.

Options:

1. As before.
2. A worker waits for the next block when it is done with one, and a block starts threads only for what it wants beyond
   the free ones (recommended). The same blocks take 16 and 31 µs.
3. The forking thread runs arms too. A few µs less, but the process must end when an arm has panicked and those before
   it have ended, however long the later ones run (R1631), and the forking thread could be in one of those.

What an arm has of the thread that forks (the debug mode, an initializer that runs, the panic handler) is given to the
worker for the block and taken back after it. In a process that C forked, where the workers are not, the next block
starts its own. A fork waits until no worker holds the pool's lock or the one of the small blocks (`pthread_atfork`),
since what a worker held would stay held there.

The stacks of 16 workers take 4 GB of address space, so `yan run` sets the space for its code aside before (1 GB, which
takes no memory): code that is compiled after a block reaches the code before it.

- Decision: option 2, 2027-01-02. It takes the place of item 5 of RFC 0086 D9: widths of `with` scopes still hold, since
  a block offers its arms to as many workers as its width.
- Row: none, no program can tell

### D6: what is left out

- A streaming `par for` (R1575) pulls its values from an iterator as items start, and its output is written at once. It
  runs in order, which is a valid schedule. Workers that share it need a lock around the iterator first.
- `par concurrent for` is not for the pool (R394).
