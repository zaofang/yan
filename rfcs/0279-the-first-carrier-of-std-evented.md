# 0279: The first carrier of `std.evented`

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: R1707

## Summary

`std.evented.sched()` is declared and passes `yan check`, and no engine runs it. This binds it with one
carrier, so that a program written for it runs, and puts the kernel's side (io_uring, epoll, kqueue, IOCP)
where there is something for it to wait on: with `std.net`, in M2b (#5218).

## Decisions

### D1: what it runs on today

9.7 has one carrier for each core, a ring for each, and coroutines with stacks. Options:

- (a) Refuse the handler until all of that is there, as now.
- (b) Bind it with one carrier, on the cooperative scheduler that `sequential` has: its tasks run on the
  thread that binds it and switch at blocking operations.

(b) keeps both promises that the handler makes now. Every branch of a `par concurrent` makes progress
(R1003), and a started task stays on its carrier (9.7). The interpreter, the machine backend and native
code already have that scheduler, so a program does the same on each. Which task runs next is not part of
what the handler promises: with several carriers it will differ from run to run, and the name is a preview
(R180).

- Decision: (b), 2027-01-02
- Row: R1707

### D2: where the rest goes

Section 23 lists `std.evented`, with its four kernel interfaces, in M2a, and `std.net` in M2b. Of what std has
in M2a, a task waits on a channel, an actor, a timer, standard input or the pipes of a child process. The
scheduler does the first three without the kernel, and one thread reads the other two. An evented backend pays where
many descriptors wait at once, which is what sockets are. Its design also rests on `BufPool` (#4984), on the
cancellation of a `recv` in flight and on the blocking pool, all of which 9.7 states for `std.net`. Options:

- (a) Build the four backends in M2a, for pipes, and again for sockets.
- (b) Build them with `std.net`, in M2b. M2a keeps the handler of D1.

- Decision: (b), 2027-01-02. The gate of M2a, parity with Rust, doesn't read it.
- Row: none; section 23 says it

## Spec changes

9.7, 23.
