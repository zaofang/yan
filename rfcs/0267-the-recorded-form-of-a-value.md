# 0267: The recorded form of a value

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the spec's own rule (R305), what other recorders store,
  and both backends run on 37 element types.
- Rows: R1682, R1683

## Summary

A trace holds the result of `rand.choice` and a digest of its list (R305), so a value of any type may stand
in a trace. Nothing said what such a value looks like there. The interpreter recorded many of them as an
unnamed opaque value, and replayed a path as plain text. Native code refused every type whose layout it could
not rebuild (#2489). This RFC says what a value is in a trace, and that a choice replays as the program's own
element.

## Evidence

- **The spec:** 7.6 has a replay "reproduce the run exactly". A path that comes back as text, or a date that
  does not come back, is not that run.
- **The interpreter, main 1721269a (2027-01-01):** a list of `uint128`, `bigint`, `bytearray`, `deque`, `heap`,
  `sorted_dict`, `sorted_set`, `WindowsPath`, `PlainDate`, `PlainTime`, `PlainDateTime` or `Period` was recorded
  as `opaque`, so two different lists had one digest, a divergence between them was not seen, and the choice
  did not replay.
- **rr** and **Temporal** record the values that come from outside and run the program again for the rest.
  A program that replays a choice has the list: its digest is checked before the result is used.
- **Hypothesis** records a choice as an index into the sequence, never as a copy of the element, and gives back
  the element itself.

## Decisions

### D1: what a value is in a trace

1. Its meaning (recommended): a number is its value whatever its type, a path and a zone are their text, a date
   is its ISO 8601 text, a record is its name and its named fields, and so on for each type.
2. Its layout. The two backends have different ones, and a trace is replayed on either.
3. Its type and its meaning. The program that replays has the type, so the trace would hold it for nothing.

### D2: what a replayed choice is

1. The first element of the list that has the recorded form (recommended). It is the program's own value: a path
   is a path, and a secret, of which the trace holds a hash only, has its content.
2. A new value made from the recorded form. Each type needs a second reader, in each backend, and a secret cannot
   come back.
3. The index. It is the smallest, but the trace is the record a person reads, and it says what was chosen.

Two elements with one recorded form are one value in every way a program can see, but for a union of two types
that the form does not tell apart, such as `Path | str`. Native code refuses to record a list of those.

### D3: a value with no recorded form

A function or a capability has none. An operation that would record or replay one stops the run with a message
that names it, since a trace that lacks it cannot reproduce the run.

## Spec changes

7.6: R1682 and R1683.
