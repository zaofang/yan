# 0260: Reuse of a dropped value's blocks

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-01)
- Research: none; the evidence is in the items
- Rows: R1666

## Summary

5.3 asks for drop specialization and reuse analysis, and 3.5 has the statement `reuse x as Ctor`, but
nothing says what the statement means, when the pass may write it, or what the check after the passes
accepts. This does.

## Decisions

### D1: what `reuse x as Ctor` does

Options: (a) it takes the blocks of `x` and binds a new name; (b) `x` holds the new value after it.

The borrow analysis already reads it as (b): a move of `x`, then a definition of it. (b) needs no second
form of `let`, and `x` keeps one owner through the statement. The value it held must be empty: its variant
is known, and every field of it that owns something has moved. So the statement drops nothing, and what it
frees is only a block that no field of the new value fits.

- Decision: (b), 2027-01-01
- Row: R1666

### D2: when the pass writes it

A block of `x` is free where `x` is dropped, and the constructor usually stands before that drop, since
drops go at the end of the scope. Options: (a) only where the drop comes first; (b) move the drop up to the
constructor where nothing can tell.

Under (a) `C(h, t) -> C(h + 1, inc(t))`, the example of the spec, reuses nothing. Koka's reuse analysis
(Reinking, Xie, de Moura and Leijen, "Perceus: Garbage Free Reference Counting with Reuse", PLDI 2021) and
Lean's (Ullrich and de Moura, "Counting Immutable Beans", IFL 2019) move the drop up too. Here nothing can
tell when no statement between uses `x` or a part of it, and, if a field is left to drop, none reads
memory or runs a `drop` body (R385, R770).

A field that is left is dropped first. One that a pattern leaves to `_` gets a name for that.

- Decision: (b), 2027-01-01
- Row: R1666

### D3: where the analysis runs

Options: (a) in `yan-opt`, over Yan Core, on values; (b) in `yan-mir`, over blocks: pair a free with an
allocation of the same size.

(b) finds more: a block of another type, or one of a nested value. (a) is what 5.3 and 3.5 describe, its
result is checked by the one ownership check after the passes, every backend gets it, and `@fip` (R456)
is defined by it. (b) can come after it, as a pass over MIR.

- Decision: (a), 2027-01-01
- Row: R1666

## Spec changes

3.5 (`reuse`), 5.3 (items 2 and 3).
