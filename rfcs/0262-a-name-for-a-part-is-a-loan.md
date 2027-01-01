# 0262: A name for a part of a value is a loan

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the spec's own rule (R1462), what Rust, Swift, Hylo and
  Mojo do, and a count over every program of this repository.
- Rows: R1669, R1670

## Summary

R1462 says that a `let` of a projection is a loan, lent shared. The checker made loans only for values that
can hold a view, so `let t = b.s` of a text or a list was none. `t` is the text in `b.s` itself: when `b.s`
changed before the last read of `t`, the text was freed and `t` read freed memory (#5161). This RFC says
which names are such loans and that a conflict is refused, not repaired by a copy.

## Evidence

- **The spec:** 4.5 counts "a `let` projection" among the shared loans, and 4.3 has no place written in a
  statement that reads an overlapping one. Both were true of views only.
- **Rust:** `let t = &b.s; b.s = x; use(t)` is E0506. `f(&b.s, wipe(&mut b))` is E0502, since the first
  argument is borrowed until the call.
- **Hylo:** a `let` binding of a part is a projection, and its source is immutable while the binding is used.
- **Swift:** `let t = b.s` makes a new reference to shared storage that is copied when one side writes. Every
  string and array there has a reference count for it.
- **Mojo:** an argument is a reference with an origin, and a call may not take a mutable reference to what
  another argument of it refers to.
- **Programs of this repository:** `yan check` before and after, on main 1721269a (2027-01-01), over the
  3,731 `.yn`, `.yag` and `.yir` files of the conformance suite, the standard library, the examples, the
  self-hosted back end, the docs, the tools and the benchmarks, and over the 588 programs that the formal
  model is tested with: none that was accepted is refused now.

## Decisions

### D1: which names

1. Each name that stands for a part (recommended): a `let` of a field or an element, a
   binder of a pattern and the element of a `for`, each where its type is not trivially copyable, and an
   operand that an expression reads before a later operand runs. The loan is on that part, and it ends after the last read of the name.
2. Names that the source writes. `b.s + wipe(&b)` would still read freed memory.

A name for a part of such a name is a loan on that part of the source. A part that is trivially copyable is
copied where it is read, and is none.

- Decision: 1
- Row: R1669

### D2: a change while the name may still be read

1. E402 at the change, with `.copy()` as the way out (recommended).
2. A copy that the compiler adds. 4.2 has no implicit copy of a value that owns memory, and refuses one with
   E413 everywhere else. A list would be copied in a loop where nothing in the source says so, and a change
   in one function would turn a free read in another line into an allocation.
3. Reading the operand again after the later one. `b.s + wipe(&b)` would then use the new text, against the
   order of evaluation (R1449).

No program of this repository needs the copy, as the count shows, so there is nothing to spare by adding it.

- Decision: 1
- Row: R1669

### D3: elements

Two elements at different literal positions do not overlap. Any other two do, as 4.3 says for positions that
are not provably distinct. The check at run time of 4.3 is for one statement; a name may live much longer.

- Decision: as written
- Row: R1669

### D4: a `var` of a part

`var r = b.s` made a second owner of one text. Native code then changed `b.s` through `r`, or read freed memory,
and the interpreter copied, so the two printed different results.

1. It takes the part out, as a tuple or a call that keeps the value does (recommended). 4.2 has this for a
   part "bound to a new name", and its errors exist: E401 for the field read again, E413 for an element.
2. It is a name for the part that changes it in place, as `inout` in Hylo and Swift. Nothing at the `var`
   would say that `b` changes too, and `&b.s` and `b.s.append(x)` already write that.
3. A copy, which 4.2 refuses everywhere else.

Yan Core uses the form for the copy-back of `&b.s` (R903), so there it stays, and the checker holds it to that
use: the part is put back on every path, nothing else writes it before, and nothing reads it once it has
changed. It may be read until then, since `b.l.append(b.l[0] + 1)` computes its argument with the list already taken.

- Decision: 1
- Row: R1670

## Spec changes

4.5 gets two paragraphs after R1462.
