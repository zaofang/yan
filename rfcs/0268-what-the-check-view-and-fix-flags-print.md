# 0268: What three flags of `check`, `view` and `fix` print

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is how the compilers below report the same things.
- Rows: R1688 to R1690

## Summary

18.1 has had `yan check --stage0-profile`, `yan view --steps <fn>` and `yan fix --edition` from the start,
and the program refused all three (#3544). The table says what each is for and not what it prints. This RFC
says it.

## Decisions

### D1: `yan check --stage0-profile`

1. One line on stderr for each place that asks for an evaluation at stage 0, in the order of the source: the
   place, what is evaluated, and its steps (R487), then a line with the sums (recommended).
2. A trace file for a viewer, as Clang's `-ftime-trace` and rustc's `-Z self-profile` write. Both measure
   time, which needs a viewer to see nesting. Steps are a number that is the same on every machine.
3. Lines on stdout. `--format json` has the diagnostics there, as one array.

GHC's `-ddump-simpl-stats` prints counts of this kind as text. A place that
runs for several instances or elements has one line with the number of evaluations, since a list of a
thousand equal lines hides the one that is slow. An evaluation that ended in an error counts with the steps
that it took, which is how a program finds what exceeded its budget (E261).

10.4 says that the flag also reports cache hits. There is no cache of evaluations yet (#1120), so there is
nothing to report. The line for them comes with the cache.

- Decision: 1
- Row: R1688

### D2: `yan view --steps <fn>`

1. The function's Yan Core, one operation on each line, with `$` for a value that the line above made and
   that nothing else reads (recommended).
2. The source with a line for each call. A source expression such as `f(x) + g(y)` has an order that only
   Yan Core shows, and the order is what the view is for.

Yan Core is already one operation to a line. What makes it slow to read is a name such as `_t8` for each
value that goes only to the next line. Hack's pipe operator and the topic reference `%` of the JavaScript
proposal name the value of the step before in this way. A name that the program wrote stays.

A function is named as its module has it, and a method as `Type.method`.

- Decision: 1
- Row: R1689

### D3: `yan fix --edition`

20.4: each change that an edition gates ships with a rule, and the flag applies them, rebuilds and tests.
There is one edition, `next`, and so no rule. The flag says so and succeeds, so that a script or a CI job
that runs it before each release works now and goes on working when there is an edition to move to. It
refuses to run outside a package, since an edition is a field of `package.yag`.

- Decision: as written
- Row: R1690

## Spec changes

10.4, 18.1 and 20.4.
