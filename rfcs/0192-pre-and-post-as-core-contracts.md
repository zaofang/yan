# 0192: pre and post as Core contracts

- Status: accepted
- Research: the probes in this RFC's PR at main 44acd1c9, 2026-12-12 (#3518)
- Rows: D1, D2 and D3, numbered in the implementing PR

## Summary

Rule 4 of 8.5 says a contract violation always panics with kind `contract` and a payload naming the
clause (R882). On main 44acd1c9 only a `pre` of a single operation did. Elaboration lowered a `pre`
of more than one operation, and every `post`, to an `assert` in the body (spec 16, marks `FromPre`,
`FromPost` and `Out`), so this program panicked with kind `assert` on all three backends:

```
def big(n: int) -> int:
    post out > 100
    return n * 2
```

An `ex big(10) panics contract` line therefore failed, the clause position R882 names did not
exist, and a `post` was a checked line for coverage rather than a clause. Native code and the
interpreter also printed the two kinds differently, which the difftest allowlist carried as #2721.
This RFC makes every `pre` a Core `requires` and every `post` a Core `ensures`.

## Evidence

- Spec 8.5 rules 1 and 4 already require a pure predicate and the `contract` kind, and R882 numbers
  clauses among `requires` and `ensures` in source order. The `assert` lowering contradicted both;
  nothing in spec 8 or spec 14 (R284) asks for it. Only the spec 16 mark table describes it.
- Eiffel (`require`/`ensure`), Ada 2012 (`Pre`/`Post` aspects, RM 6.1.1) and Dafny
  (`requires`/`ensures`) keep preconditions and postconditions as clauses of the routine's
  specification, checked at entry and exit, separate from assertions in the body.
- Elaboration already lowers two clause kinds through generated helpers: an `unsafe` function's
  `pre` (`__pre_<f>_<k>`) and a `cost` bound (`__cost_<f>_<which>`). The same path covers a clause
  that is not one Core operation.
- Probe on the PR branch: the program above, a `pre len(xs) > 0` and a
  `post len(xs) == len(old(xs)) + 2` on a `var` parameter panic `contract` on interp, machine and
  cranelift; conformance changes only where outputs depended on the old lowering (below), and
  difftest has 0 unexplained divergences with the two #2721 entries gone stale.

## Decisions

### D1: every pre and post lowers to requires or ensures, in source order

Options: (1) keep the `assert` lowering and change the panic kind of a marked `assert` to
`contract`; (2) lower each clause to Core `requires` or `ensures`.

Option 1 keeps two representations of one clause (development law 12): the backends, the prover,
coverage and R882's numbering would each have to read the marks back. Option 2 is chosen. Each
`pre` becomes `requires` and each `post` becomes `ensures`, in written order. A clause that is one
Core operation is its own predicate. Any other clause becomes a call of a generated pure function
`__pre_<f>_<k>_<h>` or `__post_<f>_<k>_<h>`, where `h` is 8 hex digits of the helper's content
hash, so equal clauses share one helper. The helper takes the function's value parameters, then,
for a `post`, `out` when the clause reads it and `old_p` for each `old(p)` it reads; `old(p)` is
written `old_p` in its body and in the call. Raise prints the helper's expression back as the
clause and never prints the helper. A `post` is checked at each return through `ensures`, so a
`post` no longer adds statements at returns, and a function whose body is a hole checks its `post`
lines by lowering the helper.

- Decision: standing acceptance (#2437), 2026-12-12
- Row: numbered in the implementing PR

### D2: retire the FromPre, FromPost and Out marks

With D1 no `assert` comes from a contract and no atom stands for `out`, so the three spelling marks
record nothing. They leave the closed set of spec 16 (R838).

- Decision: standing acceptance (#2437), 2026-12-12
- Row: numbered in the implementing PR

### D3: the names a post reads, and become

With D1, `old(p)` in a `post` is the name `old_p`, and `ensures` checks the result after the body
returns. Two programs the `assert` lowering accepted now meet those facts. A parameter, or a
comprehension or lambda name in the `post`, named `old_p` would read as the entry value; it is
E230, as a parameter named `out` already is (13.1). A `become` leaves no frame for the `ensures`
to check the result in, and checking it would grow the stack, which R260 forbids; with the
`assert` lowering the `post` was not checked on that path at all (the probe printed 5 under
`post out > 10`). Options: (1) check the `post` on the callee's result before the transfer, which
cannot see `out`; (2) drop the tail call, against R260; (3) reject. Option 3 is chosen: `become`
in a function with a `post` on values that are not ghost is E273. A ghost `post` is a proof
obligation only (8.7) and keeps `become`.

- Decision: standing acceptance (#2437), 2026-12-12
- Row: numbered in the implementing PR

## Consequences

- Item identity hashes change for functions with a `pre` of more than one operation or any `post`.
  W852 seeds its sampler from the identity hash, so its sampled figures for such functions move.
- `yan test --coverage` counts a `post` as a clause, not a line.
- A parameter that only a `pre` or `post` reads is read: on main 44acd1c9 it was W812, and that
  W812 also made fix verification (R292) drop W852's `-y` fix for `x - (x + y)` under a `pre` on
  `x`, since the fixed body no longer read `x`.
- Not changed here: an `ensures` is still checked in `release` builds, as before for Core
  `ensures` (8.5 says not unless `@prove`), and the generic `contract` message reads
  "precondition failed" for a failed `ensures`. Both are follow-up issues.

## Spec changes

- 16.5 spelling marks: drop the `FromPre`, `FromPost` and `Out` rows (D2).
- 14.1 contracts (R284): `pre` and `post` elaborate to `requires` and `ensures` (D1).
- 3.5 (R260) and 13.1: `become` with a `post` is E273, a name `old_p` with `old(p)` is E230 (D3).
