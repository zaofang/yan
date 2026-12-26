# 0224: A `fail` raises its body's failure

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4342
- Research: no study (no Claude Doc). The evidence is the runs below, at main `f3996b8f`, the
  spec's own rules (8.1, R425, R1216, R1506, R1543, R1544), RFCs 0207 and 0222, and the
  literature cited under the decisions.
- Rows: R1548 (D1), R1549 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

8.1 says a function declared `-> T fail E` returns a `T` or an `E`, and says how a `?` passes a
failure up: injection into the caller's error type, else a `From` named with `via` (E310, E313).
It never said what type a `fail` statement's operand must have. Yan Agent and Yan check it
against the function's `fail` (E201), but Yan Core did not check it at all, so
`fn f(let v: i64) -> i64 fail Bad { let o: Other = Other { code: v }  fail o }` passed
`yan check` and then panicked `contract` on the interpreter (#4342): an accepted program carried
a value of the wrong type out of a function. The same analysis found that Yan Agent and Yan
check a lambda's `fail` against the enclosing function's `fail`, not the failure of the callable
type the lambda is bound at, which its `?` already passes up into (R1506): a legal program was
rejected and a wrong one accepted. This RFC states the operand rule (D1) and what a lambda's
`fail` raises into (D2).

## Evidence

- **What main does.** `yan check`, and `yan run` on the interpreter, Cranelift and the machine
  where noted, at `f3996b8f`.

  | Program | main | this RFC |
  | --- | --- | --- |
  | #4342 (Yan Core): `fail o`, `o: Other`, in a function failing `Bad` | accepted; interpreter `panic(contract): a failure outside the declared fail type`, exit 101; Cranelift E017 | E201 at `o` |
  | Yan Core `fail t`, `t: Third`, in a function failing `Bad \| Other` | accepted | E201 |
  | Yan Core closure typed `fail Bad` raising `Other` | accepted | E201 |
  | Yan Core closure bound at `Fn(let i64) -> i64 fail Other` raising `Bad` (R1544) | accepted | E201 |
  | Yan Core fail-transparent closure raising `Other` in a function failing `Bad` | accepted | E201 |
  | Yan Core `fail` of the declared type, of a union member, of a reified `Bad \| Other` in a function failing `Other \| Bad`, a closure typed `fail Bad` raising `Bad` | accepted, runs on all three backends | the same |
  | Yan Core impl method `-> i64 fail Self.Err` under `type Err = Bad`, raising `Bad` with `?` and `fail` | `?` E310 "no `From` conversion from `Bad` to `Self.Err`"; `fail` accepted | accepted (R1216 substitutes `Self.Err`) |
  | Yan Agent `fail Other(code=v)` and `fail o` in `def f(v: int) -> int fail Bad` | E201 | E201 (unchanged) |
  | Yan Agent `fail Third(...)` in a function failing `Bad \| Other`; `fail Bad(...)` in one failing `Error` | E201 | E201 (unchanged) |
  | Yan `fail Other(code: v)` in `f(v: int) -> int fail Bad` | E201 | E201 (unchanged) |
  | Yan Agent lambda at `Callable[[int], int, fail(Other)]` in a function failing `Bad`, `else fail Other(code=x)` | E201 "expected `Bad`" | accepted, prints `3 -4` on all three backends |
  | the same lambda with `else fail Bad(code=x)` | accepted (its Yan Core then failed `Bad` under `fail Other`) | E201 at the operand |
  | Yan closure at `(int) -> int fail Other`, the same two programs | E201; accepted | accepted, runs; E201 |

  `yan check` over `selfhost/`, `examples/` and `crates/yan-std/lib` (238 files) reports the
  same diagnostics before and after, and every conformance case keeps its result.
- **Why the checker missed it.** `yan-check` read a `fail` statement's operand only to ask whether
  the body can fail at all (R1543); the type comparison existed only for a `?` without `via`.
  The elaborator's `fail` took the function signature's `fail` where its `?` takes the typed
  lambda's (`fail_target`).
- **Literature.** Rust types `return Err(e)` as an ordinary return: an `e` of another type is
  E0308 (mismatched types), and only `?` applies `From::from`; Yan's `fail e` is the canonical
  form of `return Err(e)` (R425). Swift's typed throws (SE-0413) require a `throw` operand to
  convert to the thrown error type of its context, and a closure's context is the function type
  it is converted to. Java's `throw` (JLS 14.18) checks its operand's static type against what
  the enclosing method or lambda may throw (JLS 11.2.2, 11.2.3), a lambda's taken from its
  target functional interface. RFC 0207 (R1506) made a lambda bound at a callable type with
  `fail` raise its `?` into that type, and RFC 0222 (R1544) said what a Yan Core closure raises
  into; this RFC gives `fail` the same target.

## Decisions

### D1: a `fail` operand is of its body's failure

A `fail` statement's operand is of the failure its body raises into, a member of it, or a union
of its members: the injection of a `?` without `via`. That failure is the function's `fail`, a
closure's or lambda's as 4.6 says (R1544, D2), and in an `impl` a failure written `Self.Err` is
the impl's `type Err` (R1216). A `fail` names no `From`, so any other operand is E201 at the
operand, in every surface.

Options weighed:

- E310, as a `?` without a `From` reports. The message asks for `via`, which a `fail` cannot
  take, and Yan Agent and Yan already report this fault as E201: one fault, two codes. Rejected.
- Convert through a `From` implementation implicitly. Yan Core writes every conversion, a `?`
  names its `From` with `via`, and an implicit one would bring E313's ambiguity to `fail`.
  Rust's `return Err(e)` does not convert either. Rejected.
- E201 at the operand, the type mismatch of `ret` and of Yan Agent's and Yan's `fail`, with the
  member test the `?` uses (`yan_core::failing::injects`, one predicate for both). Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-26
- Row: R1548

### D2: a lambda's `fail` raises into its typed failure

In Yan Agent and Yan a `fail`, as a statement or in `else fail e`, in a lambda bound at a
callable type with `fail` raises into that type's failure, as its `?` does (R1506), else into
the failure of the body that makes it.

Options weighed:

- The function's `fail` (main). A lambda's `?` and its `fail` raise into two different types,
  a legal `else fail Other(...)` is rejected, and a `fail Bad(...)` the lambda's type does not
  admit is accepted. Rejected.
- The typed lambda's failure, the one `?` reads (`fail_target`), matching R1544 in Yan Core.
  Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-26
- Row: R1549

## Spec changes

- 8.1, after R1543's bullet: D1.
- 4.6, after R1544: D2, with the example.
- 25, E201's line: cites R1548 and section 8.1.
