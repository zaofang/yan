# 0222: A raise with nowhere to go

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4324
- Research: no study (no Claude Doc). The evidence is the runs below, at main `eab56e03`, the
  spec's own rules (R1200, R1339, R1506, 8.1) and the literature cited under the decisions.
- Rows: R1543 (D1), R1544 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

In Yan Core a closure whose type declares no `fail` but whose body uses `?` on a failing call
got neither E310 nor the fail-transparent treatment (E426 when it escapes), so returning it was
accepted and a caller that cannot fail then failed when it called the closure (#4324). The cause
is wider than the closure: `yan check` never asked whether a Yan Core body can fail at all, so a
`?` or a `fail` in a function without `fail` was accepted too, while Yan Agent reports both
(E310, or E017 for `fail`). 8.1 says a `?` injects into the caller's error type or converts to it
by `From`, and E310 is the code for neither; it never said what happens when there is no error
type, and the catalogue's E310 line names only the missing `From`. This RFC makes a raise in a
body that cannot fail E310 at the raise (D1) and says what a Yan Core closure's body raises into
(D2), which also closes two neighbouring holes found in the same analysis.

## Evidence

- **What main does.** `yan check` at `eab56e03`, and `yan run` on the interpreter and Cranelift
  where noted. `check(v)` fails with `Bad` when `v < 0`; `later` is the issue's function, which
  declares no `fail`.

  | Program (Yan Core) | main | this RFC |
  | --- | --- | --- |
  | #4324: `later` returns `fn [](let v: i64) -> i64 { check(let v)? ... }` bound at `Fn(let i64) -> i64` | accepted; a caller without `fail` calling it with `-3` exits 1 with `Bad(code=-3)` on the interpreter; Cranelift: "not supported yet: a failing closure in a function without `fail`" | E310 at the `?` |
  | the same closure called in place, or never used | accepted | E310 at the `?` |
  | `fn f(let v: i64) -> i64 { let t: i64 = check(let v)?  ret t }` | accepted; the interpreter exits 1 with `Bad(code=-1)` out of `main`, which declares no `fail`; Cranelift E017 "`?` outside a failing function" | E310 at the `?` |
  | `fail b` in a function, or a closure, without `fail` | accepted | E310 at the `fail` |
  | a closure without `fail` bound at `Fn(let i64) -> i64 fail Other`, raising `Bad` with `?`, in a function failing `Bad` | accepted (the `?` injected into the function's `Bad`, and the closure left typed `fail Other`) | E310, no `From` from `Bad` to `Other` |
  | a fail-transparent closure made in a closure that fails `Bad`, in a function without `fail`, stored in the value that closure returns | accepted | E426 (stored) |
  | a closure without `fail` bound at `Fn(let i64) -> i64 fail Bad`, `?` on `check`, returned from a function without `fail`; caller catches with `try` | accepted; interpreter runs, Cranelift "not supported yet" | accepted; runs on interp, Cranelift and machine |
  | a closure that handles its failure with `try` inside, returned from a function without `fail` | accepted | accepted |
  | a closure typed `fail Bad` using `?`, returned | accepted | accepted |
  | a fail-transparent closure passed to `apply` and called with `?` in a function failing `Bad` | accepted, runs | accepted, runs |
  | Yan Agent `return check(x)?` and `lambda v: check(v)?` in functions without `fail` | E310 | E310 (unchanged) |
  | Yan `returned() -> ((int) -> int) = v -> check(v)?` (failure inferred) | E426 | E426 (unchanged) |

  `yan check` over `selfhost/`, `examples/` and `crates/yan-std/lib` reports the same
  diagnostics before and after, and every conformance case keeps its result.
- **Why the checker missed it.** `Cx::fail` is the failure a `?` passes up into, and the E310 of
  `yan-check` ran only when it was `Some` (the `From` rule). A closure without `fail` took the
  enclosing body's, and `yan_core::failing::transparent` read a closure as fail-transparent with
  the function's `fail`; with none it read the closure as not failing, so neither E310 nor E426
  fired. Yan Agent's elaborator reports E310 itself (a raise in a function without `fail`, and a
  failing lambda's first raise there), and writes `fail` on a lambda bound at a callable type
  with `fail`, so its Yan Core never reaches the hole; Yan infers the `fail` of a non-`pub` item.
  Hand-written Yan Core reached it. The checker also took transparency from the function's
  `fail` (`def.fail`) where the optimizer's instantiation (`yan-opt` `failinst`) takes the
  innermost body's, and took a closure's failure from the enclosing body even when it was bound
  at a function type with its own `fail`.
- **Literature.** Rust rejects `?` in a function or closure whose return type cannot carry the
  error (E0277, "the `?` operator can only be used in a function that returns `Result` or
  `Option`"), and a closure's `?` uses the closure's own return type. Swift rejects `try` in a
  non-throwing function ("errors thrown from here are not handled"), and its typed throws (SE-0413)
  give a closure the error type of the function type it is converted to. Java's checked
  exceptions take a lambda body's permitted exceptions from the target functional interface's
  method (JLS 11.2.3, 15.27.3), so a lambda raises into the type it is bound at, not into its
  enclosing method. Effect systems (Leijen, "Koka: Programming with Row Polymorphic Effect
  Types", MSFP 2014) reject an effect a context does not handle at the operation that performs
  it, not where a value carrying it later flows.

## Decisions

### D1: a raise in a body that cannot fail is E310

A `?`, on a call or on a value, and a `fail` statement in a body that cannot fail are E310 at
the raise. In Yan Core a function, method, `inst`, generator or test body cannot fail when it
declares no `fail`, and a closure's body when what it raises into (D2) is none. A fail-transparent
closure made in a function without `fail` is therefore E310 where it raises, as in Yan Agent
(4.6), and never reaches E426.

Options weighed:

- Read such a closure as fail-transparent with no failure and rely on E426 when it escapes. A
  closure called in place, or a `?` in the function itself, would still fail a function without
  `fail`. Rejected.
- A new code for a raise with no error type. E310 already carries it in Yan Agent, with the
  message "`?` passes a `Bad` failure up, but `go` cannot fail"; a second code would give one
  fault two codes across surfaces. Rejected.
- E310 at the raise, the operation that has nowhere to send its failure, as Rust, Swift and
  effect systems report it. The catalogue line widens to say so. Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-26
- Row: R1543

### D2: what a Yan Core closure's body raises into

A `?` or `fail` in a Yan Core closure's body passes up into the closure's own `fail`; else, when
it is bound at a function type with `fail`, into that type's (R1506); else into the failure of
the body that makes it, the function's or an enclosing closure's, since such a closure is
fail-transparent and fails with that failure (R1339). A fail-transparent closure made in a
closure that fails is that closure's: leaving it is E426.

Options weighed:

- Always the enclosing body's (main). A closure bound at `fail Other` in a function failing
  `Bad` raised `Bad` under a type that says `Other`, and under D1 a closure bound at `fail Bad`
  in a function without `fail`, which R1506 accepts and the interpreter runs, would turn E310.
  Rejected.
- The function's `fail` for transparency, the innermost body's for the `?` check (main). One
  fact read two ways: the optimizer already reads it from the innermost body. Rejected.
- Own `fail`, then the bound type's, then the maker's, read once in `yan_core::failing` and
  shared by the checker and the optimizer, as the target type decides in Java and Swift.
  Chosen.

- Decision: accepted under standing acceptance (#2437), 2026-12-26
- Row: R1544

## Spec changes

- 8.1, after the `Call?` bullet: D1.
- 4.6, after R1506: D2, with the examples.
- 25, E310's line: cites R1543 and R1544 and section 4.6.
