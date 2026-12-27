# 0225: A part holds a closure only if its type can

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4325
- Research: no study (no Claude Doc). The evidence is the runs below, at main `b4f429df`, the
  spec's own rules (R1339, R1435, R1525, R1536) and the literature cited under the decision.
- Rows: R1550 (D1), with its conformance cases in the same PR (case with row, #1025).

## Summary

A value that may hold a capability-capturing closure holds the capabilities the closure captures
(R1525). The checker gave every part of such a value its root's captures, whatever the part's
type, so `h, n = pair(lambda s: io.print(s)); h("x"); return n` returning the `int` part was E306,
though an `int` cannot hold the closure. The failure analysis already asks whether a part's type
can hold a closure (R1536). Pattern binders were the other way round: a binder of a `let` pattern
or a `match` arm got none of its scrutinee's captures or failure, so a closure bound by
`case (g, _):` and returned left with its capability. This RFC makes one rule for both: a part
holds what the whole holds exactly when its type can hold a closure (D1).

## Evidence

- **What main does.** `yan check` at `b4f429df`, interpreter run where noted. `pair` is
  `def pair(f: Callable[[str], None]) -> tuple[Callable[[str], None], int]`, `pair_t[T](x: T) ->
  tuple[T, int]`, `both[A, B](a: A, b: B) -> tuple[A, B]`, `boxed` returns a record
  `Box(f=f, n=1)`, and the closure is `lambda s: io.print(s)` (for E426, `lambda v: check(v)?` in
  a function that fails with `Bad`). Each row holds in Yan Agent, Yan and Yan Core unless noted.

  | Program | main | this RFC |
  | --- | --- | --- |
  | `h, n = pair(...); h("x"); return n` (#4325) | E306 | accepted, prints `x`, `1` |
  | `h, n = pair_t(g); h("b"); return n` | E306 | accepted |
  | `b = boxed(...); b.f("c"); return b.n` | E306 | accepted |
  | `t, _ = nest(...); g, m = t; g("d"); return m` (Yan Agent) | E306 | accepted |
  | `h, n = pair(...); r = 0; if c: r = n; return r` (Yan Agent) | E306 | accepted |
  | `h, _ = pair(...); return h` | E306 | E306 |
  | `h, _ = pair_t(g); return h` | E306 | E306 |
  | `a, b = both(k, x); return b`, `b: T` of the enclosing function (Yan Agent) | E306 | E306 |
  | `return b.f`; a `Box`, an `Option`, a `list`, a nested tuple part returned | E306 | E306 |
  | `match t: case (g, _): return g`, and `case Box(f=g, n=_)` | accepted | E306 |
  | Yan Core `let (a, b): Tuple(...) = move t; ret a` | accepted | E306 |
  | `match t: case (g, n): g("f"); return n` | accepted | accepted |
  | failing closure: `h, n = pair(...); return n` | accepted | accepted |
  | failing closure: `a, b = both(g, x); return b`, `b: T` (Yan Agent) | accepted | E426 |
  | failing closure: `match t: case (g, _): return g` | accepted | E426 |

  `yan check` over `selfhost/`, `examples/` and `crates/yan-std/lib` reports the same
  diagnostics before and after.
- **Why the checker did it.** `Cx::holds` in `yan-check/src/carried.rs` took a part's captures
  from its root's binding ("a part has the whole's origin", 4.5) without its type, and pattern
  binders were bound with none, and a `match` arm's binders were dropped at the arm's end before
  the end-of-body escape check saw them. The failure analysis (`failing_write_held`) asked
  `views::holds_fn` of the part's type, and `loans` asked `holds_fn` or a mention of a type
  parameter (`holds_closure`): three answers to one question.
- **Literature.** Capture checking types a value by what it can capture: in Scala 3 ("Capturing
  Types", Boruch-Gruszecki, Odersky, Lee, Lhoták and Brachthäuser, TOPLAS 2023) a pure type such
  as `Int` has the empty capture set, so the `Int` component of a pair whose other component
  captures `io` captures nothing, while a component typed by a type variable may be instantiated
  at a capturing type. In region type systems (Tofte and Talpin, "Region-Based Memory
  Management", Information and Computation 1997) a value's type names the regions it may point
  into, and a value of a type with no region variable points into none. In Rust a type with no
  lifetime parameter and no reference satisfies `'static`, so a value of it outlives every
  borrow, whatever the value it was read from borrows.

## Decisions

### D1: a part holds the closure only if its type can

A part of a value that may hold a closure, a tuple element or a field read by a projection or
bound by a pattern of a `let` or a `match` arm, holds the capabilities the closure captures
(R1525) and carries its failure (R1536) only when the part's type can hold a closure: a callable
type, a lazy iterator, a type parameter, a `dyn` type, or a type that holds one as an element, a
type argument or a field of a declared record or sum. A part of any other type holds none, and
neither does a value written into a field or a local of such a type.

Options weighed:

- Keep the whole's captures on every part. Sound, and the false E306 of #4325 stays; the failure
  analysis already answers otherwise for the same part (R1536). Rejected.
- Track per part which argument a callee passes on (a part-wise R1435). The caller sees only the
  callee's signature, which says a whole result may hold the argument, not which part. Rejected;
  the part's type is what the caller knows.
- Decide by the part's type with one predicate shared by the capability, failure and borrow
  analyses (`views::holds_closure`: `holds_fn` or a mention of the body's type parameters or a
  `dyn` type). A type parameter's part keeps the captures, as R1435 treats a type parameter as
  able to hold a closure; by parametricity a value of the enclosing function's own type parameter
  cannot be a closure that function made, so this is conservative, and narrowing it is a separate
  question. Chosen.

Pattern binders are parts under the same words, so a binder that can hold the closure now holds
it, and a `match` arm's binders reach the end-of-body escape check as a block's bindings do.

- Decision: accepted under standing acceptance (#2437), 2026-12-26
- Row: R1550

## Spec changes

- 7.2, after R1541: D1.
- 4.6, R1536's part clause: cites R1550 for which types can hold a closure.
