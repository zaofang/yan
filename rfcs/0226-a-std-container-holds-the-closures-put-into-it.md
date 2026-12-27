# 0226: A std container holds the closures put into it

- Status: accepted (2026-12-26, under standing acceptance #2437); issue #4363, decision #4367
- Research: no study (no Claude Doc). The evidence is the runs below, at main `c950b6fb`, the
  spec's own rules (R1292, R1339, R1435, R1525, R1536, R1541, R1542, R1550) and the literature
  cited under the decision.
- Rows: R1551 (D1), with its conformance cases in the same PR (case with row, #1025).

## Summary

R1435, R1525 and R1536 decide what a call passes on "at the caller from the signature alone",
and say that std callees "keep their own signatures" without saying what a std signature passes
on. The checker passed nothing through any std call, so a closure put into a list, a dict or an
`Option` by a std call came back out of an index, a `for` loop, `get` or `pop` holding none of
its captures: a closure that is not Sync reached a `par` parameter (E417 missed), one that
captures an `Rc` crossed a channel inside a list (E415 missed), and a capability or a failure
left the function through a read of the container (E306, E426 missed). This RFC reads a std
signature by R1435's own test, so a std type holds its type arguments (D1).

## Evidence

- **What main does.** `yan check` at `c950b6fb`. `both` takes `f: par Callable[[int], int]`,
  `h` is a `par` closure that captures a `Cell`, `put` writes its second argument into its
  `MutView` (R1541), and `put_i` is `put` for `Callable[[int], int]`. Each row holds in Yan
  Agent, Yan and Yan Core unless noted.

  | Program | main | this RFC |
  | --- | --- | --- |
  | `xs = [h]; both(xs[0])` | accepted | E417 |
  | `for f in xs: both(f)` | accepted | E417 |
  | `d = {"a": h}; both(d["a"])` | accepted | E417 |
  | `g = xs.get(0)`, `both(g)` when it is not `None` | accepted | E417 |
  | `xs = [f]; tx.send(xs)?`, `f` capturing an `Rc` (Yan Agent) | accepted | E415 |
  | `d = {"k": f}; tx.send(d)?` and `tx.send(d["k"])?` (Yan Agent) | accepted | E415 |
  | `put(&xs, lambda s: io.print(s)); return xs.get(0)`, and `return xs.pop()` (Yan Agent, Yan) | accepted | E306 |
  | `put_i(&xs, lambda v: check(v)?); return xs.get(0)`, and `return xs.pop()` (Yan Agent, Yan) | accepted | E426 |
  | `fs.append(g); return fs`, `g` failing (Yan Agent) | E426 at the `append` | E426 at the `append` and the `return` |
  | `xs = [h]; one(xs[0])`, `one` taking a plain callable | accepted | accepted |
  | `xs = [lambda x: x + 1]; both(xs[0])` | accepted | accepted |
  | `put(&xs, ...); g = xs.pop(); g("x")` | accepted | accepted |
  | `xs.iter().map(h).collect()` into `list[int]`, `h` failing or capturing `io` (Yan Agent) | accepted | accepted |

  The last row of the failing `append` is the one existing case whose result changes,
  `yag/fail/failure/e426_failing_closure_escapes.yag`, and main already reports the same E426
  for the same code with a user function `def put(var fs: list[F], take f: F): fs.append(f)` in
  place of `append`. `yan check` over the tracked `.yag`, `.yn` and `.yir` files of `selfhost/`,
  `examples/` and `crates/yan-std/lib` reports the same diagnostics before and after.
- **Why the checker did it.** `loans::passing_callee` returned `None` for every `std` callee, so
  `carried` saw no edge from a std call's arguments to its result or its `var` arguments, and the
  auto-trait (`closure_auto`), capability and failure analyses that read `carried` lost the
  closure at the first std call. Borrows were not affected: `loans` follows a std callee by its
  `from` clause (`views::lent_positions`).
- **Literature.** Wadler, "Theorems for free!" (FPCA 1989): a function polymorphic in `T` can
  produce a `T` only from the `T`s it is given, so a result or a mutated argument whose type
  mentions `T` is all a caller needs to know about where an argument of type `T` can go; this is
  the test R1435 already applies to user functions. Capture checking ("Capturing Types",
  Boruch-Gruszecki, Odersky, Lee, Lhoták and Brachthäuser, TOPLAS 2023) gives `List[T]` the
  capture set of its element type, so a list of capturing closures captures what they capture.
  Rust's auto traits are structural over type arguments: `Vec<T>` is `Send` exactly when `T` is,
  so a `Vec` of a non-`Send` closure does not cross a channel.

## Decisions

### D1: a std signature passes on by R1435's test

What a std call passes on of the closures its arguments hold, their captured capabilities
(R1525), failure (R1536) and auto traits (R1292), is decided by R1435's test read on the std
declaration, as for a user function: a parameter whose type mentions a type parameter of the
declaration passes its argument into the result and into each `var` argument whose type mentions
that type parameter, and a std type holds its type arguments, since no check sees an intrinsic's
body. `append` and `insert` put a closure into the list or dict they are given, a list literal
and a dict literal are such calls, and an index, a `for` loop's element, `get`, `pop`,
`remove_at` and `fold`'s result give it back. A result or `var` argument whose type cannot hold a
closure holds none (R1550). The sources a std call lends still follow its `from` clause, and a
view a std call returns lends the places it is made from and holds none of their closures
(RFC 0221).

Options weighed:

- A clause per std entry saying what it passes on, as `from` does for borrows. Precise, and a
  second annotation to keep in step with every std entry and every new one; a missing clause
  passes nothing, which is the bug. Rejected.
- Pass every argument whose type can hold a closure into every result and `var` argument. Sound,
  and false edges: `sort`'s key closure would flow into the sorted list, so a list sorted by a
  capability-capturing key could not be returned. Rejected.
- Apply R1435's parametricity test to the std declaration. One rule for user and std callees
  (practice 12), read from declarations that already exist, and the reading of "keep their own
  signatures" that needs no new syntax. Chosen.

Known limit: a closure read back through a view of a list (`xs.view()[0]`) passed to a `par`
parameter is not reported, since the view holds none of the list's closures; that follows from
RFC 0221 and is a separate question.

- Decision: accepted under standing acceptance (#2437), 2026-12-26, decision issue #4367
- Row: R1551

## Spec changes

- 4.5, R1435's last sentence: D1, how a std signature is read.
- 7.2, R1525's "std callees keep their own signatures": cites R1551.
- 4.6, R1536's "std callees keep their own signatures": cites R1551.
