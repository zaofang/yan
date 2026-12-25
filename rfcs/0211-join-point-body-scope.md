# 0211: What a join point body binds

- Status: accepted (2026-12-25, under standing acceptance #2437); issue #3406, with #3145 closed
  as its duplicate
- Research: no study (no Claude Doc). The evidence is the runs below, at main `aeeba59c`, the
  elaborator's output, and the join point literature cited under D1.
- Rows: R1516 (D1), R1517 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

Spec 3.5 says a join point body that falls through continues after the statement of its block
that jumped to it (R764), and 9.2 that bindings made in a `par` branch are visible after the
block. Neither says whether a `let` in a join point body is in scope after the jump. `yan check`
bound a body's names where the join point is declared, so they were visible before any jump and
on paths that never ran the body; the interpreter kept a body's first binding of a name and
dropped its rebinding; native lowering kept the names of a block's only join point body and
dropped those of several. This RFC scopes a join point body as a block, and keeps the one export
the elaborator needs: what a `par` branch binds in the join point bodies it runs on every path.

## Evidence

- **What main does.** Yan Core programs of #3406 and #3145, at `aeeba59c`:

  | Program | `yan check` | interpreter | Cranelift and machine |
  | --- | --- | --- | --- |
  | f1: branch `jp k() { let p = 5 }`, `let p = 3`, `jump k()`; read `p` after the `par` | accepts | 3 | 5 |
  | f6: f1 with the body's `p: Str` | accepts | 3 | assert compares `'five'` with 3 |
  | f7: the branch only jumps to `k`, which binds `p` | accepts | 5 | `panic(unreachable)` |
  | f8: f7 with the jump under a false condition | accepts | `None` | 0 |
  | f9: `ret a` before `jump k()`, `k` binds `a` | accepts | `None` | E017 unbound `a` |
  | #3145: a branch body's `StrView` of `y` read after `y` is written | accepts | prints the old `y` | `panic(unreachable)` |

  The checker accepts programs whose types depend on which join point ran (f6) and reads with
  no binding on the path (f8, f9). The `unreachable` of f7 and #3145 is a lowering bug of its
  own: a jump at the top of a branch is emitted into the branch's entry block, which the scan
  for the statements a jump resumes after did not look at.
- **The elaborator needs one export.** Outside a `par` the elaborator writes the rest of the
  block into the join point body (`x = 1 if c else 2; return x + 1` lowers to
  `jp _k1(sink _v2: i64) { let x: i64 = _v2 ... ret _t3 }`), so nothing reads a body's binding
  after the jump. In a `par` branch the branch ends there: `par:` / `a = work(...) else e -> -1`
  lowers to `jp _k5(sink _v6: i64) { let a: i64 = _v6 }` and a `match` whose arms all jump to
  `_k5`, and `a` is read after the `par` (`conformance/yag/run/concurrency/deadline_scopes_par.yag`).
  A nested `else` puts a join point at the top of another's body (#4279, #4282).
- **Literature.** Join points are the continuations of a branch, and values leave one only
  through its parameters (Kennedy, *Compiling with continuations, continued*, ICFP 2007; Maurer,
  Downen, Ariola and Peyton Jones, *Compiling without continuations*, PLDI 2017). A definition in
  one of several join points dominates none of the code after them (Cytron et al., TOPLAS 1991),
  so a later read needs a definition on every path. Yan's join points map to Cranelift block
  parameters (3.5), which carry values the same way.
- **The formal model.** `Typing.lean` `Stmt.topBinds` exports only a branch's own `let`s; D2
  adds the bodies of the join points a branch runs on every path, which the model does not yet
  say (a follow-up for the model, not run here).

## Decisions

### D1: a join point body is a block

What a join point's parameters and body bind is in scope in the rest of the body only. Before
the jump, after it and after the block that declares the join point, a read or an assignment of
such a name is E200, and an outer binding of the same name is in scope again. A value leaves the
body through a jump's arguments or by the code written in the body. Options weighed: keep the
body's bindings after the jump wherever every path to the read ran a body that binds the name
(a definite assignment rule over the jump graph): no elaborated program needs it outside a
`par`, it makes a name's type depend on which body ran (f6), and it is what the literature
above excludes. Rejected.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1516

### D2: what a `par` branch binds in its join point bodies

The join points of a `par` branch at its top, and recursively at the top of such a body, that
the branch runs on every path by which it completes (by falling off its end, or by a jump to
one of them whose body falls through, R764) are part of the branch: what their bodies bind is
owned to the end of the enclosing block, as the branch's own bindings are. A name such a body
binds at its top that nothing else in the `par` binds, by a `let` or as a join point parameter,
is visible after the block, with its loans (R1462), as the branch's bindings are (9.2). Any
other binding of a branch's join point body ends with the body (D1): in a body the branch may
skip (`if c { jump k() } else { }`), or one whose name the `par` binds elsewhere too. A read of
it after the block is E200, or reads the other binding. The rule is computed once,
`yan_core::bindings::branch_jps` and `jp_exports`, and every pass that scopes names asks it.
Options weighed: export a body's bindings when it is at the top of the branch whatever the
paths (the rule before): accepts f8 and its maybe-unbound reads. Export by the last binding of
the name on each path: gives f1 the body's 5 but needs every pass to follow jumps when it binds
names. Rejected for the one-binding rule, which every pass reads off the syntax.

- Decision: accepted under standing acceptance (#2437), 2026-12-25
- Row: R1517

## Spec changes

- 3.5, the join point rule (R764): D1.
- 9.2, the last rule (bindings made in a branch): D2.
