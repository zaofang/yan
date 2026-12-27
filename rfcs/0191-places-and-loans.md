# 0191: Places and loans

- Status: accepted
- Research: [study: places and loans](https://claude.ai/artifact/CdGmtnH4yf7SWU4jvo58Vx), 2026-12-11
  (main 3441bcb); probes below on main 56851d28, 2026-12-11; decision #3560
- Rows: none in this RFC. Each decision's rows land with the PR that implements it and its cases
  (CASE WITH ROW): D1 and D2 with #3360, D3 with #3374, D4 and D5 with #3561, the Lean side with
  #3562; cases are listed in #3563.

## Summary

Section 4 states exclusivity over places per statement, but never defines a place (its type, and
when its index expressions run), a loan, or which loans a value carries. Every feature that lets a
borrow outlive a statement (R1415, R1416, R1433, R1435, R1037, the `Ref` rule of 4.7) added its own
source rule, and three analyses implement them as name-keyed sets flattened to the root variable:
the surface pass (`yan-elab/src/lower/borrows.rs`, with the marks TEMPORARY, PART, SHADOWED and
ANCESTOR), the core checker (`yan-check/src/views.rs`) and the Lean model (`formal/YanCore`,
`Rhs.viewSrcs`, `StrView` only). Missed errors (#3162, #3141, #3139, #3048), over-rejections
(#3171, #3146 to #3154, #3448) and disagreements between the checkers (#3049, #3145, #3159) follow
from that. This RFC defines places, evaluation order, the type of a lent place, loans and origins,
and puts the analysis in one place, as R769 already did for moves (development law 12).

## Evidence

From the study, with sources there:

- Every language that lets a borrow be stored in data keeps the dependency on the value (Swift
  SE-0446 lifetime dependence, Carbon P8118 place sets) or in the type (Rust lifetimes, Polonius
  origins as sets of loans, Mojo origins), and checks it once. Move has a mechanised proof because it
  forbids references in structs, which yan allows (R1415).
- A reference that is read and written must be invariant: Swift `inout` takes the argument's exact
  type, Rust `&mut T` is invariant in `T`, Pierce, *Types and Programming Languages* 15.5.
- Python evaluates left to right, arguments in source order, and an assignment's value before its
  target; an augmented assignment evaluates its target once, before the value. The Rust reference
  also evaluates an assignment's value operand before its place operand.
- Swift SE-0176 begins an `inout` access after all arguments are evaluated, and Rust RFC 2025
  (two-phase borrows) activates `&mut` at the call, so `vec.push(vec.len())` is accepted.
- Rust treats a reborrow `&mut *a` as a loan on `*a`, not on the owner, so `split_at_mut` returns
  two references that never conflict; Tree Borrows (PLDI 2025) makes this parent and child
  structure operational. PART and ANCESTOR approximate it by hand.
- Churn: 83 closed and 25 open E402 and E414 issues on 2026-12-11; RFCs 0174 and 0179 each add a
  carrier rule.

Probes, interpreter and cranelift, main 56851d28, 2026-12-11 (programs in #3360 and #3374):

| program | yan today | Python order |
|---|---|---|
| `pair(b=tick("b"), a=tick("a"))`, then `tick("x") + tick("y")` | `12 7 ['a', 'b', 'x', 'y']` | `21 7 ['b', 'a', 'x', 'y']` |
| `xs[tick("idx")] = tick("val")` | `['idx', 'val']`, stores at index 1 | `['val', 'idx']`, stores at index 2 |
| `xs[tick("idx")] += tick("val") + 5` | `['idx', 'val']` | the same |
| `[tick("p"), tick("q")]` | `['p', 'q']` | the same |
| `push(&v, len(v))` | accepted, `[1, 2, 2]` | |
| `&x` with `x: int` to `var q: int \| None` | E201 | |
| narrowed `p: int \| None` known `int`, `&p` to `var q: int \| None` | E201 | |

So the study's "today's backends would change only for keyword arguments" is incomplete: a plain
assignment to a subscript also evaluates its target before its value. Augmented assignment already
evaluates its target once (#3489, fixed by #3514). The plain `&` case of #3374 is now rejected; the
list case and the narrowed case are what remain.

## Decisions

All five were decided under standing acceptance (#2437) on 2026-12-11, on the evidence above.
Options weighed for each are in the study; the alternatives rejected are named here.

### D1: a place and its evaluation

A place is a root binding (by binding id, not by name) and a path of projections: field, tuple part,
element `[i]`, slice `[a:b]`, and the target of a view. Evaluating a place runs its index and bound
expressions once, left to right, into temporaries, then accesses it. An augmented assignment
`p op= v` evaluates `p`'s place once, then `v`, then reads, applies `op` and stores (R457).

Rejected: leaving index evaluation to each lowering, which is how #3489 arose.

- Decision: accepted, 2026-12-11 (#3560)
- Row: lands with #3360

### D2: evaluation order and when an access begins

Python's order wherever it applies: the receiver, then arguments in source order (keyword arguments
as written), operands left to right, display and f-string parts left to right, and an assignment's
value before its target's place. An `&` argument's place is evaluated in that order, but its
exclusive access begins after all arguments are evaluated, just before the call (Swift SE-0176,
Rust two-phase borrows). Today's lowering changes for keyword arguments and for the target of a
plain assignment to a subscript.

Rejected: parameter order for keyword arguments (today's lowering; no source language an agent
writes uses it), and leaving the order unspecified (the backends already agree, so the spec would
only allow a divergence nobody wants).

- Decision: accepted, 2026-12-11 (#3560)
- Row: lands with #3360

### D3: a lent place has exactly its type

`&p` lends `p`'s declared type; the parameter's type must equal it (E201 otherwise), with type
parameters still inferred from it. A name narrowed by flow (`int | None` known to be `int`) lends
its declared place, and the narrowing ends at the call. This is the decision written in #3374 and
closes #3330 and #3348.

Rejected: covariant `fits` (lets the callee store a value the caller's type cannot hold), and
rejecting the narrowed case (the declared place is the one that exists).

- Decision: accepted, 2026-12-11 (#3560)
- Row: lands with #3374

### D4: loans and origins, inferred and never written

1. A loan is a place lent shared (a `View`, a `let` projection) or unique (`inout`, `MutView`),
   made at one program point.
2. Inside the checker every type that can hold a view carries an origin, a set of loans. Users never
   write one; `from x` on a function means the result's origin is the loans on the `from`
   arguments, as today. The S5 study and RFC 0174 rejected written lifetime or origin parameters;
   this keeps that.
3. Propagation is a typing rule, not a list of cases: building a tuple, `Option`, list, record, sum
   or closure unions its parts' origins; reading a field or element, matching, destructuring and
   copying give the result the whole's origin; storing into a container through `inout` adds the
   stored value's origin to the container's; instantiating a generic or closure parameter
   substitutes origins. R1415, R1416, R1433, R1435, R1037 and the `Ref` rule of 4.7 become
   instances. One origin per declared record or sum stays (RFC 0174 D6).
4. A view made from a view is a loan on the outer view's place, not on its root. A unique view is
   made only by lending a place uniquely, so two unique views held in distinct places never overlap,
   and tuple parts and nested splits need no marks.
5. An access to a place conflicts with a live loan when the places overlap (4.3's prefix and index
   rule, unchanged) and the modes conflict. A loan is live while a value whose origin holds it may
   still be read, decided on the binding-keyed control-flow graph of R961. A live loan on a place
   whose binding ends (scope or branch end) is E414, as is returning a value whose origin is not
   within the `from` loans.

Rejected: written lifetimes or origins (Rust, Mojo; against S5 and RFC 0174), and per-field origins
(RFC 0174 D6 kept one per record; revisit only with measured need).

- Decision: accepted, 2026-12-11 (#3560)
- Row: lands with #3561

### D5: one analysis, and the model to match

1. The analysis lives once in `yan-check` over Yan Core, with source spans for diagnostics. The
   surface pass in `yan-elab/src/lower/borrows.rs` retires, as R769 did for moves; a disagreement
   between elaboration and the check is an internal error.
2. `VTy` in the Lean model gains origins and the rules of D4. The reference semantics' view table
   (`St.views`) becomes a loan table whose entries a conflicting access invalidates; soundness says
   a well-typed module never reads an invalidated entry (progress and preservation, as Oxide does for
   Rust). T2 is restated on that semantics. `drt.py` gains generators for views in tuples, Options,
   lists and records.

The Right gate for #3561 is a differential run of the old checker against the new one on the
conformance suite, `bench/` and the S1 agent corpus; every program the old pass accepts and the new
one rejects is shown unsound or recorded.

- Decision: accepted, 2026-12-11 (#3560)
- Row: lands with #3561 and #3562

## What it costs

- Newly rejected, correctly: every shape in #3162, #3141, #3139 and #3048 (unsound today), and `&`
  of a narrower place to a wider parameter (#3374). The fix is to widen the declared type or pass a
  copy.
- Newly accepted: #3171 items 1, 2 and 4 and the false positives #3146 to #3154 and #3448.
- Behaviour change: keyword-argument side effects run in source order, and a plain assignment to a
  subscript runs its value before its index (D2).
- Unchanged: one origin per declared record, and no lifetime syntax.
- Effort: D1 to D3 are small. D4 and D5 are large; the Lean side is the largest (the model is about
  19,000 lines; Move's comparable proof, without references in structs, is about 39,000).

## Spec changes

Made by the implementing PRs, each with its rows and cases:

- 4.3 gains the definition of a place and its evaluation (D1), and when an `&` access begins (D2).
- The evaluation order (D2) is stated once, with the expressions it covers, and R478's f-string
  order becomes an instance of it.
- 4.1 states the type of a lent place (D3).
- 4.5 replaces the per-carrier source rules with loans and origins (D4); R1415, R1416, R1433, R1435
  and R1037 are restated as instances.
- 4.2's R769 paragraph extends to loans (D5).
