# 0207: A callable parameter's failure is its type's

- Status: accepted (2026-12-24, under standing acceptance #2437; issue #2119)
- Research: no study (no Claude Doc). The evidence is the code reading and runs below, at main
  `f12f9f83`, and the precedent of other languages with typed failures.
- Rows: R1505 (D1), R1506 (D2), with their conformance cases in the same PR (case with row,
  #1025).

## Summary

RFC 0109 D3 says that a closure passed to a callee and called there is "a call under D1 whose
failure type is the closure's, which is why the callee needs no annotation". Its rows say less: a
direct call is fallible when the closure is bound by `let` (4.6), and a closure's failure is never
taken from the caller. Issue #2119 reads D3 as a promise that a callee may handle the failure of a
plain parameter, `def c(f: Callable[[int], int], x: int) -> int: return f(x) else e -> e.code`,
which is E201 today. This RFC decides that it may not: a callee handles a closure's failure only
when the parameter's type writes it, `Callable[[int], int, fail(Bad)]`, a form Yan Agent's grammar
has (13.2, `callsfx`) and 4.6 already gives a meaning to, but the toolchain refused with E017. It
also fixes the typing rules such a type needs, which the spec does not state.

## Evidence

- **What D3 is about.** `yan-opt/src/failinst.rs` instantiates a callee per failing closure it is
  given, so that the closure's failure passes up out of the higher-order call (R1173) on native
  code. That is propagation. Nothing in the callee is checked per instance: elaboration and the
  Yan Core checker check a body once against its signature. D3's sentence explains why
  propagation needs no annotation; it does not say the callee handles the failure.
- **Why the callee cannot handle it without the type.** `else e -> e.code` needs a type for `e`
  to read `code`. A plain parameter has none: one caller passes a closure failing `Bad`, another
  a closure that cannot fail, another one failing `Worse`, and the body would be well typed for
  the first only. Typing it per instance is elaboration after instantiation (C++ templates):
  errors in a callee would depend on its callers, a signature would no longer say what a call
  can do (20.6 compares signatures), and the failure would be taken from the caller, which
  RFC 0109 D2 rules out.
- **What other languages with typed failures do.** Swift's typed throws (SE-0413) spells a
  closure parameter's failure, `(Int) throws(Bad) -> Int`, and a callee that catches it catches
  that type; `rethrows` and a generic `throws(E)` only pass it on. Rust spells it in the bound,
  `F: Fn(i64) -> Result<i64, Bad>`. Java's checked exceptions must be declared on the functional
  interface to be caught as such. Koka and Effekt put effects in the parameter's type and a
  handler in the callee needs the effect named. None infers a handled failure from a caller.
- **The spec already has the form.** 13.2 has `Callable[[..], R, fail(E)]` (R373) and Yan's
  `(A) -> R fail E`; 4.6 (R1339) says a closure bound at such a type "is not fail-transparent:
  its failure is its type's, each call of it is a fallible call, and it may escape". Yan Core
  has `Fn(let A) -> R fail E`, and the interpreter, the machine and Cranelift ran a hand-written
  Core program with a parameter at that type, `try f(let x)` and `f(let x)?`, correctly at
  `f12f9f83`. Only elaboration refused it (`E017.callable_types_fail`, `yan-elab/src/lib.rs`).
- **What the spec does not say.** Whether a value that cannot fail, or fails with fewer members,
  may stand where a failing type is expected; what a lambda at such a type does with its `?`;
  and whether a failing value may stand where a plain type is expected. The Yan Core checker
  accepts a plain `Fn` where `Fn .. fail E` is expected, and checked `?` inside a closure only
  against the enclosing function, so a lambda at `fail(Bad)` raising `Worse` passed every check
  and failed with a member its type does not admit.

## Decisions

### D1: a callee handles a closure's failure only through its parameter's type

A call of a value at a callable type without `fail`, a parameter included, is not a fallible
call, whatever closure a caller passes: `else`, `try` and a binding at a `Result` type on it are
E201, as for any other value that is neither a fallible call nor a `Result` (14.1). The closure's
failure stays the higher-order call's (R1173), and per-closure instantiation carries it there. A
callee that handles the failure writes it on the parameter's type, `Callable[[A], R, fail(E)]`,
and each call of the parameter is then a fallible call with `E`. This is how RFC 0109 D3 reads.

Options weighed:

1. The parameter's type writes the failure (recommended). Uses the form the grammar and 4.6
   already have; the callee is checked once; every language above does this.
2. Elaborate the callee per closure after instantiation. The issue program would check, but the
   callee's errors move to its callers, a non-failing instance makes the handler ill-typed, and
   the failure is taken from the caller against RFC 0109 D2.
3. An inferred failure parameter on the callee (effect polymorphism). Propagation is already
   R1173; handling still needs a bound to type `e`, so this is a new generic feature with no use
   case yet. It can come later as its own RFC without changing D1's programs.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; 2026-12-24)
- Row: R1505

### D2: fitting and lowering a failing function value

The failure of a function type is covariant, as its result is: a value that cannot fail stands
where any callable type of its shape is expected, one failing with `E` stands where the type's
`fail` admits each member of `E`, and one with `fail` where a type without `fail` is expected is
E201. A lambda bound at a callable type with `fail` fails with that failure: its `?` passes up
into it with the injection and `From` rules of a function's `fail` (E310, E313), checked in Yan
Core for every surface, and a module function with `fail` named as a value there is the lambda
that passes its failure up.

Options weighed:

1. Covariant, with the lambda failing at its type (recommended). The subtyping 4.6 states for
   `par` and `once` (results covariant) applied to the failure; what Yan Core's checker already
   accepts; a lambda's `?` is checked where it is written.
2. Invariant failure. A callee taking `fail(Bad | Worse)` could not be given a closure failing
   `Bad`, nor a total one, with no gain: a caller handling more members than raised is sound.
3. Infer a lambda's failure at such a type from its body, as for a fail-transparent one. Its
   type already says it; a raise outside the type would then escape with no error.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; 2026-12-24)
- Row: R1506

## Spec changes

- 4.6, the fail-transparent paragraph: D1 and D2 after the sentence of R1339 on a closure bound
  at a function type with `fail`.
- 14.1: the list of fallible calls names a call of a value at a callable type with `fail`.
- 25: no new code. E201, E310 and E315 apply as listed.
- Conformance: a run case for handling, a `Result` binding and `?` on a parameter at a failing
  callable type, with a lambda, a total lambda, a named function and a union failure; the same
  on Yan; fail cases for E201 on a plain parameter (the #2119 program), E201 for a failing value
  where a plain type is expected, E310 for a lambda raising outside its type and E315 for a bare
  call; and a `ub/` case running the run case's shapes on the machine.
