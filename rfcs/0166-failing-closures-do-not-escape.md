# 0166: A failure outside the type does not escape

- Status: accepted
- Research: this RFC (prior art below); the reproducers of #2670 and the probes in this RFC's PR,
  main 1a88e70, 2026-12-03; decision record #2684
- Rows: R1339, R1340

## Summary

A fail-transparent closure (4.6) fails with a fact the function that writes it keeps per local,
not with its type: a closure bound at a function type without `fail` whose `?` or `fail` raises.
RFC 0164 extended the same fact to an iterator that holds such a closure, and R1173 to an `Option`
that carries one. Every call that runs the closure is checked against that fact, so it is sound
only while the value stays in the function. Nothing stopped it from leaving: returned from a
function with `fail`, a closure or an iterator then fails in a caller that sees a plain function
or `iter` type, and the failure leaves a function without `fail` unchecked (#2670). This RFC says
that such a value may not leave the function, and how a failure is written so that it can.

## Prior art

- **Swift.** `rethrows` covers only a non-escaping closure parameter: the higher-order call throws
  when its closure does, as Yan's R1173. A closure that escapes is `@escaping` and its throwing is
  part of its type, `(Int) throws -> Int`, or `throws(E)` with typed throws (SE-0413). Converting a
  throwing closure to a non-throwing function type is a compile error ("invalid conversion from
  throwing function ... to non-throwing function type"), so a throwing closure cannot be returned
  or stored at a type that does not say so.
- **Kotlin.** An `inline` function's lambda may `return` from the enclosing function only while it
  is inlined; a lambda handed to an escaping context must be `crossinline`, which forbids the
  non-local return. Exceptions are unchecked, so a throwing lambda escapes untyped: the hole Yan's
  checked failures exist to close.
- **Scala 3, safer exceptions.** `throw` needs a `CanThrow[E]` capability that a `try` provides.
  Without capture checking, a closure that captures the capability and leaves the `try` (returned
  out of it, or held by a lazy collection's `map`) throws where nothing handles it; capture
  checking rejects the escape (Odersky, Boruch-Gruszecki, Brachthäuser, Lee and Lhoták, "Safer
  Exceptions for Scala", Scala Symposium 2021). Yan's per-local fact plays the
  part of the capture-checked capability.
- **Koka and effect systems.** A function value's type carries its effect row, `(int) -> exn int`;
  a function that returns one has it in its result type, and the effect is raised where the
  returned function is called (Leijen, "Koka: Programming with Row Polymorphic Effect Types",
  MSFP 2014). Effect polymorphism gives higher-order functions the transparency of R1173 without
  annotation, but a value that leaves carries its row in its type.
- **Rust.** `?` in a closure returns from the closure, so a failing closure returns `Result` and
  its failure is in its type, `impl Fn(i32) -> Result<i32, Bad>`; there is no transparent form.
- **Java.** A lambda cannot throw a checked exception through `Function`; it is refused, and the
  usual workaround wraps it in an unchecked exception that escapes untyped.

Every typed language lets a failing closure leave the scope that checks it only when its type
records the failure, and the ones whose closure types cannot record it refuse the closure or lose
the check. None infers the failure into the type behind the writer's back.

## Decisions

### D1: a failure outside the type does not leave the function

A local that carries a failure outside its type (4.6: a fail-transparent closure, an `Option` that
carries one, an iterator that holds one, and a local written from any of these, through a copy, a
move, an `if` or `match` result or a join point) may not leave the function that keeps the fact.
Returned, stored in a record, tuple or container, passed to a `sink` parameter or yielded, it is
a new error in the escape family of 4.5 and 4.6, reported at the use that lets it leave and
naming the failure, with a label at the closure. A use that passes the closure into a value that
keeps the fact (an `Option` for `key=`, an iterator, R1173, R1335) is not an escape: the new local
carries it, and its own escape is checked. The check runs where the fact is kept (the checker's
per-local binding, shared with the elaborator through `yan_core::failing`), so there is one
representation of "carries a failure".

Options weighed:

1. Infer the failure into the declared result type (`Callable[[int], int]` read as failing).
   Rejected: the signature then says something the writer did not write, callers and other
   packages see a type no surface prints, and the item hash changes with a closure's body.
2. Make the call of the enclosing function fallible with the closure's failure. Rejected: the
   closure fails later, at each call of it, and `else` on the call that made it handles nothing.
3. Recommended: refuse the escape with a named error (practice 13), as Swift refuses the
   conversion and Scala's capture checking refuses the escape, and point at the two fixes.

- Decision: option 3, under the standing acceptance (#2437), 2026-12-03; record #2684
- Row: R1339

### D2: a failure written in the type may leave

A closure bound at a function type with `fail` (`Callable[[A], R, fail(E)]` in Yan Agent,
`(A) -> R fail E` in Yan, `Fn(A) -> R fail E` in Yan Core) is not fail-transparent: its failure is
its type's, every call of it is a fallible call by that type, and it may escape. A closure that
handles its own failure fails with nothing and may escape too. An iterator has no type that
records a failure (RFC 0164 D1 rejected `iter[T, E]`), so one that holds a failing closure is
pulled where it is made (`collect`, a consumer, a `for` loop) and its result leaves instead.
Failing function types are E017 in this toolchain today (#2119), so until they land the fixes the
diagnostic gives are handling the failure inside the closure, or pulling the iterator.

- Decision: as proposed, 2026-12-03; record #2684
- Row: R1339

### D3: one spelling of a function-typed result with its own `fail`

In Yan, `fail` and `uses` after a function type belong to it (R464), so `f() -> (int) -> int fail
Bad` declares a function without `fail` that returns a failing closure. A function whose result
is a function type and that has its own `fail` or `uses` writes the result in parentheses,
`f() -> ((int) -> int) fail Bad`, and the projection prints it so; a function type whose result
is a function type does the same before its own clauses. Before this RFC the projection printed
the Yan Agent `def f() -> Callable[[int], int] fail Bad` without the parentheses, which reads back
as a different tree. Yan Agent needs no change: the closure's failure is inside the brackets,
`Callable[[int], int, fail(Bad)]`, and the function's after them.

- Decision: as proposed, 2026-12-03; record #2684
- Row: R1340

## Spec changes

4.6, the fail-transparent closures paragraph: D1 and D2. 15.2, the factorings paragraph: D3. 25:
the new code.
