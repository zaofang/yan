# 0250: One method name from two traits

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs of #4804 and what other languages with
  traits, protocols or interfaces do.
- Rows: R1611, with its conformance cases in the same PR (case with row, #1025).

## Summary

A type may get a method `go` from two traits. 17.2 calls two functions of one name at one step E250, and
the compiler gives no error: `x.go()` runs the method of one of the two impls. This RFC says where the
error is.

## Evidence

- **What main does (#4804, c5730528).** With `impl A for P` and `impl B for P`, `p.go()` runs the method of
  the impl that is written last. With `x: T` and `T: A + B` it runs the method of the first bound. The
  signature that the compiler keeps is the last one too, so a first impl with another signature is checked
  against the wrong one.
- **What already works.** `use_a[T: A](x: T) = x.go()` runs `A`'s method and `use_b[T: B]` runs `B`'s, on
  every backend. Yan Core's `A.go(let p)` and `B.go(let p)` do too.
- **Prior art.** Rust lets a type have both and reports the call that names neither (E0034). Swift reports
  an ambiguous use at the call where two protocol extensions give one. In Kotlin and Java the class must write one method that serves both, and in
  C# a class can write each apart, which a call then reaches through the interface only.

## Decision

1. At the second definition, as for two functions of a module (R469). A type could then never have both
   traits, though each may come from another package, whose authors cannot know of each other.
2. At the call that does not say which it means (recommended). The impls stay legal, and so does every call
   through a bound on one of them.
3. No error, and a fixed order. It is what happens today, and adding an impl changes what a call runs.

Option 2, as recommended. 17.2 says that a dependency that adds a function never changes a call in another
package, which rules out option 3. Under option 1 a dependency that adds an impl could break a package that
never calls the method; under option 2 only a call that has become ambiguous is an error.

The same holds for a type parameter with two bounds, for a trait and its supertrait, and in Yan Core for
`P.go(let p)` and a bare `go(let p)`, which name no trait. Two traits are one where a bound reaches the same
trait twice.

A program says which trait it means through a bound, `use_a[T: A](x: T) = x.go()`, or a `dyn A`; Yan Core
writes `A.go(let p)`. A spelling for that in Yan and Yan Agent is new syntax and has its own issue (#4808).

- Decision: standing acceptance (#2437), 2026-12-31
- Row: R1611

## Spec changes

- 17.2: the sentence on E250.
- 25: E250.
