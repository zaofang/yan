# 0180: Parameters that pass sources through

- Status: accepted
- Research: the corpus scan and probes in this RFC's PR at main e0da6af, 2026-12-11 (#3299)
- Rows: R1434

## Summary

R1416 lets a function return a closure that captures views `from` its parameters, and the caller
keeps those arguments borrowed until the closure's last use. Nothing says what a call does with such
a closure, or with a view, when it is passed to a parameter whose type does not show a view: a
closure parameter `f: Callable[[int], int]` or a type parameter `x: T`. On main c8b8ad6 the
compiler followed nothing through such a parameter, so this program was accepted and printed a
stale `3` after the list was cleared (cranelift and machine read past the cleared list, #3299):

```
def identity(f: Callable[[int], int]) -> Callable[[int], int]:
    return f

def adder(s: View[int]) -> Callable[[int], int] from s:
    return lambda i: s[i] + 1

pub def main() uses io:
    xs = [1, 2, 3]
    h = identity(adder(xs))
    xs.clear()
    io.print(f"{h(1)}")
```

This RFC closes the hole at the caller, as R1415 does for records and R1335 does for a failing
closure that a user function's iterator holds: an argument passed at such a parameter lends its
sources to whatever the call returns or stores that can hold it.

## Prior art

- **Parametricity** (Reynolds 1983; Wadler, "Theorems for free!", 1989). A function polymorphic in
  `T` can only return or store values of type `T` that it was given; it cannot make one. So a
  `T`-typed result or store is, conservatively, one of the `T` arguments, and the argument's
  sources are the result's. The caller can apply this without looking at the body.
- **Rust.** A generic `fn ident<T>(x: T) -> T` called with `&'a [i32]` returns `&'a [i32]`: the
  lifetime is part of the type argument and is substituted at the call. A `Box<dyn Fn() + 'a>`
  passed to `fn id<F>(f: F) -> F` keeps its `'a`. The caller-side reading here is the same
  substitution without lifetime syntax.
- **Swift** (SE-0103 `@escaping`, SE-0446 non-escapable types) and **Scala capture checking**
  (Odersky et al. 2021; Osvald et al., OOPSLA 2016, second-class values) ask the callee to declare
  whether a function argument escapes. That is options 1 and 2 below.
- **Yan.** R1335 already treats a failing closure passed to a user function that returns an `iter`
  as held by that iterator, decided at the caller from the signature alone.

## Decisions

### D1: an argument at a closure or type parameter lends its sources to the call's result

Options (#3299): (1) the parameter borrows its argument's sources, and returning or storing the
parameter needs `from f`, as a view parameter does; (2) a closure that carries sources may not be
passed to a closure parameter that escapes, and the callee's signature says which parameters
escape; (3) the call lends the argument's sources to the result when the result type can hold
them, with no annotation.

Evidence. A scan of the 2480 Yan Agent and Yan files under `conformance/`, `examples/` and `std/` at
main e0da6af found 85 user functions with a closure or type-parameter parameter; 50 of them return
or store that parameter (46 through a type parameter, 4 through a closure). Options 1 and 2 would
reject all 50 until annotated, including the lead-owned case
`conformance/yag/fail/failure/e426_failing_iterator_escapes.yag`, and option 1 cannot annotate a
`sink` closure parameter. Option 3 newly rejects none of the 2067 conformance cases and none of the
747 difftest programs, and needs no new syntax. Its cost is imprecision in one direction: a result
that could hold the argument but does not (a closure built from `f` that never calls it) keeps the
argument's sources borrowed, a conservative E402.

The parameters that pass sources through are those whose type does not show what they hold:

- a bare closure type (a function type, directly or inside a `List`, `Set`, `Option`, `Dict`,
  `Result`, tuple or union, but not inside a declared record, which R1416 already checks in the
  callee), whose argument passes into a result that can hold a value with sources;
- a type that mentions a type parameter `T`, whose argument passes into a result that mentions `T`
  where the parameter yields `T` (a closure's result position counts, its parameter positions do
  not, so `sort_by(xs, key: Callable[[T], K])` lends nothing to a `List[T]` result), and into any
  result that can hold a closure.

The sources lent are those the argument already carries (a view, a closure from R1416, a record from
R1415), not a new borrow of the argument. Std functions are left to their own signatures.

- Decision: option 3, under standing acceptance (#2437), 2026-12-11.
- Row: R1434

### D2: and to each `var` argument that can hold them

A function can also store such an argument into a `var` parameter
(`def register(var hs: list[Callable[[int], int]], f: Callable[[int], int]): hs.append(f)`). By
the same rule, the argument lends its sources to each `var` argument of the call whose type can hold
it, and the caller's binding keeps them until its last use, as a store into the value does under
R1415. A store into the caller's own `var` parameter that outlives the function is E414.

R1433 (RFC 0179) is the callee's half of the same hole: there, a value that a parameter's type shows
borrows (a view) may not be stored through another parameter at all. D2 covers the parameters whose
type shows nothing, which the callee cannot check, at the caller.

- Decision: as proposed, under standing acceptance, 2026-12-11.
- Row: R1434

## Spec changes

4.5 gains a bullet after R1415 for D1 and D2. 4.6's R1416 bullet points to it for closures.

## Non-goals

A closure passed to a `sink` parameter that captures a view is an escape under 4.6 and E406; that
check is a separate gap (#3299 follow-up). Std adapters that hold a closure (`filter`, `map`) keep
their own rule.
