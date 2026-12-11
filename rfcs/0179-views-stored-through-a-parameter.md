# 0179: Views stored through a parameter

- Status: accepted
- Research: [S5, stored borrows](../docs/research/2026-12-01-stored-borrows.md) (#2439); the probes
  in this RFC's PR at main 1fdb552, 2026-12-10 (#3163)
- Rows: R1433

## Summary

4.5 says a view "MUST NOT be stored in a record, container or closure that escapes" (E414). A
container the caller passes `inout`, or the list under a `MutView` parameter, outlives the call, so
what is stored there escapes; a value that borrows a local of the function is already E414 there.
A value that borrows another parameter was still accepted:

```
def keep(var out: list[View[int]], a: View[int]) -> None:
    out.append(a)
```

After `keep(&out, xs)` the caller's `out` holds a view of `xs`, but nothing in `keep`'s signature
says so, so the caller could append to `xs` and then read the stale view through `out`. Both
checkers accepted this (#3163).

## Prior art

- **Rust.** The store is legal only when a lifetime parameter ties the two references,
  `fn keep<'a>(out: &mut Vec<&'a [i32]>, a: &'a [i32])`; without it, borrowck rejects it
  ("lifetime may not live long enough").
- **Swift.** A nonescapable value stored into an `inout` parameter needs a lifetime dependency
  on that parameter (`@_lifetime(out: copy a)`, still experimental after SE-0446); without one the
  compiler reports that the value escapes its scope.
- **Hylo.** A projection cannot be stored anywhere that outlives the access that produced it.
- **S5 study (#2439).** Rejected lifetime or origin parameters on Yan's types; dependencies are
  declared only on a producing function's result, with `from`.

## Decisions

### D1: a value that borrows another parameter, stored through a parameter, is E414

Options: (a) reject the store; (b) let a `from` clause on the `inout` parameter name the parameters
whose views it may keep, so the caller sees the link, as Swift's lifetime dependency does; (c) leave
it. (c) is unsound. (b) adds a second place where dependencies are declared, which the S5 study
weighed against, and needs the caller-side checks of R1416 for parameters as well as results. (a)
keeps one place for dependencies, the result's `from`: a function that hands back views of a
parameter returns them (`-> list[View[int]] from a`), which 4.5 already allows. (a) can be relaxed
by a later RFC that adopts (b); the reverse would break programs.

The rule covers a place whose type can hold a view; a channel's payload is checked as a sent value
(E415), not here.

- Decision: (a), under standing acceptance (#2437), 2026-12-10; recorded in #3319.
- Row: R1433

## Spec changes

4.5 (Second-class).
