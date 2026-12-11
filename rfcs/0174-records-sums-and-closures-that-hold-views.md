# 0174: Records, sums and closures that hold views

- Status: accepted
- Research: [S5, stored borrows](../docs/research/2026-12-01-stored-borrows.md) (#2439), bench
  `bench/s5/` at main 17d8a76, 2026-12-01; the probes in this RFC's PR at main 76763eb,
  2026-12-10
- Rows: R1415, R1416

## Summary

4.5 says that "any type that contains a view (tuple, `Option`, `List`, sum, record, closure,
iterator adapter) is second-class and carries the view's sources", and 4.6 forbids an escaping
closure to capture a view. The S5 study recommended keeping views second-class, rejecting lifetime
or origin parameters, and specifying the narrow form that sentence implies: a declared record, sum
or closure that holds a view is second-class, its sources are the union of its parts', and it is
returned `from` them (#2445). Records, sums and generic containers that hold views already check
and run on the interpreter and Cranelift at main 76763eb; this RFC writes their rule down (R1415). Closures
did not: a closure that captured a view of a `from` parameter was E406 even when returned `from`
it, and a closure that held a view of a local, bound to a name first, could be returned and crashed
native code. R1416 allows the first and rejects the second.

## Prior art

- **Swift.** A `~Escapable` struct may store nonescapable fields and is itself nonescapable;
  generic types are conditionally escapable (SE-0446). Dependencies are declared on the producing
  function (`@lifetime(borrow x)`), several on one result make it depend on all of them, and there
  are no lifetime names on types. "Escaping closures cannot capture nonescapable values" (SE-0446).
- **Hylo.** Remote parts: a projection's result depends on its arguments, with no names; values
  that hold remote parts are not storable beyond them.
- **Carbon P8118.** Pointer sources are place sets inferred inside a function and declared only at
  signatures and type definitions.
- **Rust and Mojo.** Lifetime or origin parameters on types and closures. Rejected by the S5 study:
  decision log 26, 16.7% of Rust compile errors are ownership or lifetime errors with a third left
  unfixed by feedback, and T2 would need a new proof architecture.

## Decisions

### D1: second-class by its fields, with no marker

A record or sum (a Yan Agent class) with a `View`, `MutView` or `StrView` field, directly or through
a tuple, `Option`, `List` or another such type, is second-class. Nothing on the declaration says
so. Options: a marker on the type (Swift's `~Escapable`), or inference from the fields. Inference:
the field types already say it, the archived v0.3 text did the same (`spec/archive/v0.3.md:572`),
and a marker would be one more fact to keep in step with the fields (practice 12).

- Decision: inferred from the fields, under standing acceptance (#2437), 2026-12-10.
- Row: R1415

### D2: one source set per value, fixed at construction

The value's sources are the union of the sources of the views it is built from, computed at
construction. A field read, a `match` binding and a copy borrow the same sources. This is the per-
value source set #2444 introduced and the place sets of Carbon P8118.

- Decision: as proposed, under standing acceptance, 2026-12-10.
- Correction (2026-12-10, #3265): a later store into the value (a field assignment, an element
  store or a method that stores its argument) adds the stored value's sources and keeps the
  construction-time ones, as the checker does; sources are not tracked per field, so none is
  dropped. The set is taken at construction and grows, not fixed.
- Row: R1415

### D3: returned `from` its sources

A function returns such a value only `from` the parameters its views borrow, as it returns a view:
`def first(s: View[int]) -> Tok from s`, `from a, b` for several. One built from a view of a local
is E414.

- Decision: as proposed, under standing acceptance, 2026-12-10.
- Row: R1415

### D4: generic containers are second-class at the arguments that hold a view

`Option[Tok]` and `List[Tok]` are second-class because `Tok` is, and `List[int]` is not. This is
4.5's existing rule for `Option` and `List` of a view, applied to a type that holds one, and
Swift's conditional `Escapable`.

- Decision: as proposed, under standing acceptance, 2026-12-10.
- Row: R1415

### D5: a closure may be returned `from` the views it captures

A function may return a closure that captures views when everything each captured view borrows
(directly, through a slice, or through a record that holds one) is a parameter its `from` clause
names. The closure is second-class like a view and carries the sources of the views it captures;
the caller treats the `from` arguments as borrowed until the closure's last use (E402). A returned
closure that captures a view of another parameter or of a local stays E406; a returned value that
holds a closure borrowing a local, or a parameter the function's `from` does not name, is E414.

Options: keep every view capture in an escaping closure E406 (Swift's rule), or allow it under
`from`. Allowing it: the closure is the lending adapter of the study's benchmarks written as a
function value, the `from` clause already names what the caller lends, and the check is the one a
returned view gets. A closure bound to a local before it is returned borrows what its captures
borrow, which closes a native use-after-free found while probing: `f = lambda i: v[i]` over a view
`v` of a local list, then `return [f]`, checked clean and crashed with a segmentation fault under
Cranelift.

- Decision: allowed under `from`, under standing acceptance, 2026-12-10.
- Row: R1416

### D6: sources are not tracked per field

A value built from views of `a` and `b` keeps both borrowed until its last use, whichever fields are
read. Per-field tracking would need field-indexed source sets in every pass that reads them and in
the formal model; Swift resolves the same case the same way (all dependencies apply).

- Decision: not tracked per field, under standing acceptance, 2026-12-10.
- Row: R1415

## Spec changes

- 4.5: a bullet for R1415 (D1 to D4, D6).
- 4.6: the escaping-closure bullet names the R1416 exception, and a bullet for R1416 (D5).

## Not in this RFC

The Yan Core checker (`yan check` on `.yir` text) and the Lean model do not yet check view captures
of closures: a Core function without `from` that returns a closure over a view parameter, and a
write to a `from` argument while such a closure is live, are accepted there. The surface checks
above reject both before lowering. The gap is #3253.
