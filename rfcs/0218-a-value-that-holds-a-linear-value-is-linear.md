# 0218: A value that holds a `@linear` value is linear

- Status: accepted (2026-12-25, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is the runs below, at main `03db1d76`, the
  spec's own rules on `@linear` values, copies and generic code, two probes of the rules not
  chosen, and the literature on linear and substructural types.
- Rows: R1533 (D1), R1534 (D2), R1535 (D3), with their conformance cases in the same PR (case
  with row, #1025).

## Summary

`yan check` knows a `@linear` value by its type's attribute, and by an instance of a generic sum
whose field is `@linear`. A record that holds one without the attribute, a tuple, a non-generic
sum, a generic record's instance, a list of them and a type parameter given a `@linear` type are
all read as ordinary values, so they are copied and dropped with the `@linear` value inside
(#4299). This RFC makes a record, sum, newtype or tuple that holds a `@linear` value linear
itself (D1), makes a copy of any value whose copy reaches one E428, the elements of a list or
other container included (D2), and has a call that gives a generic body a type that holds one
learn from the body whether it copies or drops a value of that type (D3).

## Evidence

- **What main does.** Each program passes `yan check` at `03db1d76`; those with a `main` run
  with exit 0 on the interpreter, cranelift and `--ub`. `Handle` is `@linear`, `close` takes it
  `sink`, `Pair` is a plain record `{ h: Handle, n: i64 }`.

  | Program | Result on main |
  | --- | --- |
  | `let q: Pair = copy p` | accepted; both pairs dropped with their handles unclosed |
  | `let p: Pair = Pair { h: h, n: 1 }`, never consumed | accepted |
  | `Box[Handle]` for `record Box[T] { v: T }`, never consumed or copied | accepted |
  | `Tuple(Handle, i64)` copied or never consumed | accepted |
  | `sum Held { One { h: Handle }, Zero }`, never consumed | accepted (`Slot[Handle]` for a generic sum is E412) |
  | `copy xs` of `xs: List[Handle]`; Yan Agent `xs.copy()`, `ys.extend(xs)` | accepted |
  | `fn f(sink p: Pair) ensures ok(let old_p)` | accepted |
  | `dup[Handle](let h)` with `dup[T](let x: T) -> T` returning `copy x`; both handles closed | accepted, runs |
  | `check[Handle](sink h)` with `check[T](sink x: T) ensures ok[T](let old_x)` | accepted, runs (the snapshot is dropped unconsumed) |
  | `std.list.get[Handle](let xs, let 0)` | accepted |
  | `match o` on a local `o: Option[Handle]`, the arm binding the handle and closing it | E412 on `o`: a `match` never consumed its scrutinee |

- **Why.** `copies_linear` and `owns_linear` (`yan-check`) read `is_linear`, which looked at the
  type's own attribute and at a generic sum's substituted fields, and `linear_fields`, which
  looked only at fields whose type carries the attribute. A copy of a place checked the place's
  own type the same way. A generic body is checked once with its type parameters as plain types
  (10.1), and nothing asked at its calls whether the type argument was `@linear`.
- **The spec.** R443 says a `@linear` value is consumed exactly once by a `sink` function. R1483
  makes a copy of a `@linear` value E428 "whether the value is a local, a field, a list item or a
  tuple part", and R816 already makes a closure that captures one `@linear` itself: the spec
  treats a value that holds a `@linear` one as holding the obligation. Partial moves let fields
  leave a `@linear` record (4.2), and the flow analysis consumes a record when all its linear
  fields are taken out (RFC 0054). 10.1 checks generic code once and monomorphizes it per
  instantiation; R1040 and `inst.rs` already decide a fact about a type parameter (Send) at each
  call that instantiates it, and R1530 already reads a callee's body with one of its parameters
  seeded `@linear`.
- **What the rules change.** With D1 to D3, `yan check` of the 239 `.yn`, `.yag` and `.yir` files
  of `selfhost/`, `examples/` and the std library reports the same diagnostics as main, and the
  2,426 conformance cases give per-case results identical to main on the interpreter (2,415
  pass, the same 11 fail). `@linear` appears in none of std, `selfhost/` or `examples/`.
- **What the rules not chosen change.** A probe that reads every type parameter of every body as
  possibly `@linear`, so that a generic body may neither copy nor drop a value of one without a
  bound (option 1 of D3), adds 38 E428 and 67 E412 in 30 of those 239 files, most in std bodies
  the elaborator carries into a module (`std.slices.repeat`, `concat`, `fold`, `std.list.fold`,
  `enumerate`, `zip`, `sum`), and changes 187 conformance cases.
- **Prior art.** Substructural type systems forbid an unrestricted value from containing a linear
  one (Walker, "Substructural type systems", in *Advanced Topics in Types and Programming
  Languages*, 2005, the containment rule), and Austral states it as its universe rule: a record
  or union that contains a linear type is linear. Rust's `Copy` is structural (a type is `Copy`
  only if every field is) and `Clone` for `Vec<T>` needs `T: Clone`, so a container of
  non-copyable values cannot be duplicated. For generics Austral gives each type parameter a
  universe (`Free`, `Linear` or `Type`), and a parameter in `Type` is linear in the body; Rust
  and Hylo need a bound (`T: Clone`, `T: Copyable`) to copy a value of a parameter. Linear Haskell
  puts the multiplicity on the arrow instead (Bernardy et al., POPL 2018). Parametricity
  (Wadler, "Theorems for free!", FPCA 1989) says what a generic function can do with a value of
  a type parameter from its type alone: a function whose result holds values of `T` and whose
  only arguments holding `T` are borrowed must have copied them.

## Decisions

### D1: a record, sum, newtype or tuple that holds a `@linear` value is linear

A record or a newtype whose field, a sum whose variant's payload, and a tuple whose part holds a
`@linear` value at the instance's type arguments is linear itself, with the rules of a `@linear`
type: it is consumed exactly once (E412), a copy of it is E428, taking its fields or tuple parts that
hold one out consumes it (5.4), a `match` arm whose pattern binds every part that holds one
consumes it there (an arm that leaves one to `_` or `..` consumes nothing), and it has no `Drop`
(E421). A session's `recv` result, a sum carrying the next endpoint, is consumed this way. A recursive type ends the walk where it meets
itself again. A built-in or std container (`List`, `Map`, `Set` and the like) is not linear for
consumption: whether one still holds an element is a run-time fact, so a static E412 on every
`List[Handle]` would refuse every program that empties one; D2 covers its copies.

Options: (1) make holding contagious, as Austral and the containment rule do (chosen); (2)
require the attribute on every type that holds a `@linear` value, E-something otherwise. Option 2
gives the same programs a second spelling, does not cover tuples or a generic record's instances,
whose holding depends on the arguments, and needs a new diagnostic. Option 1 extends what main
already does for a generic sum's instance to every declared type.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1533

### D2: a copy of a value whose copy reaches a `@linear` value is E428

A copy reaches what the value holds through D1 and the elements of a built-in or std container,
at any depth: `copy xs` of a `List[Handle]`, of a `Pair`, of a `Map[str, Pair]`, a `let` capture
of one and an `old_p` snapshot of one (R1523) are E428, as R1483 has a copy of a `@linear` value.
A view or an arena reference duplicates nothing when it is itself copied, so a `let` capture of
a `View[Handle]` is not E428, while `copy v` of it, whose result is the owned list (4.2), is.

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1534

### D3: a generic body given a `@linear` type is read for what it does with it

Options: (1) a type parameter may be `@linear`: a body may not copy or drop a value of one
unless a bound or a universe says it is free (Austral's `Type`, Rust's `Clone`, Hylo's
`Copyable`); (2) the call decides from the body, as R1530 decides for a hidden `@linear`
closure and R1040 decides Send (chosen).

Option 1 is the most explicit, but Yan has no copy bound, and the probe above shows that std's
own generic bodies copy and drop values of their type parameters in 105 places a program reaches,
with 187 conformance cases changed; it is a new trait or kind, in three surfaces and std's
signatures. Option 2 changes no existing program: a generic body is still checked once, with its
type parameters holding nothing `@linear`, and a call that gives a parameter a type that holds a
`@linear` value (D1, D2) asks the body, checked once more with that parameter `@linear`, what it
does with a value of it. Where the body copies one the call is E428; where it leaves one
unconsumed the call is E412, for a type argument that is linear by D1. A body that only moves
values of it, into its result, a record, a list or a `sink` call, takes the type. Recursion is
read as keeping the value until a path shows otherwise. Functions and methods of the module are
read this way, std's bodies the elaborator carries into the module among them. A std function
with no body in the module is read from its signature by parametricity: one whose result holds
the type argument's values while only its `let` parameters hold or show any (a view shows its
elements) copies them (E428, as `std.list.get` and `std.list.of_view`), and one that takes a `@linear` value `sink` and gives none back by its result or
an `inout` parameter drops it (E412).

- Decision: standing acceptance (#2437), 2026-12-25
- Row: R1535

## Spec changes

- 4.2: the E428 sentence names a value that holds a `@linear` value (R1534) and a call of a
  generic body that copies one (R1535).
- 5.4: after the E412 sentence, a value that holds a `@linear` value is linear (R1533).
- 10.1: after "checked once", what a call learns of a generic body given a `@linear` type (R1535).
- 25: E412 and E428 name the new cases.

## Not in this RFC

- A built-in or std container that still holds a `@linear` element when it is dropped, by its
  owner's scope, `std.list.clear` or an index assignment, is not caught: it needs a run-time
  check or a consuming iteration, as Austral's linear containers have.
- A call through a bound, through a function value or on a `dyn` value, and a trait's default
  body, names no one body at the call, so D3 does not read it.
- `impl[T] Drop for Box[T]` meets `Box[Handle]` only at an instance; D1's E421 sees only a
  for-type that holds a `@linear` value as written.
- A catch-all `_` arm is read as leaving the value's `@linear` parts, even where only variants
  without one remain, so it is E412; listing those variants is the fix.
- As with R1530, a change to a generic body can turn a type parameter that takes a `@linear`
  type into one that does not, which breaks a caller; `yan semver` does not report it yet.
