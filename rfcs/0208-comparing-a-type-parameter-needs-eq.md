# 0208: Comparing a type parameter needs `Eq`

- Status: accepted (2026-12-24, under standing acceptance #2437; issue #2140 item 1; D3 issue
  #4249); D2 deferred
- Research: no study (no Claude Doc). The evidence is the runs below, at main `3107c0b0` (D1,
  D2) and `758e0985` (D3), and the rule of other languages with type classes or traits.
- Rows: R1507 (D1), with its conformance cases in the same PR (case with row, #1025).

## Summary

10.3 says that comparison resolves to `Eq` and `Ord`, and the supertrait rules (RFC 0112) say
that a value of a bounded parameter calls the functions of the traits its bounds reach. The
elaborator checks the `Ord` half: `<` on a value of a type parameter without a bound reaching
`Ord` is E221. It never checks the `Eq` half: `==`, `!=`, `in` and `not in` compare a value of
any type parameter, bounded or not. So `T: Ord` satisfying `Eq` (the std supertrait of #2140
item 1) has no effect a program can see through `==`: in the run case written for it,
`same[T: Keyed](x: T, y: T) -> bool = x == y` still runs, with the same output, when `Keyed`
lists no `Ord`. This RFC makes generic code check its comparisons against its bounds, as it
checks `<`, and records the wider question of records and sums without `Eq` for later.

## Evidence

- **What main does.** At `3107c0b0`, `g[T](a: T, b: T) -> bool = a == b` and
  `h[T: Hash](a: T, b: T) -> bool = a == b` are accepted and run; `o[T: Eq](a: T, b: T) -> bool
  = a < b` is E221 (`T does not implement Ord`). `x in xs` with `xs: List[T]` and `T` unbounded
  is accepted. A record with no `Eq` compares with `==` (`H(v: 1) == H(v: 1)` prints `True`),
  while passing it at an `Eq` bound is E221.
- **Other languages.** Rust: `fn f<T>(a: T, b: T) -> bool { a == b }` is E0369 until
  `T: PartialEq`; `Ord: Eq + PartialOrd`. Haskell: with the signature `f :: a -> a -> Bool`,
  `f a b = a == b` is "No instance for (Eq a)"; `class Eq a => Ord a`. Swift: `a == b` on
  `T` is "binary operator '==' cannot be applied to two 'T' operands" until `T: Equatable`;
  `Comparable: Equatable`. Each checks a generic body once, against its bounds, and none
  compares a parameter structurally.
- **What a check would change.** A probe of D1 (a type parameter compared by `==`, `!=`, `in` or
  `not in`, alone or inside a list, view, set, tuple, option, result or map) changes the
  result of no conformance case: 2,364 cases on the interpreter, per-case results identical to
  main (2,349 pass, the same 15 fail). `yan check` of the 204 `.yn` and `.yag` files of the std
  library, `selfhost/` and `examples/` reports the same diagnostics as main. A probe of D2 (a
  record, sum or newtype without `Eq`) changes 10 existing cases, listed under D2.
- **What the elaborator knows.** `Globals::implements` already answers `Eq` for a parameter
  through its bounds and their supertraits (R1212, R1217) and for the built-in types; the
  containers above compare element by element, so a parameter inside one is compared too.

## Decisions

### D1: `==`, `!=`, `in` and `not in` on a type parameter need a bound reaching `Eq`

A comparison by `==` or `!=`, and a membership test by `in` or `not in`, whose operand type is a
type parameter, or a list, view, set, tuple, option, result or map that holds one, needs
a bound on that parameter that reaches `Eq`, directly or through supertraits (`T: Eq`, `T: Ord`,
`T: Keyed` for `trait Keyed: Ord`). Otherwise it is E221 at the comparison, naming the parameter
and `Eq`, as `<` without `Ord` is. A bound on `Hash` alone does not satisfy it: no std trait but
`Ord` has a supertrait (R1217).

Options weighed:

1. The parameter, alone or inside a built-in container (recommended). The rule 10.3 states; what
   Rust, Haskell and Swift do; no existing case changes.
2. The parameter alone. `List[T] == List[T]` would still compare an unbounded `T`, so the check
   could be bypassed by wrapping.
3. A new code for comparisons. E221 already reads "`T` does not implement `Eq`" and is the code
   `<` uses; a second code would split one rule.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; 2026-12-24)
- Row: R1507

### D2: a record, sum or newtype without `Eq` at `==`

By 10.3 the same rule covers a nominal type: `H(v: 1) == H(v: 1)` for a record that neither
derives nor implements `Eq` would be E221, as passing it at an `Eq` bound is. A probe of that
rule changes 10 existing conformance cases, each comparing a record or sum (some of std, such
as `math.fp_class`'s result) that lists no `Eq`:

- `conformance/pkg/attribute_function_of_sibling_module`
- `conformance/pkg/attribute_generated_item_from_sibling`
- `conformance/yag/pass/types/records_and_sums.yag`
- `conformance/yag/run/generics/generic_records.yag`
- `conformance/yag/run/generics/generic_sums_payloads.yag`
- `conformance/yag/run/match/records_show.yag`
- `conformance/yag/run/std/math_fp_class.yag`
- `conformance/yag/run/types/recursive_boxed_fields.yag`
- `conformance/yag/run/types/recursive_through_list.yag`
- `conformance/yn/run/collections/nested_ast_walks.yn`

The evidence above supports the rule for the long term, but it needs those cases edited (add
`@derive(Eq)`), which the lead owns, and a list of the std records and sums that are `Eq`.

- Decision: deferred to a follow-up that pairs with the lead's edit of the cases above
- Row: none

### D3: a generic record or sum that derives `Eq`, at a type parameter

`==` on a `Box[T]` whose declaration has `@derive(Eq)` resolves to the derived impl, whose body
compares every field. R1183 checks what a derived body asks of a field's type per instance, with
no implied bound on the declaration's parameters, and generic code is checked once against its
own bounds (10.1). An instance written in generic code, `Box[T]` with `T` a parameter of the
function, therefore asks of `T` what the fields ask. At main `758e0985` the elaborator does not
ask it: `same[T](a: Box[T], b: Box[T]) -> bool = a == b` is accepted and prints `True` on the
interpreter, Cranelift and `--ub` (#4249), so D1 is bypassed by wrapping a parameter in a
derived record, the hole D1's option 2 names for built-in containers.

A comparison by `==`, `!=`, `in` or `not in` whose operand type is, or holds in the places D1
lists, an instance of a generic record or sum that derives `Eq` compares each field of the
record, and each payload field of every variant of the sum, at the instance's type arguments.
A type parameter that such a field's type holds, alone, in the places D1 lists or in another
such instance, needs a bound reaching `Eq`; E221 at the comparison otherwise, naming the
parameter and `Eq`, as in D1. A parameter that no field holds (a phantom) needs none. A
`@newtype` record is a record (R1354) and is covered the same way. A record or sum without a
derived `Eq` is not changed: one with a written impl keeps that impl's own rules, one with none
is D2.

Evidence:

- **What main does.** At `758e0985` each of these is accepted: `Box[T]`, `Box[List[T]]`,
  `Pair[T, int]` and `Pair[int, T]` for `type Pair[A, B] = { a: A, b: B }`, a sum
  `Shape[T] = Dot() | Tag(v: T)`, a recursive `Tree[T]`, `x in xs` with `xs: List[Box[T]]`, and
  a `@newtype` record `Wrap[T]`, each deriving `Eq` and compared with `T` unbounded.
- **Other languages.** Haskell's `deriving Eq` gives the instance the context its fields need:
  `data Box a = Box a deriving Eq` is `instance Eq a => Eq (Box a)`, `data P a = P Int deriving
  Eq` is `instance Eq (P a)`, so `f :: Box a -> Box a -> Bool; f x y = x == y` is "No instance
  for (Eq a)". Rust's `#[derive(PartialEq)] struct Box<T>` implements `PartialEq` only where
  `T: PartialEq`, a bound on every parameter, phantom ones included (the implied-bound option
  R1183 rejected). Swift synthesizes `Equatable` for a generic struct only under `T: Equatable`, as a
  conditional conformance. Each
  rejects the comparison; Haskell's per-field context is the one R1183 already chose.
- **What a check would change.** A probe of D3 changes the result of no conformance case: 2,368
  cases on the interpreter at `758e0985`, per-case results and details identical to main (2,353
  pass, the same 15 fail). `yan check` of the 204 `.yn` and `.yag` files of the std library,
  `selfhost/` and `examples/` reports the same diagnostics as main.

Options weighed:

1. The fields' requirements at the instance, through the places of D1 and nested derived
   instances (recommended). What R1183 states for a derived impl and what Haskell derives; a
   phantom parameter stays free; no existing case changes.
2. A bound reaching `Eq` on every parameter of the instance, as Rust's derive implies. One step
   simpler, but rejects a phantom parameter that R1183 leaves free, so it would contradict that
   row.
3. Leave nominal types to D2. D2 is about types with no `Eq`; these derive it, and deferring
   them keeps the wrapping hole open with no case to change.

- Decision: accepted as recommended (standing acceptance, lead 2026-11-30, #2437; 2026-12-24)
- Row: numbered with its cases after merging main

## Spec changes

- 10.3: D1 after the sentence on operators resolving to trait functions; D3 after D1.
- 25: no new code; E221 applies as listed.
- Conformance: a fail case in Yan for each operator and container shape of D1 with the bounds
  that satisfy it, the same in Yan Agent, and a run case comparing through `Eq`, `Ord` and a
  trait whose supertrait is `Ord`, on the interpreter and native. For D3, a fail case in Yan for
  a record, a sum, nested and multi-parameter instances, a recursive sum, a newtype and
  membership, with the bounds and the phantom parameter that satisfy it, the same in Yan Agent,
  and a run case comparing derived generic types under `Eq` and `Ord` bounds.
