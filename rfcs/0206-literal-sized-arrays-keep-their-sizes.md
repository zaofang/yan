# 0206: A literal-sized array keeps its sizes in Yan Core

- Status: accepted (2026-12-24, under standing acceptance #2437; issue #3593)
- Research: no study (no Claude Doc). The evidence is the code analysis on #3593 and below, read
  at main `834fd9cc`, the five repros of that analysis, and the runs of
  `crates/yan-cli/tests/literal_arrays.rs`.
- Rows: R1501 (D1), R1502 (D2), R1503 (D3), R1504 (D4), with their conformance cases in
  the same PR (case with row, #1025).

## Summary

`Ty::core` spelled a literal-sized `Array[3, int]` as `List[i64]`, its storage. Every identity
read from Yan Core text then took `Array[3, int]`, `Array[4, int]` and `list[int]` for one type:
a group (R1450) opened at each with no `contract` panic, directly, through actor handles and
through a generic function; `impl Named for Array[3, int]` and `impl Named for Array[4, int]`
became two impls for `List[i64]`, and dispatch, also through a generic instance, picked one for
both; `meta.info` (R939) of an `Array[2, 3, int]` field was `Builtin(List)`; and `def f(x:
Array[3, int])`, `Array[4, int]` and `list[int]` had one identity hash (R348). This RFC keeps the
sizes in Yan Core, as its grammar (3.5) already allows, with the storage still the row-major list,
and adds the one typing rule that lets the two meet.

## Evidence

- **One spelling decides every identity.** Group identity is the Yan Core text of the call's type
  argument (`yan-mir/src/lower/cluster.rs`, `yan-interp/src/compile.rs`); item hashes hash the
  canonical Core text (`yan-core/src/hash.rs`); impl heads and their dispatch key on the head's
  Core text (`yan-check/src/methods.rs`, `yan-interp/src/compile.rs`); generic instance keys are
  the Core text of the type arguments (`yan-opt/src/mono.rs`), and an instance's symbol takes its
  hash (`yan-core/src/mangle.rs`); `meta.info` reads the reified Core type and already has an
  `Array` arm with `Positional` axes (`yan-interp/src/meta.rs`). All five were right once the
  type said its sizes.
- **Why not compute a sized identity at the identity sites.** At a concrete `cluster.group` call a
  sized identity would disagree with a generic function that opens the group at its parameter:
  monomorphization substitutes the call's Core type argument, already `List[i64]`, so one type
  would get two identities and a false `contract` panic (#3593, point 1). Hashing the elaborated
  type instead of Core text would make a second representation of one fact (practice 12).
- **Where the storage is the list.** Elaboration builds an array literal as a list temporary and
  binds it where an `Array` is declared (`yan-elab/src/lower/array.rs`), indexes the list at the
  row-major offset (`std.array.offset2`), returns the kernel launcher's zeroed list as the
  `Array` result (`yan-elab/src/kernel.rs`), and lets std list functions take an array. With the
  sizes kept and no typing rule, the Core checker reported E201 on 8 kernel cases (2 `pass`, 6
  `run`) and on every array literal.
- **The repros**, interpreter, main `834fd9cc` then this change: groups `1 1 1` then a `contract`
  panic naming `Array[3, i64]` and `Array[4, i64]` (also on the machine, cranelift and `--ub`);
  impls `list list list` then `three four list`, through a generic `describe[T: Named]` too;
  `meta.info` `builtin List / builtin List` then `array 2 3 / builtin List`; hashes one identity
  for the three functions, then three, with the `list[int]` one unchanged.
- **Not reachable**: remote handler signatures (an `Array` is not `Wire`, E720), wire schemas
  (E282) and dict keys (E221).
- **Existing output**: no conformance case or difftest program changes. With this change merged
  on main `946c09e4` (2026-12-24): 2,334 cases on the interpreter, 2,319 passing and the 15
  listed failures, every existing case's result as at main `834fd9cc`, and the 10 new cases
  passing; 875 difftest programs on the machine and cranelift with 0 unexplained. The 4 new
  refusals are `cluster_group_array_or_list.yag` (a group of non-handles) and
  `impl_array_sizes.yn` (a trait call on a built-in collection) on each native backend, E017 as
  on main for those constructs, so both cases say they are interpreter-only.

## Decisions

### D1: Yan Core spells a literal-sized array with its sizes

`Ty::core` spells an `Array` whose axes are all literal sizes as `Array[d1, ..., dn, T]`, the
sizes in written order and in decimal, built once by `yan_core::array::spell`. That spelling
flows through every type argument, generic instance, impl head, reified handle and item hash, so
each of them tells `Array[3, T]` from `Array[4, T]` and from `List[T]`. A size variable that
monomorphization instantiates to a literal gives the same type (`Array[n, f64]` at `n = 2` is
`Array[2, f64]`). Options weighed: identity computed at the `cluster.group` site only, or R348
hashing the elaborated type (both rejected above).

**The identity hash change (R348).** R348 promises an identity hash stable across toolchain
versions. Every item whose Yan Core mentions a literal-sized array (in a signature, a field, a
local, a type argument) gets a new identity hash once, with this toolchain, and keeps it after.
This is a fix, not a break of the promise: the old hash was the hash of the storage, so items that
differ (over `Array[3, int]`, `Array[4, int]` and `list[int]`) shared one identity and a patch
base, trace root or remote message key could name the wrong item. Items that mention no
literal-sized array keep their hashes; every hash case in the suite is unchanged.

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1501.

### D2: the storage rule

The Core checker accepts a value of `List[T]` where a literal-sized `Array[d.., T]` is declared,
and a value of the array where `List[T]` is declared, for the same `T`. It is a typing rule on
types (`yan_core::array::storage_fits`): the checker reads the value's type back from the text it
holds it as (`yan_core::parse_type`) and compares the two types, never their text. Two arrays never
fit each other by it, so `Array[3, T]` where `Array[4, T]` is declared stays E201, and it applies
at the top of a type only, as a refinement's erasure does (R1264): a `List[Array[3, T]]` is not a
`List[List[T]]`, and an `Option[List[T]]` is not an `Option[Array[3, T]]`. The surfaces do not
change: Yan Agent and Yan still report E201 for an array where a list is declared, and the
reverse.

Options weighed: elaboration writing a conversion at each meeting point (a second form of one
value, which every backend would lower as a no-op), or giving each meeting point an array-typed
temporary (kernel launchers and std list calls take the list, so the rule is needed anyway).

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1502.

### D3: the representation (11.2)

A literal-sized array is stored as its row-major list of elements, with no shape or stride
header; the sizes are in its type. One predicate decides which array that is
(`yan_core::array::literal`) and what it is stored as (`yan_core::array::storage`), and every
pass asks it: native layout (`yan-mir` shape and the recursion check), the interpreter's `widen`,
the checker's view and closure containers, elaboration's cost proofs, raise's derive fields and
the property-test generators. A drawn array has exactly as many elements as the product of its
sizes; before, it was drawn as a list of any length (`counterexample: a = []` for
`a: Array[3, int]`).
An `Array` with a size variable or a labelled axis keeps the strided representation 11.2 names,
and is still refused where it is not implemented (E017), never laid out as a list.

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1503.

### D4: raise prints what was written

Raise prints `Array[d.., T]` back as written, and a pass over each raised body
(`yan-hir/src/raise/arrays.rs`) gives the rest its written form: a flat list literal where an
array of rank 2 or more is expected (a binding, a `return`, a module function's argument, a module
record's field, and inside a list, dict, tuple or option literal of arrays) nests by row; without
marks to go by (the bare raise of RFC 0034 D7), the first binding of a local whose type holds an
array to a literal keeps that type, since a list literal alone is a list; and the offset chain
elaboration writes for `a[(i, j)]` prints as that index. So law 1, its bare companion and law 3
(16.5) hold for array programs, which main broke by printing `list[int]`. A kernel body's
bounds-checked chain (`std.array.checked2`) is not raised back; kernels are written in Yan, whose
view does not go through raise.

- Decision: accepted under standing acceptance (#2437), 2026-12-24.
- Row: R1504.

### Not in scope: `Quantity[T, D]`

`Ty::core` also erases a quantity's dimension (`Quantity[float, length]` is `f64`, 11.4). That is
the design of 11.4, which checks dimensions in elaboration and holds the number in Yan Core, and
no identity can see it: `Quantity` cannot be written as a type in Yan Agent or Yan (E017 "type
`Quantity`" in a signature, a group's element type and an impl head), so a quantity reaches Yan
Core only as the inferred type of a unit expression, where it is the number it is. Nothing to
file.

## Spec changes

- 3.5, rules on the grammar: **Literal-sized arrays**, the spelling (D1) and the storage rule
  (D2).
- 3.6: **Literal-sized arrays**, the identity of an item over one and the one-time hash change
  (D1).
- 11.2, **Representation**: **Literal sizes**, the spelling and the storage (D1, D3).
- 18.4, **Property tests**: a drawn array has its size (D3).
- 16.5: **Arrays through Yan Core**, raise of a literal-sized array (D4).

## Cases

- `conformance/yag/run/dist/cluster_group_array_sizes.yag` and
  `cluster_group_array_or_list.yag` (R1450, R1501); `conformance/yn/run/meta/info_array_axes.yn`
  (R939, R1501); `conformance/yn/run/traits/impl_array_sizes.yn` (R1501);
  `conformance/cli/hash-literal-array-sizes` (R348, R1501).
- `conformance/yir/pass/array_storage.yir` and `conformance/yir/fail/e201_array_sizes.yir`
  (R1502); `conformance/yag/run/types/array_storage.yag` (R1502, R1503).
- `conformance/cli/test-draws-literal-array-size` (R301, R1503).
- `conformance/view/array_literals_yag_to_yag` (R1504).
