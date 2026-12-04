# 0169: Float comparison and the total order

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437; the lead asked for this RFC on 2026-12-04: "Do the RFC")
- Research: "Float comparison: IEEE operators, a named total order, and what sorts" (Claude Doc, 2026-12-04; link in `docs/research/README.md`)
- Decision issue: #2885
- Rows: R1375 (D1, D2), R1376 (D3, D4), R1377 (D2, D6), R1378 (D5), R1379 (D8); D7 is a gap item

## Summary

#2884 made `<`, `<=`, `>` and `>=` on floats the total order of 7.7 (decision #2881), so `1.0 < nan` is `True` and a native float `<` is a runtime call. No other language does this. This RFC returns the four operators to the IEEE 754 5.11 predicates, takes floats out of `Ord` so that no generic body bounded by `Ord` ever compares floats (the DL5 concern #2881 addressed), and gives the total order its own trait, `TotalOrd`, and prelude function, `total_cmp`. Sorting, `min`, `max`, heaps, sorted containers and the bisects are bound on `TotalOrd`, so they stay total and deterministic on floats. The float order itself (#2882) is unchanged. Lead's request: "Do the RFC" (2026-12-04).

## Decisions

### D1: float `<`, `<=`, `>`, `>=` are the IEEE 754 5.11 predicates

On `float`, `f32` and `f64`, a comparison with a NaN operand is `False`, and `-0.0` and `0.0` compare equal (`-0.0 < 0.0` is `False`, `-0.0 <= 0.0` is `True`). `==` and `!=` are unchanged. Every backend lowers the four operators to the scalar predicate; native code is one ordered compare.

Options:
- A (chosen): IEEE.
- B: the total order, as #2881 decided.

Evidence:
- Rust, Julia, Go, Java, Kotlin (when statically typed), Python, Haskell, C++, Swift and C keep `<` on floats IEEE; B is unique to Yan and made a native `<` a runtime call (#2883 item 2).
- The reason for B, that a generic body at `float` must give what the specialized code gives (DL5), is met by D2 without changing the operator.

- Decision: A, by an agent under standing acceptance #2437 after the lead's "Do the RFC" (2026-12-04). Supersedes #2881.
- Row: R1375

### D2: floats are not `Ord`

`float`, `f32` and `f64` do not implement `Ord`, and neither does a tuple, list or derived type with a float component. `<` on a float is the scalar predicate of D1, not a function of `Ord`. `<` on a composite with a float component, and a float where `T: Ord` is required, are E221; the message names `total_cmp`.

Options:
- A (chosen): not `Ord`; `Ord` stays lawful (total, agrees with `<` and `==`).
- B: floats stay `Ord` with IEEE `<` and a separate total function (Go `cmp.Ordered`, Julia).

Evidence:
- Under A no `T: Ord` is instantiated at a float, so a generic body and specialized code cannot disagree, and every function bounded by `Ord` may trust `<` to be total. This is Rust's design (`f64` is `PartialOrd` only).
- B is Haskell's lawless `Ord Double` (GHC documents that `sort`, `min` and ordered containers misbehave on NaN) and Swift's `Comparable` floats; Kotlin shows the other failure, an operator whose answer depends on the static type.

- Decision: A
- Row: R1375 (operators), R1377 (E221)

### D3: `TotalOrd` and `total_cmp`

The prelude trait `TotalOrd` is the order sorting uses. The prelude function `total_cmp[T: TotalOrd](a: T, b: T, /) -> int` returns `-1`, `0` or `1`; it is a free function, as `ord` and `pow` are (R801), with no method form. Every `Ord` type implements `TotalOrd` by its `Ord` order: a bound `T: Ord` satisfies `TotalOrd`, and `@derive(Ord)` gives it, without naming it (a std rule, not a supertrait, so R1217 stands and an `impl Ord` needs no impl of `TotalOrd`). Floats implement it by D4; tuples and lists of `TotalOrd` elements lexicographically; records and sums by `@derive(TotalOrd)` (D6). `TotalOrd` has no supertrait.

Options for the function's name:
- A (chosen): `total_cmp` (Rust `f64::total_cmp`, num-traits `TotalOrder::total_cmp`, polars `TotalOrd::tot_cmp`).
- B: `totalorder` (C23, IEEE 5.10). D4 is not IEEE totalOrder, and R502 gives C23 names their C23 meaning.
- C: `isless` (Julia). C's `isless` is the quiet IEEE `<`, the opposite meaning.
- D: `compare` (Java, Go). Says nothing of totality.

Result type: Yan has no comparison-result sum and `Ordering` names the atomic memory ordering of `std.sync`, so an `int` in `{-1, 0, 1}`, as Go's `cmp.Compare` and Python's comparator convention.

Evidence:
- Yan has neither specialization nor blanket impls (R1228, R1229), so an order that admits floats while `Ord` does not is a trait of its own. Rust code that sorts floats generically adds exactly this trait (polars `TotalOrd`: "by consistently using this we can still be generic w.r.t Ord while getting a total ordering for floats").

- Decision: A
- Row: R1376

### D4: the float order

`total_cmp` on floats orders numbers ascending, treats `-0.0` and `0.0` as equivalent, and puts every NaN, whatever its sign and payload, in one class after `+inf`. This is the order of 7.7 and #2882, unchanged; the spec stops calling it IEEE totalOrder.

Options:
- A (chosen): as above.
- B: IEEE totalOrder (Rust `total_cmp`, C++ `strong_order`, Swift): zeros distinct, NaN by sign and payload.
- C: A with `-0.0` before `0.0` (Java, Julia).

Evidence:
- NaN signs and payloads differ by target (x86 SSE's default NaN has the sign bit set, AArch64's does not; IEEE 754-2019 6.3 leaves the sign of a NaN result unspecified), so B makes `sorted` target-dependent against law 7.
- A is a linear extension of the IEEE order: where 5.11 orders two values `total_cmp` agrees, and two numbers are equivalent exactly when `==`. A `sorted_dict[float, V]` therefore keys `-0.0` and `0.0` once, as `==` and Python's `dict` do; C breaks that.
- NaN last: Julia, Java, NumPy, PostgreSQL.

- Decision: A (#2882 confirmed)
- Row: R1376

### D5: the sort family is bound on `TotalOrd`

`sorted`, `list.sort`, `sort_unstable`, `bisect_left`, `bisect_right`, `insort`, prelude `min` and `max`, `iter.min`, `max`, `min_nonempty`, `max_nonempty`, `heap`, `sorted_set` and `sorted_dict` take `TotalOrd` where they took `Ord`, and order by `total_cmp`. `min` and `max` return the first minimal and first maximal element: `min(xs)` is `sorted(xs)[0]`, `max` of floats with a NaN is the first NaN, and `min` returns a NaN only when every element is one.

Options for `min`/`max`:
- A (chosen): the `total_cmp` order.
- B: IEEE 754-2019 `minimum`/`maximum` on floats (NaN propagates both ways; Julia, Go, Java `Math`).

Evidence:
- B needs `min[T, K: TotalOrd]` to act differently at `float`, which needs specialization, and has no meaning with `key=`, whose result is an element. A is Python's definition, Java `Collections.min`/`max`, and every keyed min.
- Every program that compiles today still compiles (`Ord` implies `TotalOrd`), and no output changes on inputs without NaN.

- Decision: A. IEEE `minimum`, `maximum`, `minimum_number` and `maximum_number` in `std.math` are a follow-up (#2886).
- Row: R1378

### D6: deriving an order on a type with a float field

`@derive(Ord)` on a record or sum with a float field is E282 (R872, unchanged: `float` is not `Ord`), and its message names `TotalOrd`. `@derive(TotalOrd)` derives `total_cmp` lexicographically: a record by its fields in declaration order, a sum by variant order and then fields, each field by its own `total_cmp`. `TotalOrd` joins the derivable traits of 10.4 and the field traits of E282.

Options:
- A (chosen): refuse `Ord`, offer `TotalOrd`.
- B: `@derive(Ord)` uses `total_cmp` on float fields.
- C: derive a partial order only (Rust's `#[derive(PartialOrd)]`).

Evidence:
- B makes `F(x=a) < F(x=b)` differ from `a < b` for a one-field record and puts floats back behind `Ord` (the Kotlin and Julia-vector inconsistency).
- C needs a `PartialOrd` trait (D7).
- A lets a record with a float field sort and key a sorted container, the main use of a derived order; the derived order is the one #2884 implemented for derived `Ord`.

- Decision: A
- Row: R1377

### D7: no `PartialOrd`

Yan adds no partial-order trait now. `<` on a tuple, list or record with a float component is E221 (D2); `total_cmp(a, b) < 0` is the total comparison, and sorting such values works through `TotalOrd`.

Options:
- A (chosen): none.
- B: Rust's `PartialOrd` (C++20 `partial_ordering`): lexicographic `<` that is `False` at the first unordered component.

Evidence:
- B is a third ordering trait, a derive, a prelude name and a lexicographic NaN rule for one use, `<` on composites holding floats. A fails loud (DL7), and B can be added later without breaking a program.

- Decision: A
- Row: none; gap #2887 item 1

### D8: lattices keep `Ord`

`Max[T: Ord]`, `Min[T: Ord]`, `MapLub[K: Ord, L]` and the `sorted_set` union lattice (9.3) stay bound on `Ord`, so they take no floats.

Evidence:
- A join MUST be commutative and idempotent (R454). Under `total_cmp`, the join of `-0.0` and `0.0`, or of two NaNs, would keep whichever was put first, so the result would depend on the order of `put`s across `par` branches, against law 7.

- Decision: keep `Ord`
- Row: R1379

## Spec changes

- 7.7, Math library bullet: D1, D2, D4 (replaces the R344 sentence on `Ord` on floats).
- 10.2: `Ord` implies `TotalOrd` (D3).
- 10.3: float comparison is the scalar predicate and needs no `Ord` (D1).
- 10.2, new bullet "Total order": `TotalOrd`, `total_cmp`, what implements it, and E221 for floats at `Ord` (D2, D3).
- 10.4: `TotalOrd` is derivable; E282 covers it (D6).
- 9.3, lattice cells: D8.
- 17.2, prelude: `TotalOrd` among the traits, `total_cmp` among the functions; `sorted`, `min`, `max` order (D3, D5).
- 17.2, `std.collections`, list slices and bisect, `std.iter`: `TotalOrd` bounds (D5).
- 25, E282: `TotalOrd` among the derived traits, and the note on `@derive(Ord)` with a float field (D6).

## Implementation

- Elaboration: `implements` gives floats `Eq` and `TotalOrd` and refuses `Ord`; `<` on a float is the scalar predicate; `total_cmp` is a prelude built-in; `@derive(TotalOrd)` joins the field traits; E221 and E282 carry the notes of D2 and D6; `Max(x)` checks its `Ord` bound.
- Interpreter: the float predicates are IEEE again; `total_cmp` uses the one order function the sort family uses.
- Native: float `<` is one ordered compare; `total_cmp` lowers through the same comparison as the sort family, and on a bare float is one call of `float_cmp`, which is now the float case of `total_cmp`.

## Sources

- Rust `f64` (source, `total_cmp`): https://doc.rust-lang.org/nightly/src/core/num/f64.rs.html
- Rust `PartialOrd`: https://doc.rust-lang.org/std/cmp/trait.PartialOrd.html
- Rust `sort_floats`: https://doc.rust-lang.org/unstable-book/library-features/sort-floats.html
- Julia sorting: https://docs.julialang.org/en/v1/base/sort
- Julia, negative zeros and sorting: https://discourse.julialang.org/t/negative-zeros-and-sorting/85252
- Julia, `min` and NaN: https://discourse.julialang.org/t/min-nan-5-nan-why-no-fastmath/93736/10
- Go `cmp`: https://pkg.go.dev/cmp
- Go `min`/`max` tests: https://go.googlesource.com/go/+/HEAD/src/runtime/minmax_test.go
- Go, NaN ordering in `cmp`: https://go.dev/issue/59531
- Java `Double` (JDK 17): https://www.eecs.yorku.ca/teaching/docs/jdk17-api/java.base/java/lang/Double.html
- Kotlin equality: https://docs.w3cub.com/kotlin~1.9/docs/equality
- Python, NaN in `sorted` (bug list): https://mail.python.org/pipermail/python-bugs-list/2011-June/140386.html
- CPython issue 88536: https://github.com/python/cpython/issues/88536
- GHC, `Ord Double` documentation: https://mail.haskell.org/pipermail/ghc-commits/2022-December/050732.html
- C++ `std::strong_order`: https://www.fi.muni.cz/~xvaclav/cppreference/en/cpp/utility/compare/strong_order.html
- C++ defaulted comparisons: https://webdocs.cs.ualberta.ca/~contest/RMRC2019/c-reference/reference/en/cpp/language/default_comparisons.html
- Swift `isTotallyOrdered(belowOrEqualTo:)`: https://developer.apple.com/documentation/swift/float16/istotallyordered(beloworequalto:).md
- glibc floating-point comparison functions (`totalorder`, `isless`): https://www.sourceware.org/glibc/manual/2.41/html_node/FP-Comparison-Functions.html
- NumPy `sort` (NaN last): https://numpy.org/doc/stable/reference/generated/numpy.sort
- PostgreSQL, NaN ordering: https://postgresql.org/message-id/508D0AF5.9010000%402ndQuadrant.com
- IEEE 754-2019 minimum and maximum operations (summary): https://zenn.dev/mod_poppo/articles/implementing-ieee754-min-max?locale=en
- polars `TotalOrd`: https://docs.pola.rs/api/rust/dev/polars_utils/total_ord/trait.TotalOrd.html
- num-traits `TotalOrder`: https://docs.rs/num-traits/latest/num_traits/float/trait.TotalOrder.html
- IEEE 754-2019, clauses 5.10, 5.11, 6.3 and 9.6 (standard text, not freely linkable): https://doi.org/10.1109/IEEESTD.2019.8766229
