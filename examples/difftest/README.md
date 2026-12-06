# Differential programs

Programs `tools.difftest` runs on every backend beside the conformance run cases, the bench
programs and the examples, comparing each backend's stdout, exit status and diagnostics with the
interpreter's (DL5). Each one exercises a construct no conformance case prints a result of yet,
so a divergence there would pass the differential run unseen.

An agent that fixes an interpreter/native divergence adds a program here in the same PR, and
files the reproducing conformance case for the lead (DL4, practice 2): the case pins the
interpreter's output to the spec, the program here keeps every backend agreeing with it.

| Program | What it compares | Issue |
|---|---|---|
| `derived_ord.yag` | `@derive(Ord)` on records, sums and newtypes: `<`, `<=`, `>`, `>=`, a bound `T: Ord`, tuples and lists of them, `sorted`, `sorted_set`, `heap`, `sorted_dict` | #2868 |
| `f32_binary32.yag` | `float32` as binary32: a literal rounded once from its decimal value, `+`, `-`, `*` rounded once, `sum` in binary32, `==`/`<`, `min`, `max`, `sorted`, `total_cmp`, overflow to `inf`, subnormals, and printing as the shortest binary32 digits; native refuses `f32` (E017) | #2892 |
| `float_keys.yag` | the containers that take float keys (`sorted_dict`, `sorted_set`: NaN keys found and counted once, -0.0 and 0.0 one key), floats as `dict` values; a float `dict` key or `set` element is E221 | #2892 |
| `float_order.yag` | the order `Ord` gives floats (7.7): `<`, `<=`, `>`, `>=` on a bare float and in a generic body, NaN and signed zeros, a derived `Ord` with a float field, tuples, lists, `sorted`, `min`, `max`, `sorted_set`, `heap`; `==` IEEE | #2876 |
| `nullary_compare.yag` | comparisons of two bare nullary variants; `min` and `max` of two values of any `Ord` type and over an iterator with a non-`int` key | #2875, #2880 |
| `float_to_int_nan.yag` | `round`, `int` and `==` of NaN and signed zeros; `round(nan)` panics with kind `overflow` (R1123, IEEE 754 clause 5.8) | #2892 item 8 |
| `float_to_int_range.yag` | `int`, `round` and `trunc_as` at the ends of their target ranges; `int(9223372036854775808.0)` (2^63) panics with kind `overflow` | #2892 item 8 |
| `pown_wide.yag` | `math.pown` and `x ** n` for exponents above 2^53, correctly rounded (R657): bases next to 1, negative bases and exponents, the overflow threshold, subnormal results and underflow to zero | #2892 item 6 |
| `nan_sign.yag` | NaN signs: `-x` as IEEE negate on NaNs and zeros, `abs`, `copysign`; the canonical positive NaN from inline `+ - * /`, `int / int`, `**`, `pown`, `sum`, `sum_exact`, `fma`, `ldexp` and `std.math`, from a negative NaN operand too; printing of a negative NaN | #2892 items 3, 4 |
| `floored.yag` | `math.floor_div`, `math.floor_mod` and `math.floor_divmod` in all four modes and `math.remquo` over 224 pairs (wide exponents, subnormals, zeros, infinities, NaN), the lenient reader's float `%`, `//`, `%=`, `//=` and `divmod`, and `int / int` by zero | #2892 items 5, 14 |
| `int128_minimum.yag` | `int128`'s minimum, -2^127, as a literal in a local, an argument, a field and a list element; it was refused on every backend and crashed the bounds solver | #2921 |
| `uint128_range.yag` | `uint128` from 0 to 2^128 - 1 as a literal in a local, an argument, a field, a list element and a return value, printed unsigned; above 2^127 - 1 it was E017 on every backend | #2923 |
| `int128_operators.yag` | every `int128` and `uint128` operator native code runs (arithmetic, negation and `abs`, floored division, bit operations, shifts, rotations, counts, comparisons) at operands across the whole range; native code refused each with E017 | #2935 item 3 |
| `wide_conversions.yag` | `wrap_as`, `sat_as`, `checked_as`, `try_as` and `int` from `int128` and `uint128` to every narrower width and between them, and from narrower integers to both, at the ends of the ranges; `checked_as` past the target panics with kind `overflow`; native code refused each with E017 | #2940 item 1 |
| `sized_literal_patterns.yag` | integer literal patterns on `int8` to `uint128` scrutinees, compared at the scrutinee type: `uint64` and `uint128` past `int`, `int128`'s minimum, a literal in a tuple pattern and beside a guard; each was E201, and native code refused 128-bit literal patterns with E017 | #2937 |
| `abs_unsigned.yag` | `abs` of `uint8` to `uint128` at 0 and at each maximum, and arithmetic on its result in the operand type; each was E201 | #2946 |
| `ieee_classification.yag` | `math.signbit`, `is_normal`, `is_subnormal`, `is_zero`, `is_signaling`, `is_canonical`, `radix`, `fp_class`, `totalorder`, `totalordermag`, `to_bits`, `from_bits` (a signaling NaN included), `roundeven`, `round`, `logb`, the eight clause 9.6 minimum and maximum operations, `x.hex()`, `s.parse_hex_float()` and `n.bit_length()`, with `math.FpClass` named through its module in a type and in patterns; the `# stdout:` header is also what its Python export prints (yan-cli `export` test) | #2913 |
| `conversion_spelling.yag` | `float(x)` of sized integers, `int(x)`, `wrap_as`, `sat_as`, `checked_as` and `trunc_as` (to `bigint` too) at the ends of their ranges; its `# stdout:` header is also what its Python export prints (yan-cli `export` test), which printed each as an intrinsic name before | #2911 |
| `generic_fail_param.yag` | a `?` on `recv` in a generic function declaring `fail E`, called with `E` as `Timeout` and, through a generic caller that passes its `E` on, as `Cancelled`; the second panics `contract`, which the interpreter let pass | #2734 item 1 |
| `fail_scalar_member.yag` | a `?` on `recv` in a function declaring `fail Cancelled \| str`: the `Timeout` is outside it and panics `contract`, which the interpreter let pass | #2734 item 2 |
| `views.yag` | `View[int]` over a list: a list where a view is expected, `len`, indexing, slices of a view (clamped, negative, empty), `for`, `copy`, printing, `==` across lists and starts, a `from` return, and an index past the view's length panicking `bounds` with the view's length (the machine printed a bare `index out of range`) | #2446 |
| `view_slices.yag` | `std.slices` over `View[T]` (R494): `in`, `<` and `>` between views, `index`, `bisect_left`/`bisect_right` with and without `key=`, `slice_exact`, `count`, `get`, `map`, `concat`, `repeat`, and views passed to `sum`, `sorted`, `enumerate`, `min`, `max`, `zip`, `reversed`; an exact slice past the view panics `bounds` with the slice text, which native code printed as a bare `index out of range` | #2989 |
| `mut_views.yag` | `MutView[int]`, `MutView[str]` and `MutView[list[int]]` over lists: `&xs` and `&xs[a:b]` where a `MutView` is expected, writes landing in the list, a mutable view's slices passed on, a `from` return, the view read as a `View` (`len`, `for`, `in`, `copy`, printing, `count`, `index`, `sum`, `list`), and a write past a slice's own length panicking `bounds` with that length | #2446 |
| `str_views.yag` | `StrView` over a `str` with multi-byte chars: a `str` where a view is expected, char slices of a view (clamped, negative, empty), `len`, `byte_len`, `char_count`, indexing, `for`, `copy`, `str` methods and `in` through the copy, `==` and `<` between views, printing alone and nested, views in records and lists (copied, not moved), `from` returns of a view, a tuple of views and an optional view | #2446 |
