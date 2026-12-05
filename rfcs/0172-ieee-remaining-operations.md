# 0172: The remaining IEEE 754 operations: integer conversions, classification, total order, minimum and maximum, bits, hexadecimal conversions, and the empty sum

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437, and his "stick to everything ieee as possible" and "Correctness first" of 2026-12-04)
- Research: "The IEEE 754-2019 operations Yan still lacks" (Claude Doc, 2026-12-05; link in `docs/research/README.md`)
- Decision issue: #2909 (decided 2026-12-05, main f0a3dc07)
- Rows: none in this PR; each row lands with its conformance case in the implementing PR (CASE WITH ROW), which fills in the `Row:` lines below

## Summary

The IEEE 754-2019 audit (#2892) left four items for this RFC: conversions between floats and every integer type (item 7), the required operations missing from `std.math` (item 9), hexadecimal-significand conversions (item 10) and the sign of an empty float sum (item 12); #2886 asks for the 9.6 minimum and maximum operations and #2900 item 5 for `to_bits` and `from_bits`. Today `float(x)` takes only `int`, `trunc_as` cannot reach `u64`, `u128`, `i128` or `bigint`, `std.math` has none of `roundeven`, `logb`, `signbit`, `is_normal`, `is_subnormal`, `is_zero`, `is_signaling`, `is_canonical`, a class function, `totalorder` or `minimum`, there is no hex conversion, and an empty `sum` is `-0.0` while an empty `sum_exact` is `+0.0`. This RFC makes `float(x)` and `trunc_as` total over the integer types, adds the 5.3.1, 5.3.3 and 5.7.2 operations, IEEE `totalorder` beside `total_cmp`, the eight 9.6 operations, bit-exact `to_bits` and `from_bits`, `x.hex()` and `str.parse_hex_float()`, makes an empty float sum `+0.0` as the C binding of 9.4 does, and rewrites the conformance statement (R1390) to what is left. Names are C23's with C23's meaning where C23 has the operation (R502) and IEEE's in snake_case otherwise. Lead's rules (2026-12-04): "Yeah we should stick to everything ieee as possible. We want correctness and not to have to revise stuff later on"; "Correctness first".

## Decisions

### D1: `float(x)` converts every integer type

`float(x)` takes any integer type (`int8` to `int128`, `uint8` to `uint128`, `int`, `bigint`) and returns the value rounded once to binary64, ties to even (IEEE 5.4.1). A `bigint` of magnitude at least 2^1024 − 2^970 gives ±∞ with its sign.

Options for a `bigint` beyond binary64:
- A (chosen): ±∞, IEEE's default overflow result.
- B: panic `overflow` (CPython `OverflowError`).
- C: `None`.

Evidence:
- IEEE 5.4.1 and 7.4 give ±∞ under roundTiesToEven; Yan has no flags (R1390), R503 gives the IEEE result "never a panic", and RFC 0170 D7 keeps a failed float-to-integer conversion as the only exception that stops a program.
- Java `BigInteger.doubleValue()` converts to `Double.POSITIVE_INFINITY` or `NEGATIVE_INFINITY`, Go `big.Int.Float64` returns ±Inf with an `Accuracy`, Rust's integer-to-float cast rounds to infinity, and Yan's `"1e400".parse_float()` is already `inf`.
- The runtime rounds the top 54 bits with a sticky bit once; converting the top 64 bits and scaling would round twice.

- Decision: A
- Row: (implementing PR)

### D2: `trunc_as` into every integer type

`trunc_as[T](x)` accepts every fixed-width integer type and `bigint` as `T`, truncates toward zero, and panics with kind `overflow` when `x` is NaN or the result is outside `T` (R1123, R1384); a `bigint` target fails only on NaN and ±∞. It converts directly, not through `int(x)`. `bigint(x)` on a float stays E201 and names `trunc_as[bigint]`. The other directions of IEEE 5.8 are exact compositions: `trunc_as[T](math.floor(x))`, `math.ceil`, `math.roundeven` and `math.round` (D3); the `Exact` forms differ only by the inexact flag Yan does not have.

Options:
- A (chosen): one truncating conversion per target, compositions for directions.
- B: a `round=` argument on `trunc_as`.
- C: one function per direction.

Evidence: RFC 0098 D2 (one float-to-integer rounding rule), R1384 (one panic kind, IEEE 5.8's one invalid exception), gap #1815 (`int(x)` is `i64`, so `u64` above 2^63 can never pass the current lowering).

- Decision: A
- Row: (implementing PR)

### D3: `math.roundeven` and `math.round`

`math.roundeven(x)` is roundToIntegralTiesToEven and `math.round(x)` roundToIntegralTiesToAway (IEEE 5.3.1; C23 `roundeven`, `round`), `float -> float`, exact; a zero result has the operand's sign, ±∞ is unchanged, NaN gives the canonical NaN (R1387). Prelude `round(x)` (half-even to `int`) is unchanged. `rint` and `nearbyint` are not added: with a fixed nearest-even mode and no inexact flag they equal `roundeven` (R501 leaves C aliases out).

Options for ties away: A (chosen) `math.round` (C23, Rust `f64::round`, Go `math.Round`, LLVM `llvm.round`); B a Yan-only name. Evidence: R502; prelude `round` returns `int` and `math.round` a `float`, so a mix-up is a type error except in printing, and Python has no `math.round` for N39 to read. `math.floor(x + 0.5)` is not ties-away (`0.49999999999999994` gives `1.0`).

- Decision: A (`math.round`)
- Row: (implementing PR)

### D4: `math.logb`; no `ilogb`

`math.logb(x)` is logB with a floating-point `logBFormat` (IEEE 5.3.3, C23 `logb`): the exponent as if normalized (`logb(5e-324)` is `-1074.0`), `logb(±0)` = −∞, `logb(±∞)` = +∞, NaN the canonical NaN. No `ilogb`: `int(math.logb(x))` gives the integer exponent and panics `overflow` at 0, ∞ and NaN (R1384).

Options: A (chosen) `logb` only; B `ilogb` with sentinels (C23's `FP_ILOGB0` and `FP_ILOGBNAN` are each one of two implementation-defined values; Go picks others); C `ilogb` that panics (A under a second name). Evidence: 5.3.3 is met by the float format; with an integer format IEEE asks for "language-defined values" and an invalid signal, which Yan maps to a panic everywhere else.

- Decision: A
- Row: (implementing PR)

### D5: the 5.7.2 predicates

`math.signbit(x)`, `math.is_normal(x)`, `math.is_subnormal(x)`, `math.is_zero(x)`, `math.is_signaling(x)`, `math.is_canonical(x)` (`float -> bool`; C23 `signbit`, `isnormal`, `issubnormal`, `iszero`, `issignaling`, `iscanonical`, snake_case per R502) and `math.radix(x) -> int` (2). They read the encoding and never canonicalize, so `math.signbit(-math.nan)` is `True` on every target. `is_canonical` has IEEE's meaning, true for every binary64 encoding (glibc: "for IEEE interchange binary formats, all encodings are canonical"); R1387's "canonical NaN" is a different, Yan-specific term, and both rows say so. `is_signaling` uses the 754-2008 quiet-bit convention every Yan target uses.

- Decision: as stated
- Row: (implementing PR)

### D6: `math.fp_class` and `math.FpClass`

`math.fp_class(x) -> FpClass`, `type FpClass = SignalingNan() | QuietNan() | NegativeInfinity() | NegativeNormal() | NegativeSubnormal() | NegativeZero() | PositiveZero() | PositiveSubnormal() | PositiveNormal() | PositiveInfinity()`, IEEE 5.7.2 `class` with its ten results in the standard's order.

Options: A (chosen) IEEE `class` as a ten-variant sum; B C23 `fpclassify` (five unsigned classes, `int` macros, not IEEE `class`); C both. Name: `class` is a keyword; `fp_class` follows Fortran `ieee_class` and Swift `floatingPointClass` and avoids Rust's five-class `classify`. Evidence: IEEE 5.7.2, Swift `FloatingPointClassification`, Fortran `IEEE_CLASS`, LLVM `llvm.is.fpclass` (the same ten classes in the same order).

- Decision: A, named `fp_class`
- Row: (implementing PR)

### D7: `math.totalorder` and `math.totalordermag`

`math.totalorder(x, y) -> bool` is IEEE 5.10 totalOrder: true when `x` precedes or equals `y` in the order −qNaN (larger payload first), −sNaN, −∞, negative numbers, −0, +0, positive numbers, +∞, +sNaN, +qNaN (larger payload last), the order of the encodings read as sign-magnitude integers. `math.totalordermag(x, y)` is `totalorder(abs(x), abs(y))`. C23 names and meaning (R502). `total_cmp` keeps RFC 0169 D4's order for sorting. Evidence: glibc `totalorder` and Rust `f64::total_cmp` document this sequence; RFC 0170 made the sign of every NaN Yan computes deterministic, which RFC 0169 D4 named as the obstacle.

- Decision: as stated
- Row: (implementing PR)

### D8: the IEEE 9.6 minimum and maximum operations (#2886)

`math.minimum`, `maximum`, `minimum_number`, `maximum_number`, `minimum_magnitude`, `maximum_magnitude`, `minimum_magnitude_number`, `maximum_magnitude_number`, `(float, float) -> float`. `minimum` gives the canonical NaN (R1387) when an operand is a NaN and otherwise the lesser value with −0 below +0; `minimum_number` gives the other operand when exactly one is a NaN, quiet or signaling, and the canonical NaN when both are; the magnitude forms compare `abs` and break ties as `minimum` or `minimum_number`; the `maximum` forms mirror them. Prelude `min` and `max` (RFC 0169 D5) are unchanged.

Options for names: A (chosen) IEEE names in snake_case (#2886; R502's `next_up`, `next_down`); B C23 `fminimum`, `fminimum_num`, `fminimum_mag`, `fminimum_mag_num` and the `fmaximum` forms. Options for a NaN result: A (chosen) the canonical NaN; B propagate an operand. Evidence: LLVM `llvm.minimumnum` ("If one operand is NaN (including sNaN) and another operand is a number, return the number"; "-0.0 is considered to be less than +0.0"; "the semantics of minimumNumber specified in IEEE 754-2019"); Rust `f64::maximum` ("This follows the IEEE 754-2019 semantics for `maximum`"); Go's `min` and `max` builtins propagate a NaN and order −0 below +0, IEEE `minimum` and `maximum`; Swift `Double.minimum` is 754-2008 minNum, which 754-2019 removed. A NaN result is not an operand, so R1387's exception for operand-returning operations does not apply, and 9.6 never returns a signaling NaN.

- Decision: A for names, A for a NaN result
- Row: (implementing PR)

### D9: `math.to_bits` and `math.from_bits`

`math.to_bits(x: float) -> uint64` returns the encoding unchanged; `math.from_bits(b: uint64) -> float` returns the float with encoding `b`, payload and signaling NaNs included. Such a value is a foreign value (RFC 0170 D4): copy and sign-bit operations keep its bits, arithmetic returns the canonical NaN, `Wire` canonicalizes it with its sign (R1388). The `f32` forms use `uint32` when `f32` gains std functions.

Options: A (chosen) bit-exact both ways; B `from_bits` canonicalizes NaNs. Evidence: #2900 item 5 and RFC 0170 D3/D4 state A, and B would disagree with values read through a `Ptr` or an Arrow buffer; Rust `f64::from_bits` "favors preserving the exact bits", as Go `Float64frombits` and C `memcpy` do. A changes three sentences: R1387 "Yan code makes exactly two NaNs per format" becomes "Yan arithmetic makes"; R1388's round-trip claim covers floats Yan arithmetic makes; R1390 "no operation makes" a signaling NaN becomes "no arithmetic makes one; `math.from_bits` and foreign code can, and arithmetic quiets it without a signal".

- Decision: A
- Row: (implementing PR)

### D10: hexadecimal-significand conversions

`x.hex() -> str` (`std.num`) prints CPython's `float.hex` form: `[-]0x1.` and 13 lower-case hex digits and `p±d` for a normal number, `[-]0x0.` 13 digits `p-1022` for a subnormal, `[-]0x0.0p+0` for a zero, `inf`, `-inf`, and `nan` for a NaN of either sign (R1297). `s.parse_hex_float() -> float | None` (`std.text`) reads `[+|-](0x|0X)H[.H][(p|P)[+|-]D]` with at least one hex digit, or the specials `parse_float` reads (R909); no surrounding space and no `_`; more bits than fit round once, ties to even; overflow gives ±∞; `-nan` the negative canonical NaN. `parse_float` stays decimal. No hex float literal.

Options: output A (chosen) CPython's fixed form, B C `%a` (the leading digit of a subnormal is unspecified in C), C Java's `0x1.8p1`; input A (chosen) a separate function with a required `0x`, B extend `parse_float` (C `strtod`, Go, Java), C CPython's grammar with optional `0x` (`fromhex("1e5")` is `485.0`); literal A (chosen) none now, B add one (C, Java, Swift, Go, Julia, Zig). Evidence: IEEE 5.12.3 and 5.4.3 require exact conversions both ways, not a literal; every binary64 already has an exact decimal literal (5.12.2), so a literal can come later without changing any program; keeping `parse_float` decimal keeps JSON and CSV exact; overflow to ±∞ is IEEE's (Go `ParseFloat`, C `strtod`), CPython's `OverflowError` is the outlier.

- Decision: output A, input A, literal A
- Row: (implementing PR)

### D11: the empty float sum is `+0.0`

`sum`, `sum_float` and `iter.sum` of no floats return `+0.0`, as `math.sum_exact([])` and `math.dot_exact([], [])` do; `dot`, `ColExpr` reductions and query aggregates follow. Non-empty sums keep R382's fold and its `-0.0` identity, so `sum([-0.0])` stays `-0.0`, as `sum_exact` gives.

Options: A (chosen) `+0.0` for n = 0; B `-0.0` everywhere (today's `sum`, Rust since rust-lang/rust#129321), changing `sum_exact([])`; C `+0.0` as the fold identity too (CPython `fsum`, NumPy), making `sum([-0.0])` `+0.0` against IEEE 6.3. Evidence: ISO/IEC TS 18661-4 (WG14 N3180) 6.1, the C binding of IEEE 9.4: "If the length n = 0, the functions return the value +0", likewise for `reduc_sumprod`, `reduc_sumabs` and `reduc_sumsq`; an empty sum has no operand to give a sign and 6.3 gives an exact zero sum +0 unless both operands are −0; A makes `sum` and `sum_exact` agree on zero signs; NumPy and CPython `fsum` return `+0.0`. B keeps `sum(a ++ b) == sum(a) + sum(b)` bit for bit when one side is empty, a law no Yan result depends on because R382's chunks never sum alone.

The lead-owned case `conformance/yag/run/std/iter_sum_float_order.yag` pins `-0.0` for an empty `iter().sum()` on its last stdout line; A needs the lead to change that line to `0.0` before it can land.

- Decision: A; its PR waits for the lead's edit of the case named above
- Row: (implementing PR)

### D12: the conformance statement

R1390's item 8 becomes: 5.7.1 conformance predicates not provided (Yan omits status flags, a "shall", so the predicates have no honest `True`; R1390 is the statement); 9.4 `sumSquare`, `sumAbs`, `scaledProd`, `scaledProdSum`, `scaledProdDiff`, 9.5 augmented arithmetic and 9.2 `compound` and `rootn` (R501) not provided, a later RFC; the `f32` forms of the new functions until `f32` has std functions (R1383); `int128` and `uint128` in native code until native 128-bit integers work (see #2905); until then a native build refuses `float(x)` and `trunc_as` on them with E017 rather than print a wrong value. Each implementing PR updates R1390 for what it fills.

- Decision: as stated
- Row: (implementing PR)

## Spec changes

- 3.4, 14 (Numbers), 15 (Numbers): `float(x)` on every integer type; `trunc_as` into every integer type; direction compositions (D1, D2).
- 9.3, R382: the empty float sum (D11).
- 11.1: "Integer conversions" (D1, D2); "IEEE non-computational operations" (D5, D6, D7, D9); Reductions (D11); NaN results, R1387 wording (D9); IEEE 754 conformance, R1390 (D9, D12).
- 7.7 and 9.6, R1388 wording (D9).
- 17, `std.math`: `roundeven`, `round`, `logb`, the predicates, `radix`, `fp_class`, `FpClass`, `totalorder`, `totalordermag`, `to_bits`, `from_bits` (D3 to D7, D9); a paragraph for 9.6 (D8). 17.2 tables: `hex` among number methods and `parse_hex_float` among `str` methods (D10).
- R1123: the targets sentence (D2).

## Implementation

- `yan_rt`: a new module `math/ieee.rs` (rounding, `logb`, class and predicates, `totalorder`, the 9.6 family, hex print and parse) and conversions in `num.rs` (integer-to-float with one rounding, float-to-integer with the R1384 check, the empty sum); every NaN through `yan_rt::nan`; tests against CPython `struct`, `fractions` and `float.hex` tables in debug and release builds.
- Interpreter, yan-machine, MIR mnemonics and Cranelift call the same Rust functions; inline forms are Fast-stage work, checked bit for bit against them.
- Elaboration: `float(x)` and `trunc_as` in a new module `lower/int_float.rs`.
- PRs: the RFC; conversions (D1, D2; gap #1815); non-computational operations (D5, D6, D7, D9); computational operations (D3, D4, D8; #2886); hex (D10); the empty sum (D11, after the lead's case edit).

## Sources

- IEEE 754-2019: https://doi.org/10.1109/IEEESTD.2019.8766229
- ISO/IEC TS 18661-4 working draft, WG14 N3180: https://www.open-std.org/JTC1/SC22/wg14/www/docs/n3180.pdf ; N3165: https://www.open-std.org/jtc1/sc22/wg14/www/docs/n3165.pdf ; N2119: https://www.open-std.org/JTC1/SC22/wg14/www/docs/n2119.pdf
- glibc `totalorder`: https://www.sourceware.org/glibc/manual/2.41/html_node/FP-Comparison-Functions.html ; classes: https://www.gnu.org/software/libc/manual/html_node/Floating-Point-Classes.html
- `ilogb(3)`: https://www.man7.org/linux/man-pages/man3/ilogb.3.html ; `FP_ILOGB0`: https://wetodev.rd.tuni.fi/wetoextra/cpp/en/c/numeric/math/ilogb.html ; `printf(3)`: https://www.man7.org/linux/man-pages/man3/printf.3.html
- Rust `f64` source: https://doc.rust-lang.org/nightly/src/core/num/f64.rs.html ; `f64`: https://doc.rust-lang.org/std/primitive.f64.html ; `Sum`: https://doc.rust-lang.org/stable/src/core/iter/traits/accum.rs.html ; rust-lang/rust#129321: https://github.com/rust-lang/rust/pull/129321 ; https://users.rust-lang.org/t/why-is-the-additive-identity-of-floats-0-0/128016 ; `minimumf64`: https://kernel.org/doc/rustdoc/latest/core/intrinsics/fn.minimumf64.html
- LLVM `minimumnum`: https://lists.llvm.org/pipermail/llvm-commits/Week-of-Mon-20240624/1390727.html ; `__builtin_isfpclass`: https://reviews.llvm.org/D152351
- IEEE 754-2019 min/max survey: https://zenn.dev/mod_poppo/articles/implementing-ieee754-min-max?locale=en
- Go: https://go.dev/src/math/logb.go ; https://pkg.go.dev/strconv ; https://pkg.go.dev/math/big
- Java `Double`: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/Double.html ; `BigInteger`: https://docs.oracle.com/javase/8/docs/api/java/math/BigInteger.html
- Python `float.hex`, `fromhex`: https://docs.python.org/3/library/stdtypes.html
- Swift `FloatingPointClassification`: https://developer.apple.com/documentation/swift/floatingpointclassification ; `Double.minimum`: https://developer.apple.com/documentation/swift/double/minimum(_:_:)
- Fortran `IEEE_CLASS`: https://www.intel.com/content/www/us/en/docs/fortran-compiler/developer-guide-reference/2025-3/ieee-class.html
- Go `min` and `max` builtins, tests: https://go.googlesource.com/go/+/HEAD/src/runtime/minmax_test.go

Prior art re-checked before acceptance: claims about Julia `min`, Wasm `fmin`, Java `Math.min`, Swift `exponent` and Java `DoubleStream.sum` could not be confirmed from a fetched source and are not used.
