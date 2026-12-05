# 0171: Float remainder and floor division, and integer division by zero

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437, and his "stick to everything ieee as possible" and "Correctness first" of 2026-12-04)
- Research: "Float `%`, `//` and `divmod`, and `int / int` with a zero divisor" (Claude Doc, 2026-12-05; link in `docs/research/README.md`)
- Decision issue: #2902; gaps: #2903
- Rows: R1391 (D1, D8), R1392 (D2, D3, D4), R1393 (D5), R1394 (D6, D7), R1395 (D9)

## Summary

Spec 3.4 says `%` is the floored remainder and `//` floor division with no type restriction, but no
backend implements either on floats (each reports "not supported yet", #2892 item 5), and 3.4 says integer division by zero panics
while every backend gives `1 / 0 == inf` (#2892 item 14). The lead's rule for this RFC is "Correctness first"
and "stick to everything ieee as possible" (2026-12-04). IEEE 754 has one remainder operation,
`remainder` (5.3.1), exact; it has no floored or truncated remainder and no floored quotient. A floored
float remainder cannot be exact (it is inexact in 8.1% of ordinary pairs and reaches the divisor in a
fifth of wide-exponent pairs), and the floor of the rounded `a / b` is not the floored quotient. This RFC
therefore keeps `%`, `//` and `divmod` for integers, where they are exact and lawful, refuses them on
floats, and gives each float convention an explicit name in `std.math`: the floored `floor_div`,
`floor_mod` and `floor_divmod` (exact value, one rounding, a `round` argument), the existing `fmod`
(truncated, exact) and `remainder` (IEEE, exact), and `remquo` with a fixed quotient width. Yan Agent's
lenient reader reads a Python float `%`, `//` or `divmod` as the floored function, so agent code keeps its
Python result and the canonical form names the convention. `int / int` with a zero divisor keeps the IEEE
result and 3.4 says so.

## Decisions

### D1: `%`, `//` and `divmod` are refused on floats

On every binary float type (`float`, `f32`, `f16`, `bf16`, `f128`), `a % b`, `a // b`, `a %= b`,
`a //= b` and `divmod(a, b)` are type errors, reported with the existing error for an operator its operand
types do not support, with a machine-applicable fix to the D2 function and a note naming `math.fmod` and
`math.remainder`. The fix is offered on `float` where each operand is a name or a number (#2903 items 1 and 4). This includes an operand that is a float only by literal typing (an integer literal
beside a float) or, in Yan Agent, by the `int`-to-`float` reading of an `int` variable.

Options:
- A (chosen): refuse; each convention is a named function.
- B: floored, as Python: `%` is the correctly rounded floored remainder, `//` the correctly rounded floor
  of the exact quotient.
- C: truncated, as C `fmod`, Rust, Java, C#, Kotlin and Julia's `%`.
- D: IEEE nearest: `%` is `remainder`, `//` the nearest-even quotient.

Evidence:
- On integers both laws hold exactly: `a == b*(a//b) + a%b`, and `0 <= a%b < b` for `b > 0` (3.4, RFC
  0046; the solver of 8.6 relies on the second). Under B, measured against exact arithmetic, the float
  remainder is inexact in 8,121 of 100,000 pairs with |a|, |b| ≤ 1000 (so the first law fails there),
  and equals ±b in 3,982 of 20,000 random-bit pairs (`-1e-300 % 1.0 == 1.0`), so the second fails.
  No rounding direction restores both.
- C and D are exact but give the symbols a different meaning on floats from integers; since an integer
  literal types as a float beside one and Yan Agent reads an `int` beside a `float` as `float(x)`, the
  same text `x % 3` would change meaning with an operand's type, silently. D also makes `//` round to
  nearest, which is not floor division.
- IEEE defines no floored or truncated operation, so B and C bind the operator to a Yan choice outside
  the standard; the IEEE operation, `remainder`, already has its name.
- A is forward compatible: a later RFC may give the operators a float meaning without changing any
  program's result. B, C and D cannot be revised without changing results ("not to have to revise stuff
  later on").
- Swift removed float `%` deliberately (SE-0067, after S. Canon's "severe gotchas"); Go and C have no
  float `%`; Zig refuses it unless both operands are comptime-known and positive; Haskell and Ada have no
  float `mod`/`rem`; WebAssembly has no float remainder instruction. No language binds `%` to IEEE
  `remainder`. The languages with a floored float function (Julia `mod`, Kotlin `mod`, Rust `rem_euclid`)
  all document that it is inexact and can return the divisor.

- Decision: A
- Row: R1391

### D2: `math.floor_div`, `math.floor_mod`, `math.floor_divmod`

`floor_div(x: float, y: float, round: Round = NearestEven()) -> float` is the floor of the exact quotient
x/y, rounded once in `round`. `floor_mod(x, y, round)` is the exact x − y·floor(x/y), rounded once.
`floor_divmod(x, y, round) -> tuple[float, float]` is `(floor_div(x, y, round), floor_mod(x, y, round))`
bit for bit. They are tier E, honour all four modes on every backend through one `yan_rt` function, and
join the exact operations of 11.1 that take `round`. Other float widths follow their types, as the rest
of `std.math` (17: "the other widths follow their types"); until then the functions take `float` (#2903 item 1).

Options for the names (C23 and IEEE have none):
- A (chosen): `floor_div`, `floor_mod`, `floor_divmod`: Python's own name for `//` is "floor division",
  Java and Kotlin use `floorDiv`/`floorMod`, snake_case as the rest of `std.math`, and `floor_divmod`
  pairs with the prelude `divmod`.
- B: `fld`, `mod`, `fldmod` (Julia); `mod` alone does not say which convention.
- C: `div_euclid`, `rem_euclid` (Rust); Euclidean differs from floored for y < 0.
- D: `modulo` (Fortran); no quotient.

Evidence:
- The floored quotient is the floor of the exact quotient, not of the rounded one: `floor_div(23.8, -0.7)`
  is −35 while `math.floor(23.8 / -0.7)` is −34. CPython's snapped `(x − fmod(x, y)) / y` misses the
  correctly rounded floor (`-8.132489113199344e-11 // 5.261119392326845e-27` gives
  −15457716327556244, the exact floor −15457716327556242 is representable), and so does Rust's
  `div_euclid` (`11.0.div_euclid(1.1) == 10`, exact floor 9). Exact integer arithmetic on the significands
  (at most about 2,100 bits) followed by one rounding is the only definition with no such cases.
- `round=math.TowardZero()` gives |`floor_mod`| < |y| strictly, the one way to recover the range law;
  the default NearestEven equals CPython's `%` (0 differences in 120,000 measured pairs), Julia's and
  Kotlin's `mod`.
- Not added: a truncated quotient (no C23 name; `math.trunc(x / y)` rounds twice) and Euclidean variants
  (equal to floored for y > 0).

- Decision: A
- Row: R1392

### D3: special values and zero signs of D2

| x | y | `floor_div` | `floor_mod` |
|---|---|---|---|
| NaN | any | NaN | NaN |
| any | NaN | NaN | NaN |
| finite ≠ 0 | ±0 | ±∞, sign of x/y | NaN |
| ±0 | ±0 | NaN | NaN |
| ±∞ | finite ≠ 0 | ±∞, sign of x/y | NaN |
| ±∞ | ±∞ | NaN | NaN |
| ±0 | finite ≠ 0, or ±∞ | zero with the sign of x/y | zero with the sign of y |
| finite ≠ 0 | ±∞, same sign | +0 | x |
| finite ≠ 0 | ±∞, opposite sign | −1 | y |
| finite | finite ≠ 0, exact remainder 0 | floor(x/y) | zero with the sign of y |

Evidence: `floor_div` by zero is `floor` of IEEE division's divideByZero result (7.3), as 3.4's "Float
division by zero follows IEEE"; `floor_mod` by zero and of an infinity are invalid (7.2), as `remainder`
and `fmod`; a zero quotient keeps its sign as roundToIntegral does (5.9); a zero floored remainder takes
the divisor's side ([0, y) or (y, 0]), as CPython (`copysign(0.0, wx)`) and NumPy. CPython raises
`ZeroDivisionError` for y = 0 and gives `inf // 1.0 == nan`; Yan gives the IEEE values (17: "A domain error or overflow gives the IEEE
result, NaN or an infinity, never a panic"). Every NaN result is RFC 0170's canonical positive NaN (R1387), built from its bits in `yan_rt::nan`, so it survives a release build's constant folding.

- Decision: the table
- Row: R1392

### D4: what is promised

- `floor_mod`: zero or the sign of y; |r| ≤ |y|, with equality only when the exact remainder rounds to y;
  under `TowardZero`, |r| < |y|.
- `floor_div`: an integer-valued float, exact when |floor(x/y)| ≤ 2⁵³.
- When both results are exact, x = y·q + r holds exactly; the spec states that it is not promised
  otherwise.
- For integers a, b with |a|, |b| ≤ 2⁵³ and b ≠ 0, `floor_div(float(a), float(b)) == float(a // b)` and
  `floor_mod(float(a), float(b)) == float(a % b)`.
- `math.floor(x / y)` is not `floor_div(x, y)`.

- Decision: as listed
- Row: R1392

### D5: Yan Agent reads a float `%`, `//` or `divmod` as the floored function

The lenient reader reads `a % b`, `a // b`, `a %= b`, `a //= b` and `divmod(a, b)` with a float operand as
`math.floor_mod(a, b)`, `math.floor_div(a, b)`, `a = math.floor_mod(a, b)`, `a = math.floor_div(a, b)`
and `math.floor_divmod(a, b)`, with a note; `--strict` and Yan keep D1's error.

Options:
- A (chosen): the lenient reading.
- B: none; agents get D1's error and its fix.

Evidence: the lenient reader exists to accept Python forms and normalize them to explicit Yan (the
`int`-to-`float` reading, Python slices, `int(s)`); CPython's float `%` on finite operands is exactly D2's NearestEven
`floor_mod`, and D2's `floor_div` differs from CPython's `//` only where CPython is not correctly rounded.
The study "Where models fail when writing yan" (2026-12-01) ranks Python built-ins that agents reach for
among the top costs. The canonical form names the convention, so the operator keeps one meaning.

- Decision: A
- Row: R1393

### D6: `math.fmod` and `math.remainder` unchanged and specified

`math.remainder` is IEEE 754 5.3.1 `remainder` (C23 `remainder`): x − y·n with n nearest x/y, ties even.
`math.fmod` is C23 `fmod`: x − y·trunc(x/y). Both are exact and take no `round`. Special values: y = ±0 or
x = ±∞ gives NaN (IEEE 7.2, C23 Annex F); finite x with y = ±∞ gives x; a zero result has x's sign; a NaN
operand gives NaN. This is what all three backends return today; the row writes it down.

- Decision: as stated
- Row: R1394

### D7: `math.remquo` with a fixed quotient width

`math.remquo(x: float, y: float) -> tuple[float, int]` returns `remainder(x, y)` and an `int` with the sign
of x/y and magnitude |n| mod 2⁶³, where n is the nearest quotient; the `int` is n itself when |n| < 2⁶³.
Special values as `remainder`, with quotient 0.

Options:
- A (chosen): 63 bits.
- B: 3 bits, C23's minimum (C leaves the count to the implementation; glibc and musl differ, so it is not
  deterministic as C states it).
- C: leave `remquo` out.

Evidence: determinism needs a fixed count; the long division of D2 yields every quotient bit at no extra
cost, and 63 bits make the result the exact quotient whenever it fits in `int`.

- Decision: A
- Row: R1394

### D8: integer `%`, `//`, `divmod` unchanged

They stay floored and exact, with kind `div_zero` for a zero divisor (3.4, RFC 0046). With D1 the
operators have one meaning wherever they type-check, and D4's last two points tie the float functions to
the integer operators.

- Decision: unchanged
- Row: R1391

### D9: `int / int` with a zero divisor is IEEE

`a / b` on two `int`s with b = 0 is +∞ for a > 0, −∞ for a < 0 and NaN for a = 0: `convertFromInt` then
IEEE `division` (an integer zero converts to +0.0). 3.4's sentence becomes "`//` and `%` on integers panic
with kind `div_zero` when the divisor is zero; `int / int` with a zero divisor gives ±∞ or NaN, as float
division".

Options:
- A (chosen): IEEE, as every backend does today.
- B: panic `div_zero`, as CPython's `ZeroDivisionError`.

Evidence: IEEE 5.4.1, 7.2, 7.3; 3.4 already makes float division by zero IEEE and `int / int` a correctly
rounded `float`; under B, `a / b` and `a / float(b)` would differ, and every `int / int` would need a check.

- Decision: A
- Row: R1395

## Spec changes

- 3.4: the floored bullet is restricted to integers and points to `std.math` for floats (D1, D8); the
  `div_zero` bullet is reworded (D9).
- 11.1: `floor_div`, `floor_mod`, `floor_divmod` join the exact operations that take `round` (D2).
- 14: the lenient-reader row N61 (D5); 25: the N range becomes N01 to N61.
- 17 (`std.math`): the four new functions, D2 to D4, D6's special values, D7.
- 17.2: `divmod` on a float is D1's error (D1).

## Negative results

- The floor of the rounded quotient is not the floored quotient: `math.floor(23.8 / -0.7)` is −34, the exact floor is −35. NumPy's `floor_divide` and any `floor(a / b)` definition share the error; it is why D2 divides the significands exactly.
- CPython's `//` (`float_floor_div`, `(x − fmod(x, y)) / y` snapped to an integer) is not correctly rounded: `-8.132489113199344e-11 // 5.261119392326845e-27` gives −15457716327556244 where the exact floor −15457716327556242 is representable. Its `%` is (0 differences against the exact floored remainder, rounded to nearest, in 120,000 pairs), so D5's lenient reading equals CPython's `%` and differs from its `//` only at such misses.
- Rust's `f64::div_euclid` is `(self / rhs).trunc()` corrected by one: `11.0.div_euclid(1.1)` is 10, the exact Euclidean quotient 9 (rust-lang internals thread below). `rem_euclid` can return `rhs` itself.
- A floored float `%` with a rounding direction that keeps both integer laws does not exist: rounding toward zero keeps |r| < |y| but not x = y·q + r, and nearest keeps neither in general (D1's measurements).
- `floor_mod` as `x - y * floor_div(x, y)` in binary64 differs in at least one bit from the exact floored remainder, rounded to nearest, on 160 of the 400 generated pairs of `floored_cases.txt` (Python, the correctly rounded `floor_div` as q); the shipped function takes the exact `fmod` and adds y once, rounded once, when the signs differ.

## Implementation

- `yan_rt::math::floor_div`, `floor_mod` and `remquo_q` (`crates/yan-rt/src/math/floored.rs`), on integer significands with `num-bigint`; 400 pairs in `floored_cases.txt` checked against Python `fractions` in all four modes, in debug and release builds.
- The interpreter binds the four functions; MIR lowers `floor_div` and `floor_mod` through the existing rounded-operation call (ops 6 and 7), `floor_divmod` to two such calls and `remquo` to `remainder` plus the new `remquo_q` runtime call, so Cranelift and yan-machine run the same Rust code. `examples/difftest/floored.yag` compares the three backends over 224 pairs.
- Elaboration: `crates/yan-elab/src/lower/floored.rs` reports D1's E201 with its fix and note, and performs D5's reading; a module whose text has `%`, `//`, `%=`, `//=` or `divmod` sees `std.math`.

## Sources

- IEEE 754-2019: https://doi.org/10.1109/IEEESTD.2019.8766229
- IBM z/OS `remainder` (quotes 5.3.1): https://www.ibm.com/support/knowledgecenter/en/SSLTBW_2.2.0/com.ibm.zos.v2r2.bpxbd00/rremdr.htm
- Intel Fortran `IEEE_REM`: https://www.intel.com/content/www/us/en/docs/fortran-compiler/developer-guide-reference/2025-2/ieee-rem.html
- Linux `fmod(3)`, `remainder(3)`, `remquo(3)`: https://man7.org/linux/man-pages/man3/fmodf.3.html, https://www.man7.org/linux/man-pages/man3/remainder.3.html, https://www.man7.org/linux/man-pages/man3/remquo.3.html
- CPython `floatobject.c`: https://llvm.googlesource.com/third_party/cpython/+/refs/heads/main/Objects/floatobject.c
- Julia division and remainder: https://docs.w3cub.com/julia~1.11/base/math/index
- Rust `f64`, `Rem`, `div_euclid` bug: https://doc.rust-lang.org/std/primitive.f64.html, https://doc.rust-lang.org/std/ops/trait.Rem.html, https://internals.rust-lang.org/t/bug-rounding-error-that-break-the-ensurance-of-f32-div-euclid/21917
- Swift `remainder(dividingBy:)`, removal of float `%`, SE-0067: https://developer.apple.com/documentation/swift/floatingpoint/remainder(dividingby:).md, https://forums.swift.org/t/proposal-remove-operator-for-floating-point-types/649, https://github.com/apple/swift-evolution/blob/fb1368a6a5474f57aa8f1846b5355d18753098f3/proposals/0067-floating-point-protocols.md
- Zig operators: https://ziglang.org/documentation/master/#mod
- Go `math.Mod`, `math.Remainder`, spec: https://go.dev/src/math/mod.go, https://go.dev/src/math/remainder.go, https://go.dev/ref/spec
- Java remainder operator: https://techshelps.github.io/MSDN/VJREF/html/15_16_3.htm
- .NET `Math.IEEERemainder`: https://msdn2.microsoft.com/en-us/library/system.math.ieeeremainder.aspx
- Kotlin `Double.mod`: https://kotlinlang.org/api/core/kotlin-stdlib/kotlin/mod.html
- Haskell `Data.Fixed`: https://hackage-content-origin.haskell.org/package/base-4.17.0.0/docs/Data-Fixed.html
- Ada RM A.5.3: https://ada-rapporteur-group.github.io/ARM/Ada_2012/RM-A-5-3.html
- gfortran `MODULO`: https://gcc.gnu.org/onlinedocs/gfortran/MODULO.html
- NumPy `remainder`, `fmod`: https://docs.w3cub.com/numpy~2.4/reference/generated/numpy.remainder, https://numpy.org/devdocs/reference/generated/numpy.fmod.html
- Mojo `SIMD`: https://mojolang.org/docs/std/simd/SIMD/
- WebAssembly Core 2: https://www.w3.org/TR/2026/CRD-wasm-core-2-20260727/
