# 0170: IEEE 754 sign-bit operations, canonical NaN results and the conformance statement

- Status: accepted (decided by an agent under the lead's standing acceptance of 2026-11-30, #2437, and his "stick to everything ieee as possible" of 2026-12-04)
- Research: "IEEE 754 sign-bit operations, NaN determinism and the conformance statement" (Claude Doc, 2026-12-04; link in `docs/research/README.md`)
- Decision issue: #2899
- Rows: R1386 (D1), R1387 (D2, D3 parsing, D4, D5), R1388 (D3 `Wire`), R1389 (D6), R1390 (D7)

## Summary

The IEEE 754-2019 audit (#2892) found that unary minus on a float is `-1.0 * x` (R851), so `-x` never flips the sign of a NaN (item 3), and that the sign of a NaN produced by arithmetic is the CPU's: negative on x86, positive on AArch64 and RISC-V, observable through `copysign`, so one program prints different results on two targets against law 7 (item 4). It also found no written statement of which IEEE features Yan omits (item 11). This RFC makes `-x` the IEEE `negate` operation, keeps `abs` and `copysign` as sign-bit operations, makes every other operation that returns a NaN return the canonical positive quiet NaN on every backend (RISC-V's rule and WebAssembly's deterministic profile), fixes what parsing, printing, `Wire` and foreign values do with a NaN's sign and payload, lets `fast_math` scopes skip the canonicalization, updates the W852 identity check, and writes the conformance statement as one row. Lead's rules (2026-12-04): "Yeah we should stick to everything ieee as possible. We want correctness and not to have to revise stuff later on"; "Correctness first".

## Decisions

### D1: unary minus on a float is IEEE `negate`

`-x` on `float` (`f64`) or `f32` lowers to the new Yan Core scalar operation `neg_f64` or `neg_f32`, which returns `x` with its sign bit reversed and every other bit unchanged, NaNs included (IEEE 754-2019 5.5.1). It never quiets or canonicalizes. Native code is Cranelift `fneg`; the interpreter and yan-machine use Rust's unary `-`, which Rust guarantees to be bitwise. Raise prints `neg_f64(x)` as `-x`; the `Negated` mark is kept only on the integer lowering `0 - x`. A negative float literal is still literal text. `abs` and `copysign` are the IEEE sign-bit operations of 5.5.1 on every backend (measured bitwise on interp, cranelift and machine), and stay outside D2.

Options:
- A (chosen): `negate`.
- B: keep `-1.0 * x`; `-nan` would be the positive NaN under D2, not IEEE and unlike every surveyed language.
- C: `0.0 - x`; wrong at `+0.0` and at NaN.

Evidence:
- IEEE 754-2019 5.5.1: `negate(x)` copies `x` with the sign bit reversed and is not `subtraction(0, x)`. JLS 15.4 maps Java's unary minus to negate ("`-x` cannot generally be replaced by `(0.0 - x)`"); Rust lists unary `-`, `abs` and `copysign` as operations that "exactly preserve the bit pattern ... except for possibly changing the sign bit"; WebAssembly exempts `fneg`, `fabs` and `fcopysign` from its NaN rule; RISC-V's sign-injection instructions "do not ... canonicalize NaNs".
- On x86 today `copysign(1.0, -(0.0 / 0.0))` is `-1.0`, as is `copysign(1.0, 0.0 / 0.0)`; CPython gives `1.0` for the first.

- Decision: A
- Row: R1386 (replaces the float half of R851)

### D2: the canonical NaN

Every float operation that returns a NaN returns the canonical quiet NaN, binary64 `0x7FF8000000000000` and binary32 `0x7FC00000` (positive sign, only the quiet bit of the significand set), on every backend and target. The exceptions are copy and the sign-bit operations `negate`, `abs` and `copysign` (D1), and an operation that returns one of its operands unchanged (`min`, `max`, a conditional, a container read). The rule covers `+`, `-`, `*`, `/` (including `int / int`), `sqrt`, `fma`, the exact operations with `round=`, `sum`, `dot`, `sum_exact`, `dot_exact`, every `std.math` function, conversions between float formats, and so the constant `math.nan`. Yan code therefore makes exactly two NaN values per format, the canonical NaN and its negation.

Options:
- A (chosen): canonical positive NaN.
- B: the target's NaN (Rust, LLVM, WebAssembly's default, Go, CPython).
- C: collapse NaN bits only where observed (Java `doubleToLongBits`, `StrictMath.copySign`).
- D: the x86 default NaN (negative).
- E: IEEE 6.2.3 payload propagation with a fixed operand order.

Evidence:
- B breaks law 7, as measured, and is why RFC 0169 D4 could not use IEEE totalOrder. C hides the sign that D1 sets, against 5.5.1. D costs the same as A (propagated NaNs still need fixing) and disagrees with every other system's canonical NaN. E keeps a "should" that A meets for every Yan-made NaN anyway (they all carry the canonical payload) and costs a branch per NaN operand.
- IEEE 754-2019 6.3 leaves the sign of a NaN result unspecified "even when there is only one input NaN", and 6.2.3's payload propagation is a "should", so A conforms.
- RISC-V F 20.1.3 makes A its hardware rule ("if the result of a floating-point operation is NaN, it is the canonical NaN. The canonical NaN has a positive sign and all significand bits clear except the MSB"; propagation was rejected as "increased hardware cost" and not portable). WebAssembly's deterministic profile: "All NaN values generated by floating-point instructions are canonical and positive." Cranelift's `enable_nan_canonicalization` (used by Wasmtime) selects the same value; Java's `doubleToLongBits` collapses to it; it is ARM's default NaN and LLVM's constant-folded NaN (RFC 3514).
- Cost (callgrind, x86_64, Cranelift 0.137.1, kernel of 10 NaN-capable operations per iteration): at `opt_level=none`, 20.0 instructions per iteration without canonicalization, 60.0 with a scalar `fcmp uno` + `select` after each operation (+4 per operation), 100.0 with Cranelift's flag (+8). Yan's native code for the same kernel is 102.0 per iteration today; the scalar sequence is estimated at +37 percent on this all-arithmetic worst case. Native code therefore uses its own scalar sequence, not the flag, which is also blind to runtime calls. One Rust definition in `yan_rt::nan` serves the interpreter, yan-machine and every runtime float function; a test checks the Cranelift sequence against it bit for bit. Faster forms (dropping the check where facts rule NaN out, AArch64 FPCR.DN) are Fast-stage work.

- Decision: A
- Row: R1387 (with D3's parsing, D4 and D5)

### D3: parsing, printing, `Wire`, hashing and bits

- `str.parse_float` and `float(s)` read `nan` (any case) as the canonical NaN and `-nan` as its negation; `snan` stays `None` (R909). C `strtod`, Rust and CPython keep the written sign.
- Printing is unchanged: a NaN prints `nan` without a sign in every form (`{x:+}` is `+nan`), CPython's output (R1297), which IEEE 5.12.1 allows.
- `Wire` encodes a NaN as the canonical NaN with the value's sign, and decodes any NaN bit pattern as the canonical NaN with that pattern's sign. `decode(encode(x))` is then bitwise `x` for every float Yan code makes, R402's local equivalence is the identity, and replay (R305) reproduces a negative NaN. The spec already says "NaN payloads are canonicalized"; the code also dropped the sign, which RFC 8949 does only when "there is no intent to support NaN payloads", and Yan now has two distinguishable NaNs.
- Floats have no `Hash` (R1382); content hashes see `Wire` bytes. JSON still refuses NaN.
- When std gains `to_bits` (#2892 items 9, 10) it returns the value's bits.

- Decision: as above
- Row: R1388 (`Wire`; parsing goes with D2 in R1387)

### D4: foreign values are copied

A float from an `extern` function, through a `Ptr`, or from an Arrow or Parquet buffer keeps its bits (IEEE copy), payload and signaling bit included; copy and the sign-bit operations keep them, and any arithmetic returns the canonical NaN (D2). Canonicalizing at every foreign boundary was rejected: it costs a compare per value and alters bits C code handed over.

- Decision: copy
- Row: R1387

### D5: relaxed scopes

Inside `with fast_math:` and `@fast_math` (R821, `uses nondet`) the sign and payload of a NaN result are not specified, so the canonicalization may be skipped there. A NaN is still a NaN. This joins the sign of zero in R821's relaxed set.

- Decision: relax
- Row: R1387 (amends the R821 bullet)

### D6: W852 checks NaN signs

The exact IEEE evaluator of the accuracy lint (R1385, #2898) treated every NaN as equal "since 6.3 leaves the sign of a NaN result unspecified". Under D1 and D2 Yan specifies it, so the evaluator tells `+NaN` from `-NaN`: an arithmetic NaN is `+NaN`, `neg` reverses the sign, and an input may be either. Run over the table, it rejects every rule whose sides differ in a NaN's sign, which is wider than the draft's list: `negate` outermost on one side and arithmetic on the other (`neg-mul`, `neg-div`, `neg-add`, `cancel-sub`, `cancel-under`), and a bare operand against arithmetic (`cancel-left`, `cancel-right`, `sqrt-square`, `mul-one`, `div-one`, `add-zero`: `-NaN * 1.0` is `+NaN`). Each is kept only where the `pre` facts rule a NaN out of the operand or result that carries the sign.

- Decision: as above
- Row: R1389 (replaces R1385's "a NaN equal to any NaN")

### D7: the IEEE 754 conformance statement

11.1 gets one row listing what Yan does not provide and what it does instead:

1. No status flags (5.7.4) and no flag raising (7.2 to 7.6): every exception returns its default result and nothing else. Global flags would make results depend on the schedule under `par` (law 7).
2. No alternate exception handling (clause 8); the only exception that stops a program is a failed float-to-integer conversion, which panics `overflow` (R1384).
3. No signaling NaNs: no Yan operation makes one, `"snan".parse_float()` is `None`, and one from foreign code (D4) is quieted by any arithmetic without signaling.
4. No NaN payload propagation (6.2.3) and a specified NaN sign (6.3): D2.
5. No rounding-direction attributes (4.1 to 4.3): `roundTiesToEven` everywhere, the other three directions as the explicit `round=` argument of `add sub mul div sqrt fma`, `sum_exact`, `dot_exact` and libm (R504); conversions from integers and decimal text round to nearest even.
6. Value-changing optimizations (10.4) only inside `fast_math` scopes under `uses nondet` (R821, D5).
7. Formats: binary64 everywhere, binary32 on the interpreter (R1383), others refused until implemented, decimal128 as `dec128`.
8. Required operations not yet provided, each a tracked gap: hexadecimal-significand conversions (5.12.3), conversions for every integer type (5.4.1, 5.8), float-valued `roundToIntegral*` and `logB` (5.3), the 5.7.2 predicates, `totalOrder` (5.10), `minimum`/`maximum` (9.6).

A separate panic kind `invalid` for item 2 was weighed and rejected: 5.8 makes NaN and an out-of-range value the same invalid exception, so R1384's one kind already matches it, and a new kind changes the closed list of 8.3 (R1338) for a name.

Evidence: Java, JavaScript, Go and Rust omit flags, signaling NaNs and alternate handling in the same way; writing the omissions down is what lets a reader rely on the rest.

- Decision: as above
- Row: R1390

## Spec changes

- 11.1: new bullets "Sign-bit operations" (D1), "NaN results" (D2, D3 parsing and printing, D4), "IEEE 754 conformance" (D7); accuracy-lint sentence (D6).
- 7.7, Math library bullet: the `Wire` sentence becomes D2's rule and D3's `Wire` rule; Relaxed floats bullet (R821): D5.
- 9, R402: NaN canonicalization keeps the sign (D3).
- 16.5, marks table: `Negated` on integer subtraction only; float unary minus is `neg_f64` (D1).
- Yan Core scalar operations, where enumerated: `neg_f64`, `neg_f32` (D1).

## Implementation

- `yan_rt::nan` (new): the canonical NaN constants built from bits (never `f64::NAN`, whose bits Rust does not promise), `canon`, `canon32`, `canon_signed`, the sign-bit operations and the binary64 operations; `yan_rt::math`, the `yan_rt::abi` float functions, `div_i128`, `sum_f64` and `f32_arith` canonicalize through it; `text::parse_float`, CLI float arguments and `yan_rt::wire` keep the sign per D3.
- Elaboration: `-x` on a float lowers to `neg_f64`/`neg_f32` (`lower/floats.rs`); raise prints `neg_*` as `-x` and keeps `Negated` for the integer form only.
- MIR: `ScalarOp::Neg` at `F64` (`lower/call.rs`); Cranelift `fneg`, and `yan-cg-cranelift/src/nan.rs`, which emits `fcmp uno` + `select` after inline `fadd fsub fmul fdiv` (also the narrow-integer `/`). Relaxed blocks canonicalize too for now; D5 permits skipping it, a Fast-stage step.
- Interpreter (tree walker, register VM, `std.math`) and yan-machine: the shared `yan_rt::nan` operations.
- W852 evaluator: signed NaN, guards added where it finds a counterexample.
- Cases for D1, D2, D3 and D6, difftest programs, a bit-for-bit Rust test of the Cranelift sequence against `yan_rt::nan`, and a callgrind figure for native cost in the PR.

## Sources

- IEEE 754-2019: https://doi.org/10.1109/IEEESTD.2019.8766229
- Agner Fog, NaN propagation (754 working-group background): https://grouper.ieee.org/groups/msc/ANSI_IEEE-Std-754-2019/background/nan-propagation.pdf
- 754 NaN sign rule as quoted on llvm-dev: https://lists.llvm.org/pipermail/llvm-dev/2018-August/125747.html
- RISC-V F extension 20.1.3, 20.1.7: https://docs.riscv.org/reference/isa/v20260120/unpriv/f-st-ext.html
- WebAssembly profiles: https://webassembly.github.io/spec/core/appendix/profiles.html ; numerics: https://webassembly.github.io/spec/core/exec/numerics.html ; design issue 1463: https://github.com/WebAssembly/design/issues/1463
- Wasmtime deterministic execution: https://docs.wasmtime.dev/examples-deterministic-wasm-execution.html ; Cranelift pass: https://docs.wasmtime.dev/api/src/cranelift_codegen/nan_canonicalization.rs.html
- Rust RFC 3514: https://rust-lang.github.io/rfcs/3514-float-semantics.html ; NaN bit patterns: https://doc.rust-lang.org/std/primitive.f32.html#nan-bit-patterns ; `f64::NAN`: https://doc.rust-lang.org/std/primitive.f64.html
- Java `Double`: https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/lang/Double.html ; `StrictMath.copySign`: https://cr.openjdk.org/~darcy/6908131.1/src/share/classes/java/lang/StrictMath.java.html ; JLS 15.4: https://docs.oracle.com/javase/specs/jls/se21/html/jls-15.html
- ECMA-262 25.1.3.17 (mirror): https://read262.netlify.app/structured-data/arraybuffer-objects
- Go `math.NaN`: https://go.dev/src/math/bits.go
- QEMU softfloat per-target NaN rules: https://fuchsia.googlesource.com/third_party/qemu/+/refs/tags/v7.0.0-rc0/fpu/softfloat-specialize.c.inc
- Julia NaN payload discussion: https://discourse.julialang.org/t/does-anybody-anywhere-care-about-nan-payloads/94152
- RFC 8949 4.2.2: https://www.rfc-editor.org/rfc/rfc8949.html
