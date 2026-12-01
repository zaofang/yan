# 0149: the rest of the format mini-language

- Status: accepted
- Research: #2227, from the completeness gap audit (`docs/research/2026-11-30-completeness-gap-audit.md`)
- Rows: R1297 to R1299

## Summary

R1029 gives f-string format specs CPython 3.12's meaning but leaves `e`, `g`, `%`, `x`, `b`, `o`, `#`, `_`, a precision with no type, `f` on an `int` and `0` with `,` as E017. Real programs reach for all of them: hex dumps, scientific output, percentages, aligned tables. This RFC takes the rest of CPython's mini-language, `[[fill]align][sign][z][#][0][width][grouping][.precision][type]`, so a Yan Agent f-string prints what the same Python f-string prints.

## Decisions

### D1: float layouts

Recommended: a `float`, or an `int` converted as `float(x)`, takes `e`, `E`, `f`, `F`, `g`, `G` and `%` with CPython's layouts: the exact binary value rounded half to even at the precision (default 6), an exponent of a sign and at least two digits, `g` switching to the exponent below `1e-4` or at `10**p` and dropping trailing zeros, `%` as `f` of `100 * x` followed by `%`. A precision with no type is `g` that switches one digit earlier and keeps `.0` on a whole number. The upper-case types also upper-case `nan`, `inf` and the `e`. `#` keeps the point and the trailing zeros. `z` shows a zero that rounds from a negative value without its sign. A NaN never shows a sign.

Prior art: CPython 3.12 `format()`, whose layouts are defined by `PyOS_double_to_string`; Rust's `{:e}` and `{:.N}` give the same correctly rounded digits. Checked by 120,064 calls against CPython 3.13 (300 random bit patterns, 300 uniform and 300 log-uniform values, every type with and without `#` at precisions 0 to 17): all equal but two `repr` ties, a separate bug of plain `str(x)` (#2379).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance, cmsg_01SJnkFw57Nxa3jfs4D1y1QnQ8UbWjZVBib4v4rBUaYf4v)
- Row: R1297

### D2: integer radix types and `_`

Recommended: an `int` or `bigint` takes `x`, `X`, `b` and `o`; `#` prefixes `0x`, `0X`, `0b` or `0o` after the sign. `_` groups by four for those types and by three otherwise; `,` with a radix type, both `,` and `_`, and a precision on an integer type are E017, as CPython rejects them.

Prior art: CPython 3.12 (PEP 515 for `_`); Rust's `{:#x}` agrees on the prefixes. Alternative: Rust's layout, where `{:#010x}` counts the prefix in the zero padding the same way; CPython was kept because the surface already follows it.

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance)
- Row: R1298

### D3: zero padding with groups, and `str` options

Recommended: fill `0` after the sign (the `0` flag, or `0=`) pads inside the groups, so `{1234:08,}` is `0,001,234` and the result never starts with a separator. The `0` flag sets fill `0` when no fill is written and, on a number with no align, align `=`; so on a `str` it fills on the right. A precision on a `str` keeps that many chars. A sign, `z`, `#`, grouping or `=` on a `str` is E017.

Prior art: CPython 3.12 (`_PyUnicode_InsertThousandsGrouping` with a minimum width; the `0` flag change of bpo-27772 in 3.10).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance)
- Row: R1299

### D4: what stays E017

Recommended: `n` stays E017. It is CPython's locale-aware `d` or `g`; Yan has no process locale, and localized formats are `@yan/i18n` as for `strftime` (R602), so a program that wants grouping writes `,` or `_`. The `c` type and the float types on a `bigint` stay E017 until their conversions are settled (#2384).

- Decision: Accepted as written (Antonio, 2026-11-30, standing acceptance)
- Row: R1297

## Spec changes

- 17.3, the format specs paragraph (R1029, R1297 to R1299).

## Implementation

`crates/yan-elab/src/lower/fmtspec.rs` parses the whole grammar and picks the layout; `yan_rt::fmt::float_spec` does the float digits for every backend through a new intrinsic `std.fmt.show_float`; the prelude's `fmt_num` (sign, prefix, groups, padding), `fmt_radix` (any integer's decimal text to base 2, 8 or 16, so `bigint` needs nothing more) and `fmt_cut` replace `fmt_sign` and `fmt_group`. 5,117 generated f-strings over `int`, `bigint`, `float` and every option print what CPython prints on the interpreter, Cranelift and the machine. The existing case `lints/fstring_unsupported_spec.yag` expected E017 for `e`; a lead change moves it to `n` (#2385).
