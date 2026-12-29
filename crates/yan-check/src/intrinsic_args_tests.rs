//! An intrinsic's arguments have its operand types (#4574): a `Str`, a `bool`, an integer of
//! another width, an `f64` at an integer op and an integer at an `f64` op are E201 at the
//! argument, as is an integer literal its operand type does not hold (R656); a shift amount is
//! any fixed-width integer, and well-typed calls of every kind of operand are clean.

use crate::check;

/// `(code, line, message)` of each error of `main` with `body` from line 3.
fn errors(body: &str) -> Vec<(String, u32, String)> {
    let src = format!("module t\nfn main() -> Unit {{\n{body}    ret ()\n}}\n");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line, d.message))
        .collect()
}

/// The lines of the E201s of `body`, after checking every error is one.
fn e201_lines(body: &str) -> Vec<u32> {
    let es = errors(body);
    assert!(es.iter().all(|(c, ..)| c == "E201"), "{es:?}");
    es.into_iter().map(|(_, l, _)| l).collect()
}

#[test]
fn ill_typed_operands() {
    let body = "    let s: Str = \"abc\"
    let b: bool = true
    let w: u16 = 7
    let f: f64 = 1.5
    let i: i32 = 2
    let n1: u8 = add_checked_u8(let s, let 1)
    let n2: i64 = add_checked_i64(let b, let 1)
    let n3: u8 = add_checked_u8(let w, let 1)
    let n4: i64 = add_checked_i64(let f, let 1)
    let n5: i64 = mul_checked_i64(let 2, let 2.5)
    let n6: f64 = add_f64(let i, let f)
    let n7: bool = eq_bool(let b, let 1)
    let n8: i32 = trunc_f64_i32(let i)
    let n9: f64 = to_f64_i32(let f)
    let n10: u8 = checked_as_u16_u8(let i)
";
    assert_eq!(e201_lines(body), [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]);
    let es = errors(body);
    assert!(es[0].2.contains("expected `u8`"), "{es:?}");
    assert!(es[5].2.contains("expected `f64`"), "{es:?}");
}

#[test]
fn an_operand_literal_fits_its_type() {
    let body = "    let a: u8 = add_checked_u8(let 300, let 1)
    let b: u8 = add_checked_u8(let 255, let 0)
    let c: i8 = sub_checked_i8(let -129, let 0)
    let d: f64 = add_f64(let 9007199254740993, let 0)
    let e: f64 = add_f64(let 9007199254740992, let 0)
";
    assert_eq!(e201_lines(body), [3, 5, 6]);
    let es = errors(body);
    assert!(es[0].2.contains("`300` does not fit in `u8`"), "{es:?}");
}

#[test]
fn a_shift_amount_is_any_fixed_width_integer() {
    let body = "    let x: u8 = 1
    let n: u32 = 3
    let s: Str = \"3\"
    let a: u8 = shl_u8(let x, let n)
    let b: u8 = rotate_left_u8(let x, let 9)
    let c: u8 = shr_u8(let x, let s)
    let d: u8 = shl_u8(let n, let 1)
";
    assert_eq!(e201_lines(body), [8, 9]);
    let es = errors(body);
    assert!(es[0].2.contains("`shr_u8` does not take a `Str`"), "{es:?}");
}

#[test]
fn well_typed_operands_are_clean() {
    let body = "    let x: u8 = 1
    let i: i64 = 4
    let f: f64 = 2.5
    let w: u3 = 5
    let a: u8 = add_checked_u8(let x, let 1)
    let q: f64 = div_i64(let i, let 3)
    let t: i64 = trunc_f64_i64(let f)
    let g: f64 = to_f64_u8(let x)
    let c: u16 = wrap_as_u8_u16(let x)
    let k: i64 = count_ones_u3(let w)
    let p: bool = lt_f64(let f, let 3)
    let e: bool = and_bool(let true, let false)
";
    assert_eq!(errors(body), []);
}
