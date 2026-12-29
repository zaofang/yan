//! An integer literal fits the type it is bound at (R656, #4560): an integer type whose range
//! holds its value, or a binary float type that holds it exactly. E201, with the surfaces'
//! message, at each site where a literal takes a type: a `let`, an assignment, an argument of a
//! module, generic or std function, a `ret`, a record, variant or generic record field, an
//! `Option`, a tuple's parts, a list's elements, a `match` pattern and a range pattern's bounds,
//! a `let` pattern, a constant, a field default and an index.

use crate::check;

fn errors(src: &str) -> Vec<(String, u32, String)> {
    let src = format!("module t\n{src}");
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

/// The lines of the E201s of `src`, after checking every error is one.
fn e201_lines(src: &str) -> Vec<u32> {
    let es = errors(src);
    assert!(es.iter().all(|(c, ..)| c == "E201"), "{es:?}");
    es.into_iter().map(|(_, l, _)| l).collect()
}

/// `main` with `body` from line 3.
fn main_with(body: &str) -> String {
    format!("fn main() -> Unit {{\n{body}    ret ()\n}}\n")
}

#[test]
fn integer_boundaries() {
    let body = "    let a: u8 = 255
    let b: u8 = 256
    let c: i8 = -128
    let d: i8 = -129
    let e: i8 = 127
    let f: i8 = 128
    let g: u8 = -1
    let h: u8 = -0
    let i: i128 = -170141183460469231731687303715884105728
    let j: i128 = 170141183460469231731687303715884105728
    let k: u128 = 340282366920938463463374607431768211455
    let l: u128 = 340282366920938463463374607431768211456
    let m: i64 = 9223372036854775807
    let n: i64 = 9223372036854775808
    let o: u64 = 18446744073709551615
    let p: u3 = 7
    let q: u3 = 8
    let r: {x: u8 | true} = 256
";
    assert_eq!(
        e201_lines(&main_with(body)),
        vec![4, 6, 8, 9, 12, 14, 16, 19, 20]
    );
}

#[test]
fn hex_octal_and_binary_literals() {
    let body = "    let a: u8 = 0xff
    let b: u8 = 0x1_00
    let c: u8 = 0o377
    let d: u8 = 0b1_0000_0000
    let e: i8 = -0x80
    let f: i8 = -0x81
";
    assert_eq!(e201_lines(&main_with(body)), vec![4, 6, 8]);
}

#[test]
fn binary_floats_take_exact_values_only() {
    let body = "    let a: f64 = 9007199254740992
    let b: f64 = 9007199254740993
    let c: f64 = -9007199254740993
    let d: f64 = 18014398509481984
    let e: f32 = 16777216
    let f: f32 = 16777217
    let g: f16 = 65504
    let h: f16 = 65536
    let i: bf16 = 257
    let j: dec128 = 9007199254740993
    let k: f64 = 170141183460469231731687303715884105728
    let l: f64 = 340282366920938463463374607431768211455
";
    assert_eq!(e201_lines(&main_with(body)), vec![4, 5, 8, 10, 11, 14]);
}

#[test]
fn the_message_is_the_surfaces() {
    let es = errors(&main_with(
        "    let a: u8 = 300\n    let b: i64 = 9223372036854775808\n",
    ));
    let msgs: Vec<&str> = es.iter().map(|(_, _, m)| m.as_str()).collect();
    assert_eq!(
        msgs,
        [
            "`300` does not fit in `u8`",
            "`9223372036854775808` does not fit in `i64`; use `bigint`"
        ]
    );
}

#[test]
fn assignments_arguments_and_results() {
    let src = "fn f(let x: u8) -> Unit {
    ret ()
}

fn g[T: Type](let x: T) -> Unit {
    ret ()
}

fn h() -> u8 {
    ret 256
}

fn main() -> Unit {
    var n: u8 = 1
    n = 256
    f(let 256)
    f(let 255)
    g[u8](let 256)
    var xs: List[u8] = std.list.new[u8]()
    std.list.append[u8](inout xs, sink 256)
    let s: Str = std.fmt.show[i8](let 128)
    let ys: List[i64] = std.list.new[i64]()
    let y: Option[i64] = std.list.get[i64](let ys, let 9223372036854775808)
    ret ()
}
";
    assert_eq!(e201_lines(src), vec![11, 16, 17, 19, 21, 22, 24]);
}

#[test]
fn fields_tuples_and_options() {
    let src = "record R { b: u8 }
record P[T: Type] { a: T }
sum S { A { n: u8 }, B }

fn main() -> Unit {
    let r: R = R { b: 257 }
    let p: P[u8] = P[u8] { a: 256 }
    let s: S = A { n: 999 }
    let o: Option[u8] = Some { value: 256 }
    let t: Tuple(u8, i8) = (4, -129)
    let u: Tuple(u8, i8) = (255, -128)
    ret ()
}
";
    assert_eq!(e201_lines(src), vec![7, 8, 9, 10, 11]);
}

#[test]
fn patterns() {
    let src = "fn a(let v: u8) -> i64 {
    match v {
        300 => { ret 1 }
        _ => { ret 2 }
    }
}

fn b(let v: u8) -> i64 {
    match v {
        0 ..= 256 => { ret 1 }
        _ => { ret 2 }
    }
}

fn c(let v: Option[u8]) -> i64 {
    match v {
        Some { value: 256 } => { ret 1 }
        _ => { ret 2 }
    }
}

fn d(let v: f64) -> i64 {
    match v {
        9007199254740993 => { ret 1 }
        _ => { ret 2 }
    }
}

fn e(let v: u8) -> i64 {
    match v {
        0 ..= 255 => { ret 1 }
        _ => { ret 2 }
    }
}

fn main() -> Unit {
    let (x, 300): Tuple(i64, u8) = (1, 2)
    ret ()
}
";
    assert_eq!(e201_lines(src), vec![3, 10, 17, 24, 38]);
}

#[test]
fn constants_and_field_defaults() {
    let src = "const a: u8 = 255
const b: u8 = 300
const c: Tuple(u8, i8) = (1, -129)
const d: List[u8] = [1, 256]
const e: f64 = 9007199254740993
record R { n: u8 = 256 }
sum S { A { n: i8 = -129 }, B }

fn main() -> Unit {
    ret ()
}
";
    assert_eq!(e201_lines(src), vec![3, 4, 5, 6, 7, 8]);
}
