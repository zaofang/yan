//! A string literal has the built-in `Str`, so it is E201 wherever a module that declares its
//! own `Str` gives it that type (R1274, #4438): a `ret`, a `let`, a field, an argument of a
//! module function, a function value, a generic callee or a std type parameter at `Str`, a
//! pattern and a `fail`. A std parameter written `Str` is the built-in (R1498), so a literal
//! still fits it.
//!
//! Beside a module's own `Str`, `CStr` or `Unit`, Yan Core spells the built-in by its full path,
//! `std.text.Str`, `std.ffi.CStr` and `std.prelude.Unit` (RFC 0234 D1, #4447): a std result or
//! parameter, a string or unit literal and a value of the module's own type never fit each
//! other, and the full path names the built-in.

use crate::check;

/// The E201 diagnostics of `src` after a `module t` line, by line and column, with the message
/// of the first.
fn e201(src: &str) -> (Vec<(u32, u32)>, String) {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let ds: Vec<_> = (check("t.yir", &src, &m.unwrap()).into_iter())
        .filter(|d| d.code == "E201")
        .collect();
    let first = ds.first().map(|d| d.message.clone()).unwrap_or_default();
    (
        ds.iter().map(|d| (d.span.line, d.span.col)).collect(),
        first,
    )
}

const OWN: &str = "record Str { n: i64 }\n";

#[test]
fn the_issue_program_is_e201_at_the_literal() {
    let src = format!(
        "{OWN}
fn f() -> Str {{
    ret \"x\"
}}

fn main(cap io: Io) -> Unit {{
    let s: Str = f()
    let t: i64 = s.n
    assert eq_i64(let t, let 0)
    ret ()
}}
"
    );
    let (at, msg) = e201(&src);
    assert_eq!(at, [(5, 9)]);
    assert_eq!(
        msg,
        "expected `Str`, which this module declares, found a string literal, whose type is the \
         built-in `Str` (R1274)"
    );
}

#[test]
fn a_literal_is_not_the_modules_str_at_a_let_a_field_or_an_argument() {
    let src = format!(
        "{OWN}record P {{ s: Str }}

fn g(let s: Str) -> Unit {{
    ret ()
}}

fn f() -> Unit {{
    let a: Str = \"a\"
    let p: P = P {{ s: \"b\" }}
    g(let \"c\")
    let h: Fn(let Str) -> Unit = g
    h(let \"d\")
    ret ()
}}
"
    );
    assert_eq!(e201(&src).0, [(10, 18), (11, 23), (12, 11), (14, 11)]);
}

#[test]
fn a_generic_callee_at_the_modules_str_takes_no_literal() {
    let src = format!(
        "{OWN}
fn id[T: Type](let x: T) -> T {{
    ret x
}}

fn f() -> Unit {{
    let a: Str = id[Str](let \"a\")
    ret ()
}}
"
    );
    assert_eq!(e201(&src).0, [(9, 30)]);
}

#[test]
fn a_literal_pattern_and_a_fail_are_not_the_modules_str() {
    let src = format!(
        "{OWN}
fn f(let s: Str) -> i64 fail Str {{
    match s {{
        \"x\" => {{ ret 1 }}
        _ => {{ fail \"y\" }}
    }}
}}
"
    );
    // A pattern that cannot match is reported at its `match` (RFC 0230 D2).
    assert_eq!(e201(&src).0, [(5, 5), (7, 21)]);
}

#[test]
fn a_std_parameter_str_is_the_built_in_beside_the_modules_own() {
    let src = format!(
        "{OWN}
fn main(cap io: Io) -> Unit {{
    std.io.print(cap io, let \"hi\")
    ret ()
}}
"
    );
    assert_eq!(e201(&src).0, []);
}

#[test]
fn a_literal_is_the_built_in_str_where_the_module_declares_none() {
    let src = "record P { s: Str }

fn g(let s: Str) -> Unit {
    ret ()
}

fn f() -> Str {
    let a: Str = \"a\"
    let p: P = P { s: \"b\" }
    g(let \"c\")
    match a {
        \"x\" => { ret a }
        _ => { ret \"y\" }
    }
}
";
    assert_eq!(e201(src).0, []);
}

#[test]
fn a_std_type_parameter_at_the_modules_str_takes_no_literal() {
    let src = format!(
        "{OWN}
fn main(cap io: Io) -> Unit {{
    var xs: List[Str] = std.list.new[Str]()
    std.list.append[Str](inout xs, sink \"a\")
    ret ()
}}
"
    );
    assert_eq!(e201(&src).0, [(6, 41)]);
}

/// The E201 and E312 diagnostics of `src` after a `module t` line, by code, line and column.
fn codes(src: &str) -> Vec<(String, u32, u32)> {
    let src = format!("module t\n{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    (check("t.yir", &src, &m.unwrap()).into_iter())
        .filter(|d| matches!(d.code.as_str(), "E201" | "E312"))
        .map(|d| (d.code.to_string(), d.span.line, d.span.col))
        .collect()
}

fn e(line: u32, col: u32) -> (String, u32, u32) {
    ("E201".to_owned(), line, col)
}

#[test]
fn a_std_result_str_is_not_the_modules_str() {
    let src = format!(
        "{OWN}
fn main(cap io: Io) -> Unit {{
    let w: Str = std.text.concat(let \"a\", let \"b\")
    let t: i64 = w.n
    ret ()
}}
"
    );
    assert_eq!(codes(&src), [e(5, 18)]);
}

#[test]
fn the_modules_str_is_not_a_std_parameter_str() {
    let src = format!(
        "{OWN}
fn main(cap io: Io) -> Unit {{
    let s: Str = Str {{ n: 7 }}
    std.io.print(cap io, let s)
    ret ()
}}
"
    );
    assert_eq!(codes(&src), [e(6, 30)]);
}

#[test]
fn a_string_literal_is_not_the_modules_cstr() {
    let src = "record CStr { n: i64 }

fn f() -> CStr {
    ret \"x\"
}
";
    let (at, msg) = e201(src);
    assert_eq!(at, [(5, 9)]);
    assert_eq!(
        msg,
        "expected `CStr`, which this module declares, found a string literal, whose type is the \
         built-in `CStr` (R1274)"
    );
}

#[test]
fn the_unit_literal_is_not_the_modules_unit() {
    let src = "record Unit { n: i64 }

fn f() -> Unit {
    ret ()
}

fn g() -> std.prelude.Unit {
    ret ()
}
";
    let (at, msg) = e201(src);
    assert_eq!(at, [(5, 9)]);
    assert_eq!(
        msg,
        "expected `Unit`, which this module declares, found a unit literal, whose type is the \
         built-in `Unit` (R1274)"
    );
}

#[test]
fn the_full_paths_name_the_built_ins_beside_the_modules_own_types() {
    let src = "record Str { n: i64 }

record CStr { n: i64 }

record Unit { n: i64 }

fn pick(let s: std.text.Str) -> i64 {
    match s {
        \"ab\" => { ret 1 }
        _ => { ret 0 }
    }
}

fn main(cap io: Io) -> std.prelude.Unit {
    let w: std.text.Str = std.text.concat(let \"a\", let \"b\")
    let c: std.ffi.CStr = \"c\"
    std.io.print(cap io, let w)
    let _: std.prelude.Unit = std.io.print(cap io, let \"x\")
    let k: i64 = pick(let w)
    let own: Unit = Unit { n: k }
    ret ()
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_std_result_unit_beside_the_modules_unit_is_no_discarded_value() {
    let src = "record Unit { n: i64 }

fn own() -> Unit {
    let u: Unit = Unit { n: 1 }
    ret u
}

fn main(cap io: Io) -> std.prelude.Unit {
    std.io.print(cap io, let \"x\")
    own()
    let u: Unit = std.io.print(cap io, let \"y\")
    ret ()
}
";
    assert_eq!(codes(src), [("E312".to_owned(), 11, 5), e(12, 19)]);
}

#[test]
fn the_bare_names_are_the_built_ins_where_the_module_declares_none() {
    let src = "fn main(cap io: Io) -> Unit {
    let w: Str = std.text.concat(let \"a\", let \"b\")
    let c: CStr = \"c\"
    let _: Unit = std.io.print(cap io, let w)
    ret ()
}
";
    assert_eq!(codes(src), []);
}
