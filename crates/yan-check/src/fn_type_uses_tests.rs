//! A function type's `uses` is covariant (RFC 0229 D1): a function value whose type names a
//! capability stands only where the expected function type names it too, whether it is bound,
//! passed, returned or given to a std callee, with parameters contravariant and the result
//! covariant; E201 otherwise. A closure, or a value that may hold one, bound or passed at a
//! function type with `uses none` captures no capability (RFC 0229 D2, E301). A function value
//! bound by a tuple or record pattern in a closure's body is called as a `let` of it is (#4395).

use crate::check;

fn codes(src: &str) -> Vec<(String, u32)> {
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
        .map(|d| (d.code, d.span.line))
        .collect()
}

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

const QUIET: &str = "fn quiet(let f: Fn(let Str) -> Unit) -> Unit {
    let n: Unit = f(let \"x\")
    ret n
}
";

/// `run`, holding `io` and `h: Fn(let Str) -> Unit uses io`, with `body` from line 6.
fn with_h(body: &str) -> String {
    format!("{QUIET}fn run(cap io: Io, let h: Fn(let Str) -> Unit uses io) -> Unit {{\n{body}}}\n")
}

#[test]
fn a_value_whose_type_uses_a_capability_fits_only_a_type_that_names_it() {
    let passed = "    let n: Unit = quiet(let h)\n    ret n\n";
    assert_eq!(codes(&with_h(passed)), at("E201", &[7]));
    let bound = "    let g: Fn(let Str) -> Unit = h\n    ret ()\n";
    assert_eq!(codes(&with_h(bound)), at("E201", &[7]));
    let none = "    let g: Fn(let Str) -> Unit uses none = h\n    ret ()\n";
    assert_eq!(codes(&with_h(none)), at("E201", &[7]));
    let std = "    var xs: List[Fn(let Str) -> Unit] = std.list.new[Fn(let Str) -> Unit]()
    let c: Fn(let Str) -> Unit uses io = copy h
    std.list.append[Fn(let Str) -> Unit](inout xs, sink c)
    ret ()
";
    assert_eq!(codes(&with_h(std)), at("E201", &[9]));
    // At a type that names it, or more, it fits; so does a value whose type names nothing.
    let fits = "    let g: Fn(let Str) -> Unit uses io = h
    let w: Fn(let Str) -> Unit uses io, nondet = h
    let p: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {
        ret ()
    }
    let q: Fn(let Str) -> Unit uses io = copy p
    let z: Fn(let Str) -> Unit uses none = p
    ret ()
";
    assert_eq!(codes(&with_h(fits)), []);
}

#[test]
fn a_value_returned_or_given_to_a_function_value_is_checked_too() {
    let ret = "fn leak(cap io: Io, let h: Fn(let Str) -> Unit uses io) -> Fn(let Str) -> Unit {
    ret h
}
";
    assert_eq!(codes(ret), at("E201", &[3]));
    assert_eq!(
        codes(&ret.replace(
            "-> Fn(let Str) -> Unit {",
            "-> Fn(let Str) -> Unit uses io {"
        )),
        []
    );
    let value = "fn run(cap io: Io, let k: Fn(let Fn(let Str) -> Unit) -> Unit, let h: Fn(let Str) -> Unit uses io) -> Unit {
    let n: Unit = k(let h)
    ret n
}
";
    assert_eq!(codes(value), at("E201", &[3]));
}

#[test]
fn uses_is_compared_through_parameters_and_results() {
    // A function that takes a pure one cannot stand where one that takes an `io` one is
    // expected: it would call its argument without passing `io`.
    let src = "fn takes(cap io: Io, let g: Fn(let Fn(let Str) -> Unit uses io) -> Unit) -> Unit {
    ret ()
}
fn run(cap io: Io, let g: Fn(let Fn(let Str) -> Unit) -> Unit) -> Unit {
    let n: Unit = takes(cap io, let g)
    ret n
}
";
    assert_eq!(codes(src), at("E201", &[6]));
    let back = src
        .replace(
            "takes(cap io: Io, let g: Fn(let Fn(let Str) -> Unit uses io)",
            "takes(cap io: Io, let g: Fn(let Fn(let Str) -> Unit)",
        )
        .replace(
            "run(cap io: Io, let g: Fn(let Fn(let Str) -> Unit)",
            "run(cap io: Io, let g: Fn(let Fn(let Str) -> Unit uses io)",
        );
    assert_eq!(codes(&back), []);
    // A result that uses `io` where one that does not is expected.
    let result = "fn use_it(let m: Fn() -> Fn(let Str) -> Unit) -> Unit {
    ret ()
}
fn pass(let m: Fn() -> Fn(let Str) -> Unit uses io) -> Unit {
    let n: Unit = use_it(let m)
    ret n
}
";
    assert_eq!(codes(result), at("E201", &[6]));
    // A closure literal's parameters are compared the same way; its own `uses` is what it
    // captures, checked where it goes.
    let lit = "fn run() -> Unit {
    let t: Fn(let Fn(let Str) -> Unit uses io) -> Unit = fn [](let g: Fn(let Str) -> Unit) -> Unit {
        ret ()
    }
    ret ()
}
";
    assert_eq!(codes(lit), at("E201", &[3]));
}

/// `run`, holding `io`, makes `k`, a closure that captures `io`, then ends with `tail`.
fn capturing(head: &str, ty: &str, tail: &str) -> String {
    format!(
        "{head}fn run(cap io: Io) -> Unit {{
    let k: Fn(let Str) -> Unit{ty} = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
{tail}    ret ()
}}
"
    )
}

#[test]
fn uses_none_forbids_every_capability_a_closure_captures() {
    assert_eq!(codes(&capturing("", " uses none", "")), at("E301", &[3]));
    assert_eq!(codes(&capturing("", "", "")), []);
    // Rebound there, or passed to a parameter there, whatever the callee declares.
    let rebound = "    let g: Fn(let Str) -> Unit uses none = k\n";
    assert_eq!(codes(&capturing("", "", rebound)), at("E301", &[7]));
    let strict = "fn strict(cap io: Io, let f: Fn(let Str) -> Unit uses none) -> Unit {
    let n: Unit = f(let \"x\")
    ret n
}
";
    let call = "    let n: Unit = strict(cap io, let k)\n";
    assert_eq!(codes(&capturing(strict, "", call)), at("E301", &[11]));
    let loose = strict.replace(" uses none)", ")");
    assert_eq!(codes(&capturing(&loose, "", call)), []);
    // A body that passes the enclosing scope's capability captures it too (R1025).
    let body = capturing("", " uses none", "").replace("fn [let io]", "fn []");
    assert_eq!(codes(&body), at("E301", &[3]));
}

/// `run`, holding `io` and `p`, whose `h` uses it, makes `k`, which binds `h` out of a copy of
/// `p` by `pat` and calls it, then gives `k` to a callee by `call`.
fn bound_by_pattern(decl: &str, p: &str, pat: &str, call: &str) -> String {
    format!(
        "{decl}fn mute(let f: Fn() -> Unit) -> Unit {{
    let n: Unit = f()
    ret n
}}
fn loud(cap io: Io, let f: Fn() -> Unit) -> Unit {{
    let n: Unit = f()
    ret n
}}
fn run(cap io: Io, let p: {p}) -> Unit {{
    let k: Fn() -> Unit = fn [let p]() -> Unit {{
        let {pat}: {p} = copy p
        let u: Unit = h(let \"x\")
        ret u
    }}
    let n: Unit = {call}
    ret n
}}
"
    )
}

#[test]
fn a_function_value_bound_by_a_pattern_in_a_closure_passes_what_its_type_names() {
    let tuple = "Tuple(i64, Fn(let Str) -> Unit uses io)";
    let src = bound_by_pattern("", tuple, "(m, h)", "mute(let k)");
    assert_eq!(codes(&src), at("E301", &[16]));
    let src = bound_by_pattern("", tuple, "(m, h)", "loud(cap io, let k)");
    assert_eq!(codes(&src), []);
    let record = "record R { n: i64, f: Fn(let Str) -> Unit uses io }\n";
    let src = bound_by_pattern(record, "R", "R { n: m, f: h }", "mute(let k)");
    assert_eq!(codes(&src), at("E301", &[17]));
}
