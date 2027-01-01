//! A closure passed to a parameter that passes it on keeps its captured capabilities in the
//! call's result and in the call's `var` arguments (RFC 0215, `carried`), and an `inout` or
//! `MutView` parameter that holds it lets it out of the call (R1433, R1525). A fail-transparent
//! closure's failure goes the same way (RFC 0219).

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

const PASS: &str = "fn identity(cap io: Io, let f: Fn(let Str) -> Unit) -> Fn(let Str) -> Unit {
    let g: Fn(let Str) -> Unit = copy f
    ret g
}
fn ident[T: Type](cap io: Io, let x: T) -> T {
    let y: T = copy x
    ret y
}
fn count(cap io: Io, let f: Fn(let Str) -> Unit) -> i64 {
    f(let \"x\")
    ret 1
}
fn keep(cap io: Io, inout xs: List[Fn(let Str) -> Unit], let f: Fn(let Str) -> Unit) -> Unit {
    let g: Fn(let Str) -> Unit = copy f
    let u: Unit = std.list.append[Fn(let Str) -> Unit](inout xs, sink g)
    ret u
}
fn quiet(let f: Fn(let Str) -> Unit) -> Unit {
    f(let \"x\")
    ret ()
}
";

/// A function of `PASS`'s module that makes the closure `k`, capturing `io`, then runs `body`;
/// `k` is on line 24.
fn with_closure(ret: &str, body: &str) -> String {
    format!(
        "{PASS}fn later(cap io: Io) -> {ret} {{
    let k: Fn(let Str) -> Unit = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
{body}
}}
"
    )
}

#[test]
fn a_result_that_may_hold_the_closure_escapes_with_its_capability() {
    let f = "Fn(let Str) -> Unit";
    for call in [
        "identity(cap io, let k)",
        "ident[Fn(let Str) -> Unit](cap io, let k)",
    ] {
        let src = with_closure(f, &format!("    let r: {f} = {call}\n    ret r"));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{call}");
        // Two calls deep, through a local: still the closure.
        let src = with_closure(
            f,
            &format!(
                "    let r: {f} = {call}\n    let r2: {f} = identity(cap io, let r)\n    ret r2"
            ),
        );
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{call}");
    }
}

#[test]
fn a_var_argument_that_may_hold_the_closure_escapes_with_it() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        &format!("List[{f}]"),
        &format!(
            "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(cap io, inout xs, let k)\n    ret xs"
        ),
    );
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
}

#[test]
fn a_result_used_where_it_is_made_does_not_escape() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        "Unit",
        &format!("    let r: {f} = identity(cap io, let k)\n    r(let \"a\")\n    ret ()"),
    );
    assert_eq!(codes(&src), []);
    // A result that cannot hold a closure holds none of its captures.
    let src = with_closure("i64", "    let n: i64 = count(cap io, let k)\n    ret n");
    assert_eq!(codes(&src), []);
}

#[test]
fn a_result_that_may_hold_the_closure_brings_its_capability_to_a_callee() {
    let f = "Fn(let Str) -> Unit";
    let src = with_closure(
        "Unit",
        &format!(
            "    let r: {f} = identity(cap io, let k)\n    let u: Unit = quiet(let r)\n    ret u"
        ),
    );
    assert_eq!(codes(&src), [("E301".to_owned(), 29)]);
}

/// `with_closure` with the parameters `params` after `cap io: Io`.
fn with_params(params: &str, ret: &str, body: &str) -> String {
    with_closure(ret, body).replace(
        "fn later(cap io: Io)",
        &format!("fn later(cap io: Io, {params})"),
    )
}

#[test]
fn an_inout_parameter_that_may_hold_the_closure_lets_it_out() {
    let f = "Fn(let Str) -> Unit";
    let xs = format!("inout xs: List[{f}]");
    // Stored through a callee, one level or behind a copy of the result of another.
    for body in [
        "    keep(cap io, inout xs, let k)\n    ret ()".to_owned(),
        format!(
            "    let r: {f} = identity(cap io, let k)\n    keep(cap io, inout xs, let r)\n    ret ()"
        ),
    ] {
        assert_eq!(
            codes(&with_params(&xs, "Unit", &body)),
            [("E306".to_owned(), 24)],
            "{body}"
        );
    }
    // Written into the parameter whole, or into a field or element of it.
    let g = format!("inout g: {f}");
    let body = "    g = k\n    ret ()";
    assert_eq!(
        codes(&with_params(&g, "Unit", body)),
        [("E306".to_owned(), 24)]
    );
    let m = format!("let m: MutView[{f}]");
    let body = "    m[0] = k\n    ret ()";
    assert_eq!(
        codes(&with_params(&m, "Unit", body)),
        [("E306".to_owned(), 24)]
    );
}

#[test]
fn an_inout_parameter_that_holds_none_of_the_closure_keeps_it_in() {
    let f = "Fn(let Str) -> Unit";
    // The closure is kept in a local list and run there; the parameter only counts.
    let body = format!(
        "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(cap io, inout xs, let k)\n    let h: {f} = xs[0]\n    h(let \"a\")\n    n = 1\n    ret ()"
    );
    assert_eq!(codes(&with_params("inout n: i64", "Unit", &body)), []);
    // A callee that cannot store the closure in the parameter, by its signature.
    let body = "    let c: i64 = count(cap io, let k)\n    n = c\n    ret ()";
    assert_eq!(codes(&with_params("inout n: i64", "Unit", body)), []);
}

#[test]
fn a_closure_written_into_a_binding_or_read_out_of_one_keeps_its_capability() {
    let f = "Fn(let Str) -> Unit";
    // A copy of an element of a list that holds the closure may be a copy of it.
    let body = format!(
        "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(cap io, inout xs, let k)\n    let h: {f} = copy xs[0]\n    ret h"
    );
    assert_eq!(codes(&with_closure(f, &body)), [("E306".to_owned(), 24)]);
    // A closure assigned over another is returned, or passed where `io` is not declared.
    let body = format!(
        "    var h: {f} = identity(cap io, let k)\n    h = fn [let io](let s: Str) -> Unit {{\n        let u: Unit = std.io.print(cap io, let s)\n        ret u\n    }}\n    ret h"
    );
    assert_eq!(
        codes(&with_closure(f, &body)),
        [("E306".to_owned(), 24), ("E306".to_owned(), 29)]
    );
    let body = format!(
        "    var h: {f} = fn [](let s: Str) -> Unit {{\n        ret ()\n    }}\n    h = fn [let io](let s: Str) -> Unit {{\n        let u: Unit = std.io.print(cap io, let s)\n        ret u\n    }}\n    let u: Unit = quiet(let h)\n    ret u"
    );
    assert_eq!(
        codes(&with_closure("Unit", &body)),
        [("E301".to_owned(), 35)]
    );
}

/// A module whose `later` makes the fail-transparent closure `k` (line 28 counting the
/// `module` line; `body` starts on line 32), then runs `body`; `later` fails with `Bad` and has the parameters `params`.
fn with_failing(params: &str, ret: &str, body: &str) -> String {
    format!(
        "record Bad {{ code: i64 }}
fn check(let v: i64) -> i64 fail Bad {{
    let b: bool = lt_i64(let v, let 0)
    if b {{
        let e: Bad = Bad {{ code: v }}
        fail e
    }}
    ret v
}}
fn identity(let f: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {{
    let g: Fn(let i64) -> i64 = copy f
    ret g
}}
fn ident[T: Type](let x: T) -> T {{
    let y: T = copy x
    ret y
}}
fn keep(inout xs: List[Fn(let i64) -> i64], let f: Fn(let i64) -> i64) -> Unit {{
    let g: Fn(let i64) -> i64 = copy f
    let u: Unit = std.list.append[Fn(let i64) -> i64](inout xs, sink g)
    ret u
}}
fn count(let f: Fn(let i64) -> i64) -> i64 {{
    ret 1
}}
fn later({params}) -> {ret} fail Bad {{
    let k: Fn(let i64) -> i64 = fn [](let v: i64) -> i64 fail Bad {{
        let r: i64 = check(let v)?
        ret r
    }}
{body}
}}
"
    )
}

#[test]
fn a_result_that_may_hold_a_failing_closure_carries_its_failure() {
    let f = "Fn(let i64) -> i64";
    for call in ["identity(let k)", "ident[Fn(let i64) -> i64](let k)"] {
        let src = with_failing("", f, &format!("    let r: {f} = {call}\n    ret r"));
        assert_eq!(codes(&src), [("E426".to_owned(), 33)], "{call}");
        let src = with_failing(
            "",
            f,
            &format!("    let r: {f} = {call}\n    let r2: {f} = identity(let r)\n    ret r2"),
        );
        assert_eq!(codes(&src), [("E426".to_owned(), 34)], "{call}");
    }
    let src = with_failing(
        "",
        &format!("List[{f}]"),
        &format!(
            "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(inout xs, let k)\n    ret xs"
        ),
    );
    assert_eq!(codes(&src), [("E426".to_owned(), 34)]);
}

#[test]
fn a_parameter_handed_back_stores_a_failing_closure() {
    let f = "Fn(let i64) -> i64";
    let src = with_failing(
        &format!("inout xs: List[{f}]"),
        "Unit",
        "    keep(inout xs, let k)\n    ret ()",
    );
    assert_eq!(codes(&src), [("E426".to_owned(), 32)]);
    let src = with_failing(
        &format!("inout g: {f}"),
        "Unit",
        "    g = move k\n    ret ()",
    );
    assert_eq!(codes(&src), [("E426".to_owned(), 32)]);
}

#[test]
fn a_failing_closure_used_where_it_is_made_stays() {
    let f = "Fn(let i64) -> i64";
    let src = with_failing(
        "",
        "i64",
        &format!("    let r: {f} = identity(let k)\n    let n: i64 = r(let 1)?\n    ret n"),
    );
    assert_eq!(codes(&src), []);
    let src = with_failing("", "i64", "    let n: i64 = count(let k)\n    ret n");
    assert_eq!(codes(&src), []);
    // A var local written from it carries it too (R1339).
    let src = with_failing(
        "",
        f,
        &format!(
            "    var h: {f} = fn [](let v: i64) -> i64 {{\n        ret v\n    }}\n    h = move k\n    ret h"
        ),
    );
    assert_eq!(codes(&src), [("E426".to_owned(), 36)]);
}

/// A module whose `put` stores its closure through its `MutView` argument and whose `note`
/// takes a `MutView` that cannot hold one, then `later` with the parameters `params`, which
/// makes the closure `k` (capturing `io`, on line 11) and runs `body` (RFC 0221).
fn with_mut_view(params: &str, ret: &str, body: &str) -> String {
    let f = "Fn(let Str) -> Unit";
    format!(
        "fn put(cap io: Io, let m: MutView[{f}], let f: {f}) -> Unit {{
    m[0] = copy f
    ret ()
}}
fn note(cap io: Io, let m: MutView[i64], let f: {f}) -> Unit {{
    f(let \"x\")
    ret ()
}}
fn later(cap io: Io{params}) -> {ret} {{
    let k: {f} = fn [let io](let s: Str) -> Unit {{
        let u: Unit = std.io.print(cap io, let s)
        ret u
    }}
{body}
}}
"
    )
}

#[test]
fn a_mut_view_argument_holds_what_its_callee_stores_through_it() {
    let f = "Fn(let Str) -> Unit";
    // The caller's own `MutView` parameter, or a copy of it, is handed back.
    let params = format!(", let m: MutView[{f}]");
    let src = with_mut_view(&params, "Unit", "    put(cap io, let m, let k)\n    ret ()");
    assert_eq!(codes(&src), [("E306".to_owned(), 11)]);
    let body =
        format!("    let v: MutView[{f}] = copy m\n    put(cap io, let v, let k)\n    ret ()");
    assert_eq!(
        codes(&with_mut_view(&params, "Unit", &body)),
        [("E306".to_owned(), 11)]
    );
    // A view of an `inout` parameter writes it.
    let params = format!(", inout xs: List[{f}]");
    let body = format!(
        "    let v: MutView[{f}] = std.list.mut_view[{f}](inout xs)\n    put(cap io, let v, let k)\n    ret ()"
    );
    assert_eq!(
        codes(&with_mut_view(&params, "Unit", &body)),
        [("E306".to_owned(), 11)]
    );
    // A view of a local makes the local hold it, which escapes when returned.
    let local = format!(
        "    var xs: List[{f}] = std.list.new[{f}]()\n    let v: MutView[{f}] = std.list.mut_view[{f}](inout xs)\n    put(cap io, let v, let k)\n"
    );
    let ret = format!("List[{f}]");
    let src = with_mut_view("", &ret, &format!("{local}    ret xs"));
    assert_eq!(codes(&src), [("E306".to_owned(), 11)]);
    // Kept in the function, it does not escape.
    let src = with_mut_view("", "Unit", &format!("{local}    ret ()"));
    assert_eq!(codes(&src), []);
}

#[test]
fn a_mut_view_that_cannot_hold_the_closure_lets_nothing_out() {
    let src = with_mut_view(
        ", let ns: MutView[i64]",
        "Unit",
        "    note(cap io, let ns, let k)\n    ret ()",
    );
    assert_eq!(codes(&src), []);
}

#[test]
fn a_mut_view_argument_carries_a_failing_closure_its_callee_stores() {
    let f = "Fn(let i64) -> i64";
    let src = |params: &str, ret: &str, body: &str| {
        format!(
            "record Bad {{ code: i64 }}
fn check(let v: i64) -> i64 fail Bad {{
    ret v
}}
fn put(let m: MutView[{f}], let f: {f}) -> Unit {{
    m[0] = copy f
    ret ()
}}
fn later({params}) -> {ret} fail Bad {{
    let k: {f} = fn [](let v: i64) -> i64 fail Bad {{
        let r: i64 = check(let v)?
        ret r
    }}
{body}
}}
"
        )
    };
    // Through the caller's `MutView` parameter it is stored, at the call.
    let s = src(
        &format!("let m: MutView[{f}]"),
        "Unit",
        "    put(let m, let k)\n    ret ()",
    );
    assert_eq!(codes(&s), [("E426".to_owned(), 15)]);
    // Through a view of a local, the local carries it.
    let local = format!(
        "    var xs: List[{f}] = std.list.new[{f}]()\n    let w: MutView[{f}] = std.list.mut_view[{f}](inout xs)\n    put(let w, let k)\n"
    );
    let s = src("", &format!("List[{f}]"), &format!("{local}    ret xs"));
    assert_eq!(codes(&s), [("E426".to_owned(), 18)]);
    let s = src("", "Unit", &format!("{local}    ret ()"));
    assert_eq!(codes(&s), []);
}

/// Functions that return a tuple and a record holding their closure argument beside an `i64`.
const PARTS: &str =
    "fn pair(cap io: Io, let f: Fn(let Str) -> Unit) -> Tuple(Fn(let Str) -> Unit, i64) {
    let g: Fn(let Str) -> Unit = copy f
    let t: Tuple(Fn(let Str) -> Unit, i64) = (g, 1)
    ret t
}
record Box { f: Fn(let Str) -> Unit, n: i64 }
fn boxed(cap io: Io, let f: Fn(let Str) -> Unit) -> Box {
    let g: Fn(let Str) -> Unit = copy f
    let b: Box = Box { f: g, n: 2 }
    ret b
}
";

#[test]
fn a_part_holds_the_captures_only_when_its_type_can_hold_a_closure() {
    let f = "Fn(let Str) -> Unit";
    let t = format!("Tuple({f}, i64)");
    let made = format!("    let t: {t} = pair(cap io, let k)\n");
    let boxed = "    let b: Box = boxed(cap io, let k)\n";
    // A part that can hold the closure escapes with its capability: read by a projection, bound
    // by a pattern or by a `match` arm.
    for (ret, body) in [
        (f, format!("{made}    let h: {f} = t._0\n    ret h")),
        (f, format!("{made}    let (h, n): {t} = move t\n    ret h")),
        (
            f,
            format!(
                "{boxed}    match b {{\n        Box {{ f: g, n: _ }} => {{\n            ret g\n        }}\n    }}"
            ),
        ),
    ] {
        let src = format!("{}{PARTS}", with_closure(ret, &body));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{body}");
    }
    // A part that cannot holds none (#4325).
    for body in [
        format!("{made}    let n: i64 = t._1\n    ret n"),
        format!("{made}    let (h, n): {t} = move t\n    h(let \"a\")\n    ret n"),
        format!("{boxed}    let n: i64 = b.n\n    ret n"),
        format!(
            "{boxed}    match b {{\n        Box {{ f: _, n: n }} => {{\n            ret n\n        }}\n    }}"
        ),
    ] {
        let src = format!("{}{PARTS}", with_closure("i64", &body));
        assert_eq!(codes(&src), [], "{body}");
    }
}

#[test]
fn a_part_carries_a_failing_closure_only_when_its_type_can_hold_it() {
    let f = "Fn(let i64) -> i64";
    let t = format!("Tuple({f}, i64)");
    let src = |ret: &str, body: &str| {
        format!(
            "record Bad {{ code: i64 }}
fn check(let v: i64) -> i64 fail Bad {{
    ret v
}}
fn pair(let f: {f}) -> {t} {{
    let g: {f} = copy f
    let p: {t} = (g, 1)
    ret p
}}
fn later() -> {ret} fail Bad {{
    let k: {f} = fn [](let v: i64) -> i64 fail Bad {{
        let r: i64 = check(let v)?
        ret r
    }}
    let t: {t} = pair(let k)
{body}
}}
"
        )
    };
    // A binder of a `let` pattern or a `match` arm that can hold the closure carries it: E426
    // at its `ret`.
    for (body, line) in [
        (format!("    let (h, n): {t} = move t\n    ret h"), 18),
        (
            "    match t {\n        (h, _) => {\n            ret h\n        }\n    }".to_owned(),
            19,
        ),
    ] {
        assert_eq!(codes(&src(f, &body)), [("E426".to_owned(), line)], "{body}");
    }
    // One of type `i64` carries nothing.
    for body in [
        format!("    let (h, n): {t} = move t\n    ret n"),
        "    match t {\n        (_, n) => {\n            ret n\n        }\n    }".to_owned(),
    ] {
        assert_eq!(codes(&src("i64", &body)), [], "{body}");
    }
}

/// The closure `g`, capturing nothing, and a join point `j` whose parameter `v` is bound to
/// `r` in its body, which ends with `tail`; the jumps to it pass `k` or `g` (#4351).
fn through_join_point(tail: &str) -> String {
    format!(
        "    let g: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {{
        ret ()
    }}
    let c: bool = lt_i64(let 1, let 2)
    jp j(sink v: Fn(let Str) -> Unit) {{
        let r: Fn(let Str) -> Unit = move v
        {tail}
    }}
    if c {{
        jump j(k)
    }} else {{
        jump j(g)
    }}"
    )
}

#[test]
fn a_join_point_parameter_holds_what_its_jumps_pass() {
    let f = "Fn(let Str) -> Unit";
    // The body is checked before the jumps: what they pass still reaches `r` (R1525, R764).
    let src = with_closure(f, &through_join_point("ret r"));
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
    // Passed on to a callee that does not declare `io`, it is E301 at the argument (R1526).
    let src = with_closure("Unit", &through_join_point("quiet(let r)\n        ret ()"));
    assert_eq!(codes(&src), [("E301".to_owned(), 34)]);
    // Called where it is made, it does not escape.
    let src = with_closure("Unit", &through_join_point("r(let \"a\")\n        ret ()"));
    assert_eq!(codes(&src), []);
}

#[test]
fn a_join_point_jumped_to_from_its_own_body_holds_what_that_jump_passes() {
    let body = "    let g: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {
        ret ()
    }
    jp j(sink v: Fn(let Str) -> Unit, let i: i64) {
        let r: Fn(let Str) -> Unit = move v
        let d: bool = lt_i64(let i, let 2)
        if d {
            let w: Fn(let Str) -> Unit = copy k
            let n: i64 = add_checked_i64(let i, let 1)
            jump j(w, n)
        } else {
            ret r
        }
    }
    jump j(g, 0)";
    let src = with_closure("Fn(let Str) -> Unit", body);
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
}

/// The closure `name`, indented by `pad`, that captures `of` by `conv` and calls it.
fn calling(pad: &str, name: &str, conv: &str, of: &str) -> String {
    format!(
        "{pad}let {name}: Fn(let Str) -> Unit = fn [{conv} {of}](let s: Str) -> Unit {{
{pad}    let u: Unit = {of}(let s)
{pad}    ret u
{pad}}}
"
    )
}

#[test]
fn a_closure_that_captures_the_closure_escapes_with_its_capability() {
    let f = "Fn(let Str) -> Unit";
    let w = |conv| calling("    ", "w", conv, "k");
    // By `let` or `sink`, two and three closures deep: E306 at the capture of `io` (#4358).
    for conv in ["let", "sink"] {
        let src = with_closure(f, &format!("{}    ret w", w(conv)));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{conv}");
        let v = calling("    ", "v", conv, "w");
        let src = with_closure(f, &format!("{}{v}    ret v", w("let")));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{conv}");
    }
    // By reference, the reference is E406 too.
    let src = with_closure(f, &format!("{}    ret w", w("inout")));
    assert_eq!(
        codes(&src),
        [("E406".to_owned(), 28), ("E306".to_owned(), 24)]
    );
    // Stored through an `inout` parameter, it escapes as well.
    let src = with_params(
        &format!("inout xs: List[{f}]"),
        "Unit",
        &format!(
            "{}    let u: Unit = std.list.append[{f}](inout xs, sink w)\n    ret u",
            w("let")
        ),
    );
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
    // What a join point's parameter gains from its jumps after its body was checked reaches
    // the closure that captures it there (R764).
    let tail = format!("{}ret w", calling("", "w", "let", "r"));
    let src = with_closure(f, &through_join_point(&tail.replace('\n', "\n        ")));
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
    // A tuple that holds the closure, captured whole, or the part of it that can hold the
    // closure, captured after a pattern binds it (R1550).
    let made = format!("    let t: Tuple({f}, i64) = pair(cap io, let k)\n");
    let whole = format!(
        "{made}    let w: {f} = fn [let t](let s: Str) -> Unit {{
        let h: {f} = t._0
        let u: Unit = h(let s)
        ret u
    }}
    ret w"
    );
    let part = format!(
        "{made}    let (h, n): Tuple({f}, i64) = move t\n{}    ret w",
        calling("    ", "w", "let", "h")
    );
    for body in [whole, part] {
        let src = format!("{}{PARTS}", with_closure(f, &body));
        assert_eq!(codes(&src), [("E306".to_owned(), 24)], "{body}");
    }
}

#[test]
fn a_closure_that_captures_the_closure_and_stays_keeps_it_in() {
    let f = "Fn(let Str) -> Unit";
    let w = calling("    ", "w", "let", "k");
    // Called where it is made, it does not escape; a closure that captures a closure that
    // captures nothing may (#4358).
    let src = with_closure("Unit", &format!("{w}    w(let \"a\")\n    ret ()"));
    assert_eq!(codes(&src), []);
    let g = "    let g: Fn(let Str) -> Unit = fn [](let s: Str) -> Unit {\n        ret ()\n    }\n";
    let v = calling("    ", "v", "let", "g");
    let src = with_closure(f, &format!("{g}{v}    ret v"));
    assert_eq!(codes(&src), []);
    // A part that cannot hold the closure, captured, holds none of it (R1550).
    let body = format!(
        "    let t: Tuple({f}, i64) = pair(cap io, let k)
    let (h, n): Tuple({f}, i64) = move t
    h(let \"a\")
    let w: Fn(let i64) -> i64 = fn [let n](let i: i64) -> i64 {{
        let r: i64 = add_checked_i64(let i, let n)
        ret r
    }}
    ret w"
    );
    let src = format!("{}{PARTS}", with_closure("Fn(let i64) -> i64", &body));
    assert_eq!(codes(&src), []);
    // Passed on to a callee that does not declare `io`, it is E301, as before (R1526).
    let v = calling("    ", "v", "let", "w");
    let src = with_closure(
        "Unit",
        &format!("{w}{v}    let u: Unit = quiet(let v)\n    ret u"),
    );
    assert_eq!(codes(&src), [("E301".to_owned(), 36)]);
}

/// `with_closure` whose closure `k` captures nothing and reaches `io` only by calling `say`, a
/// function that uses it (#4368); the call is on line 25.
fn calling_say(ret: &str, body: &str) -> String {
    let src = with_closure(ret, body)
        .replace("fn [let io](let s: Str)", "fn [](let s: Str)")
        .replace("std.io.print(cap io, let s)", "say(cap io, let s)");
    format!(
        "{src}{PARTS}fn say(cap io: Io, let s: Str) -> Unit {{
    let u: Unit = std.io.print(cap io, let s)
    ret u
}}
fn take(sink f: Fn(let Str) -> Unit) -> Unit {{
    ret ()
}}
"
    )
}

#[test]
fn a_closure_that_passes_a_capability_to_a_call_captures_it() {
    let f = "Fn(let Str) -> Unit";
    // Returned, through a copy, a callee that passes it on, a record or a list: E306 at the
    // call that passes `io` (7.2, R467, R1525).
    for body in [
        "    ret k".to_owned(),
        format!("    let g: {f} = copy k\n    ret g"),
        format!("    let r: {f} = identity(cap io, let k)\n    ret r"),
        format!(
            "    var xs: List[{f}] = std.list.new[{f}]()\n    keep(cap io, inout xs, let k)\n    ret xs"
        ),
    ] {
        let ret = if body.contains("xs") {
            format!("List[{f}]")
        } else {
            f.to_owned()
        };
        assert_eq!(
            codes(&calling_say(&ret, &body)),
            [("E306".to_owned(), 25)],
            "{body}"
        );
    }
    let body = "    let b: Box = boxed(cap io, let k)\n    ret b";
    assert_eq!(codes(&calling_say("Box", body)), [("E306".to_owned(), 25)]);
    // Passed `sink` to a callee that does not declare `io`: it escapes, and the callee lacks
    // the capability (R1025).
    let body = "    let u: Unit = take(sink k)\n    ret u";
    assert_eq!(
        codes(&calling_say("Unit", body)),
        [("E301".to_owned(), 28), ("E306".to_owned(), 25)]
    );
    // A closure that captures nothing but makes `k` in its body passes `io` there too.
    let body = format!(
        "    let w: {f} = fn [](let t: Str) -> Unit {{
        let v: {f} = fn [](let s: Str) -> Unit {{
            let u: Unit = say(cap io, let s)
            ret u
        }}
        let u: Unit = v(let t)
        ret u
    }}
    ret w"
    );
    assert_eq!(codes(&calling_say(f, &body)), [("E306".to_owned(), 30)]);
}

#[test]
fn a_closure_that_passes_a_capability_to_a_call_is_checked_at_its_callee() {
    // Not escaping, it brings `io` to a callee that must declare it (R1025, R1526).
    let body = "    let u: Unit = quiet(let k)\n    ret u";
    assert_eq!(codes(&calling_say("Unit", body)), [("E301".to_owned(), 28)]);
    // A callee that declares it, or a call where it is made, is accepted.
    let body = "    let n: i64 = count(cap io, let k)\n    ret n";
    assert_eq!(codes(&calling_say("i64", body)), []);
    let body = "    k(let \"a\")\n    ret ()";
    assert_eq!(codes(&calling_say("Unit", body)), []);
}

#[test]
fn a_closure_that_names_and_passes_a_capability_is_reported_once() {
    // `k` captures `io` by name and passes it to `say` as well: one E306, at the capture.
    let src = format!(
        "{}fn say(cap io: Io, let s: Str) -> Unit {{
    let u: Unit = std.io.print(cap io, let s)
    ret u
}}
",
        with_closure("Fn(let Str) -> Unit", "    ret k")
            .replace("std.io.print(cap io, let s)", "say(cap io, let s)")
    );
    assert_eq!(codes(&src), [("E306".to_owned(), 24)]);
}

/// A closure whose body runs `strong_count` itself carries `nondet` (R1025), made in `nd`, which
/// holds it as a capability, then `body`.
fn nondet_closure(ret: &str, body: &str) -> String {
    format!(
        "fn nd(cap nondet: Nondet, let a: Arc[i64]) -> {ret} {{
    let g: Fn(let i64) -> i64 = fn [let a](let k: i64) -> i64 uses nondet {{
        let n: i64 = std.sync.arc.strong_count[i64](let a)
        ret n
    }}
{body}
}}
fn quiet(let f: Fn(let i64) -> i64) -> i64 {{
    let n: i64 = f(let 1)
    ret n
}}
fn identity(cap nondet: Nondet, let f: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {{
    ret f
}}
"
    )
}

#[test]
fn a_closure_that_runs_a_task_dependent_operation_captures_nondet() {
    let f = "Fn(let i64) -> i64";
    // Returned, directly or through a call that passes it on, it escapes with `nondet`: E306 at
    // the closure, as a capability its body passes to a call is (7.2, R467, R1525).
    assert_eq!(
        codes(&nondet_closure(f, "    ret g")),
        [("E306".to_owned(), 3)]
    );
    let body = "    let h: Fn(let i64) -> i64 = identity(cap nondet, let g)\n    ret h";
    assert_eq!(codes(&nondet_closure(f, body)), [("E306".to_owned(), 3)]);
    // Called where it is made it stays; passed to a callee that does not declare `nondet`, it
    // is E301 there and not an escape (R1025).
    let body = "    let n: i64 = g(let 1)\n    ret n";
    assert_eq!(codes(&nondet_closure("i64", body)), []);
    let body = "    let n: i64 = quiet(let g)\n    ret n";
    assert_eq!(
        codes(&nondet_closure("i64", body)),
        [("E301".to_owned(), 7)]
    );
}
