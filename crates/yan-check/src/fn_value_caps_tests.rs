//! A call of a function value passes the capabilities its type names in `uses` from the
//! caller's scope, as a direct call passes its callee's as `cap` arguments: E301 at the call
//! where the scope holds none of that name, markers (`nondet`, `shield`) included (7.2, #4392).
//! A closure whose body makes such a call uses those capabilities of the enclosing scope, as one
//! whose body passes them as `cap` arguments does (R1025).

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

/// The `cap` parameter of capability `cap`.
fn param(cap: &str) -> String {
    let ty = match cap {
        "io" => "Io",
        "nondet" => "Nondet",
        _ => "Shield",
    };
    format!("cap {cap}: {ty}, ")
}

/// `run`, with the `cap` parameters `caps`, given `h` through `how` at a function type that
/// `uses cap`, gets it into `g` with `get` and calls it on line 5 (or 6 with a record).
fn run(caps: &str, cap: &str, how: &str, get: &str) -> String {
    let f = format!("Fn(let i64) -> i64 uses {cap}");
    let (decl, h) = match how {
        "record" => (
            format!("pub record R {{\n    pub f: {f}\n}}\n"),
            "R".to_owned(),
        ),
        "list" => (String::new(), format!("List[{f}]")),
        _ => (String::new(), f.clone()),
    };
    format!(
        "{decl}fn run({caps}let h: {h}) -> i64 {{
    let g: {f} = {get}
    let n: i64 = g(let 1)
    ret n
}}
"
    )
}

#[test]
fn a_call_of_a_function_value_needs_the_capabilities_its_type_names() {
    for cap in ["io", "nondet", "shield"] {
        for (how, get) in [("param", "h"), ("record", "h.f"), ("list", "h[0]")] {
            let line = if how == "record" { 7 } else { 4 };
            let src = run("", cap, how, get);
            assert_eq!(codes(&src), at("E301", &[line]), "{cap} {how}\n{src}");
            let src = run(&param(cap), cap, how, get);
            assert_eq!(codes(&src), [], "{cap} {how}\n{src}");
        }
    }
}

#[test]
fn a_function_value_called_directly_needs_them_too() {
    let src = |caps: &str| {
        format!(
            "fn run({caps}let h: Fn(let Str) -> Unit uses io) -> Unit {{
    let n: Unit = h(let \"x\")
    ret n
}}
"
        )
    };
    assert_eq!(codes(&src("")), at("E301", &[3]));
    assert_eq!(codes(&src("cap io: Io, ")), []);
    // `uses none`, or no `uses`, names nothing to pass.
    let none = src("").replace(" uses io", " uses none");
    assert_eq!(codes(&none), []);
    assert_eq!(codes(&src("").replace(" uses io", "")), []);
}

/// `run`, which declares `io`, makes `g`, which calls the function value `h` that `uses io`,
/// then ends with `tail`; `quiet` declares no `io`, `loud` does.
fn calling_h(tail: &str) -> String {
    format!(
        "fn quiet(let f: Fn(let Str) -> Unit) -> Unit {{
    let n: Unit = f(let \"x\")
    ret n
}}
fn loud(cap io: Io, let f: Fn(let Str) -> Unit) -> Unit {{
    let n: Unit = f(let \"x\")
    ret n
}}
fn run(cap io: Io, let h: Fn(let Str) -> Unit uses io) -> Fn(let Str) -> Unit uses io {{
    let g: Fn(let Str) -> Unit = fn [let h](let s: Str) -> Unit {{
        let u: Unit = h(let s)
        ret u
    }}
{tail}
}}
"
    )
}

#[test]
fn a_closure_that_calls_one_uses_the_capabilities_of_the_enclosing_scope() {
    // Given to a callee that does not declare `io`, it is E301 at the argument (R1025).
    let quiet = "    let n: Unit = quiet(let g)\n    ret g";
    // Returned, it escapes with the capability: E306 at the call in its body.
    let got = codes(&calling_h(quiet));
    assert_eq!(got, [("E301".to_owned(), 15), ("E306".to_owned(), 12)]);
    let ret = "    let n: Unit = loud(cap io, let g)\n    ret g";
    assert_eq!(codes(&calling_h(ret)), at("E306", &[12]));
    // Called where it is made, or given to a callee that declares `io`, it is accepted.
    let kept = "    let n: Unit = loud(cap io, let g)\n    let m: Unit = g(let \"y\")\n    ret h";
    assert_eq!(codes(&calling_h(kept)), []);
}

#[test]
fn a_closure_that_binds_the_name_calls_its_own_value() {
    // `h` inside the body is the closure's parameter, whose type names nothing.
    let src = "fn quiet(let f: Fn(let Fn(let Str) -> Unit) -> Unit) -> Unit {
    ret ()
}
fn run(cap io: Io, let h: Fn(let Str) -> Unit uses io) -> Unit {
    let g: Fn(let Fn(let Str) -> Unit) -> Unit = fn [](let h: Fn(let Str) -> Unit) -> Unit {
        let u: Unit = h(let \"x\")
        ret u
    }
    let n: Unit = quiet(let g)
    ret n
}
";
    assert_eq!(codes(src), []);
    // At a type that `uses io`, the call passes the enclosing scope's `io` (R1025).
    let uses = src.replace(
        "Fn(let Fn(let Str) -> Unit) -> Unit",
        "Fn(let Fn(let Str) -> Unit uses io) -> Unit",
    );
    let uses = uses.replace(
        "(let h: Fn(let Str) -> Unit) ->",
        "(let h: Fn(let Str) -> Unit uses io) ->",
    );
    assert_eq!(codes(&uses), at("E301", &[10]));
}
