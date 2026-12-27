//! An actor message is Send (6.4): a closure that captures a value that is not Send, passed to
//! a handler call (R435) or a one-way send (R813) directly, through a copy, a list or a join
//! point, is E415, as on a channel (`actor_msg`, R1292, R1551).

use crate::check;

const PRELUDE: &str = "record A { n: i64 }
fn put(inout self: A, let f: Fn() -> i64) -> i64 {
    let r: i64 = f()
    ret r
}
fn put_all(inout self: A, let fs: List[Fn() -> i64]) -> i64 {
    ret 0
}
fn put_int(inout self: A, let k: i64) -> i64 {
    ret k
}
fn poke(inout self: A, let f: Fn() -> i64) -> Unit {
    ret ()
}
";

/// The errors of `src` after `PRELUDE`, each with its line counted from the first of `src`.
fn codes(src: &str) -> Vec<(String, u32)> {
    let src = format!("module t\n{PRELUDE}{src}");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(
        d.is_empty(),
        "{:?}",
        d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
    );
    let skip = 1 + PRELUDE.lines().count() as u32;
    check("t.yir", &src, &m.unwrap())
        .into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| (d.code, d.span.line - skip))
        .collect()
}

fn at(code: &str, lines: &[u32]) -> Vec<(String, u32)> {
    lines.iter().map(|l| (code.to_owned(), *l)).collect()
}

/// `fn f(params)` that runs `pre`, then calls `call` on the state taken from the actor `a`, as
/// the elaborator lowers `a.m(args)`; `call` is on line `pre.lines().count() + 6`.
fn handler_call(params: &str, pre: &str, call: &str) -> String {
    format!(
        "fn f(let a: Actor[A]{params}) -> i64 {{
{pre}    let t: Result[A, Stopped] = std.actor.take[A, Block, Stopped](let a)
    match t {{
        Ok {{ value: o }} => {{
            var s: A = o
            let v: i64 = {call}
            std.actor.put[A, Block](let a, sink s)
            ret v
        }}
        Err {{ error: e }} => {{
            ret 0
        }}
    }}
}}
"
    )
}

const CAPTURES_RC: &str = "    let g: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
";

#[test]
fn a_closure_capturing_an_rc_as_a_message() {
    let src = handler_call(", let r: Rc[i64]", CAPTURES_RC, "put(inout s, let g)");
    assert_eq!(codes(&src), at("E415", &[9]));
}

#[test]
fn through_a_copy() {
    let pre = format!("{CAPTURES_RC}    let h: Fn() -> i64 = g\n");
    let src = handler_call(", let r: Rc[i64]", &pre, "put(inout s, let h)");
    assert_eq!(codes(&src), at("E415", &[10]));
}

#[test]
fn through_a_list() {
    let pre = format!(
        "{CAPTURES_RC}    var xs: List[Fn() -> i64] = std.list.new[Fn() -> i64]()
    std.list.append[Fn() -> i64](inout xs, sink g)
"
    );
    let src = handler_call(", let r: Rc[i64]", &pre, "put_all(inout s, let xs)");
    assert_eq!(codes(&src), at("E415", &[11]));
}

#[test]
fn through_a_join_point() {
    let src = "fn f(let a: Actor[A], let r: Rc[i64], let k: bool) -> i64 {
    let h: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
    let g: Fn() -> i64 = fn []() -> i64 {
        ret 0
    }
    jp j(sink x: Fn() -> i64) {
        let t: Result[A, Stopped] = std.actor.take[A, Block, Stopped](let a)
        match t {
            Ok { value: o } => {
                var s: A = o
                let v: i64 = put(inout s, let x)
                std.actor.put[A, Block](let a, sink s)
                ret v
            }
            Err { error: e } => {
                ret 0
            }
        }
    }
    if k {
        jump j(g)
    } else {
        jump j(h)
    }
}
";
    assert_eq!(codes(src), at("E415", &[13]));
}

#[test]
fn a_one_way_send() {
    let src = "fn f(let a: Actor[A], let r: Rc[i64]) -> Unit fail Undelivered[Tuple(Fn() -> i64), Stopped] {
    let g: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
    let m: Tuple(Fn() -> i64) = (g)
    let k: Fn(let Tuple(Fn() -> i64)) -> Unit = fn [](let p: Tuple(Fn() -> i64)) -> Unit {
        ret ()
    }
    std.actor.send[A, Block, Tuple(Fn() -> i64), Undelivered[Tuple(Fn() -> i64), Stopped]](let a, sink m, sink k)?
    ret ()
}
";
    assert_eq!(codes(src), at("E415", &[9]));
}

#[test]
fn a_reentrant_handler_lends_the_handle_with_the_message() {
    let src = handler_call(
        ", let r: Rc[i64]",
        CAPTURES_RC,
        "put__lent(inout s, let g, let a)",
    );
    let src = format!(
        "fn put__lent(inout self: A, let f: Fn() -> i64, let h: Actor[A]) -> i64 {{
    ret 0
}}
{src}"
    );
    assert_eq!(codes(&src), at("E415", &[12]));
}

#[test]
fn send_messages_stay_accepted() {
    // A closure that captures a Send and Sync value, one that captures nothing, and a plain int.
    let pre = "    let g: Fn() -> i64 = fn [let k]() -> i64 {
        ret k
    }
    let c: Fn() -> i64 = fn [let w]() -> i64 {
        ret 0
    }
";
    for call in [
        "put(inout s, let g)",
        "put(inout s, let c)",
        "put_int(inout s, let k)",
    ] {
        let src = handler_call(", let k: i64, let w: Arc[i64]", pre, call);
        assert_eq!(codes(&src), [], "{call}");
    }
}

#[test]
fn a_handler_called_on_its_own_state_is_no_message() {
    let src = "fn f(let r: Rc[i64]) -> i64 {
    let g: Fn() -> i64 = fn [let r]() -> i64 {
        ret 0
    }
    var s: A = A { n: 0 }
    let v: i64 = put(inout s, let g)
    ret v
}
";
    assert_eq!(codes(src), []);
}

#[test]
fn a_closure_capturing_a_var_parameter_by_reference() {
    let pre = "    let g: Fn() -> i64 = fn [inout m]() -> i64 {
        ret m
    }
";
    let src = handler_call(", inout m: i64", pre, "put(inout s, let g)");
    assert_eq!(codes(&src), at("E415", &[9]));
}
