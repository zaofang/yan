const TYPES: &str = "module t\n
sum L { N, C { h: i64, t: L }, D { s: Str, t: L } }

record Fd { n: i64 }

impl Drop for Fd {
    fn drop(inout self: Fd) -> Unit {
        ret ()
    }
}

sum H { E, F { fd: Fd, t: H } }

record Two { a: L, b: L }

fn len(let l: L) -> i64 {
    ret 0
}

fn show(let s: Str) -> i64 {
    ret 0
}
";

fn optimized(f: &str) -> String {
    let (m, d) = yan_core::parse("t.yir", &format!("{TYPES}\n{f}"));
    assert!(d.is_empty(), "{d:?}");
    let m = crate::optimize("t.yir", &m.expect("parses")).expect("optimizes");
    let text = yan_core::print(&m);
    let (_, f) = text.split_once("fn f(").expect("has `f`");
    f.to_owned()
}

fn has(text: &str, lines: &[&str]) {
    let got: Vec<&str> = text.lines().map(str::trim).collect();
    assert!(got.windows(lines.len()).any(|w| w == lines), "{text}");
}

#[test]
fn a_constructor_takes_the_blocks_of_what_is_dropped() {
    let text = optimized(
        "fn f(sink l: L) -> L {
            match l {
                N => { ret N }
                C { h: h, t: t } => {
                    let u: L = f(sink t)
                    let x: L = C { h: h, t: u }
                    ret x
                }
                D { s: _, t: t } => {
                    let u: L = f(sink t)
                    let x: L = C { h: 1, t: u }
                    ret x
                }
            }
        }",
    );
    has(&text, &["reuse l as C { h: h, t: u }", "ret l"]);
    // What has not moved is dropped first, under a name its pattern gives it.
    has(&text, &["D { t: t, s: _r1 } => {"]);
    has(
        &text,
        &[
            "let _r2: Str = move _r1",
            "drop _r2",
            "reuse l as C { h: 1, t: u }",
            "ret l",
        ],
    );
}

#[test]
fn two_values_give_their_blocks_to_two() {
    let text = optimized(
        "fn f(sink a: L, sink b: L) -> Two {
            match a {
                C { h: x, t: p } => {
                    match b {
                        C { h: y, t: q } => {
                            let c: L = C { h: y, t: p }
                            let d: L = C { h: x, t: q }
                            let r: Two = Two { a: c, b: d }
                            ret r
                        }
                        _ => {
 let r: Two = Two { a: N, b: N }
 ret r }
                    }
                }
                _ => {
 let r: Two = Two { a: N, b: N }
 ret r }
            }
        }",
    );
    assert_eq!(text.matches("reuse ").count(), 2, "{text}");
}

#[test]
fn a_loop_gives_the_local_its_next_value() {
    let text = optimized(
        "fn f(sink a: L) -> L {
            var l: L = a
            loop 'k {
                match l {
                    C { h: h, t: t } => {
                        let x: L = C { h: 2, t: t }
                        l = f(sink x)
                    }
                    _ => { break 'k }
                }
            }
            ret l
        }",
    );
    has(
        &text,
        &[
            "reuse l as C { h: 2, t: t }",
            "let _o1: L = f(sink l)",
            "l = move _o1",
        ],
    );
}

#[test]
fn a_local_rebuilt_from_itself_is_not_moved() {
    let text = optimized(
        "fn f(sink a: L) -> L {
            var l: L = a
            match l {
                C { h: h, t: t } => { l = C { h: 2, t: t } }
                _ => {}
            }
            ret l
        }",
    );
    has(&text, &["reuse l as C { h: 2, t: t }", "}", "_ => {}"]);
}

/// The old value is in use after the constructor, or what it holds would be dropped early.
#[test]
fn no_block_is_taken_from_a_value_in_use() {
    let bodies = [
        // Its variant is not known there: another value took its place.
        "C { h: h, t: t } => {
            l = N
            let x: L = C { h: 1, t: N }
            ret x
        }",
        // A part moves after the constructor.
        "C { h: h, t: t } => {
            let x: L = C { h: 1, t: N }
            let y: L = f(sink t)
            let r: i64 = len(let y)
            ret x
        }",
        // The call reads what is left of it.
        "D { s: s, t: t } => {
            let x: L = C { h: 1, t: t }
            let n: i64 = show(let s)
            ret x
        }",
    ];
    for b in bodies {
        let text = optimized(&format!(
            "fn f(sink a: L) -> L {{
                var l: L = a
                match l {{
                    {b}
                    _ => {{ ret N }}
                }}
            }}"
        ));
        assert!(!text.contains("reuse l"), "{text}");
    }
}

#[test]
fn a_drop_body_keeps_its_place() {
    let text = optimized(
        "fn f(sink l: H, let n: L) -> H {
            match l {
                F { fd: fd, t: t } => {
                    let g: Fd = Fd { n: 2 }
                    let x: H = F { fd: g, t: t }
                    let k: i64 = len(let n)
                    ret x
                }
                _ => { ret E }
            }
        }",
    );
    assert!(!text.contains("reuse"), "{text}");
}

/// What the check after the passes says of `reuse` in optimized Yan Core.
fn checked(body: &str) -> Vec<String> {
    let src = format!(
        "{TYPES}
fn g(sink t: L) -> Unit {{
    drop t
    ret ()
}}

fn f(sink l: L) -> L {{
    {body}
}}"
    );
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{d:?}");
    let diags = yan_check::check_optimized("t.yir", &m.expect("parses"));
    diags.into_iter().map(|d| d.message).collect()
}

#[test]
fn the_check_accepts_a_reuse_of_an_empty_value_alone() {
    let arm = |s: &str| {
        format!(
            "match l {{
                C {{ h: h, t: t }} => {{ {s}\n ret l }}
                _ => {{ ret l }}
            }}"
        )
    };
    let none: Vec<String> = Vec::new();
    assert_eq!(checked(&arm("reuse l as C { h: 1, t: t }")), none);
    assert_eq!(
        checked(&arm("g(sink t)\n reuse l as C { h: 1, t: N }")),
        none
    );
    assert_eq!(
        checked(&arm("reuse l as C { h: 1, t: N }")),
        ["`l` is dropped as if `l.C.t` were moved"]
    );
    assert_eq!(
        checked("reuse l as C { h: 1, t: N }\n ret l"),
        ["`reuse l` stands where the variant that `l` holds is not known"]
    );
}
