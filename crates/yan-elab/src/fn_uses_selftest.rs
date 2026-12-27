//! A `uses` written on a callable type, `Callable[[..], T, uses(io)]` in Yan Agent and
//! `(..) -> T uses io` in Yan, is the Yan Core function type's `uses` (7.2, #4403): a closure
//! given to a call of a value of the type may capture what it names (R1025), a value whose type
//! names more than the type expected is E201 (R1555), and `uses none` forbids every capability
//! to a closure there (RFC 0229 D2).

use super::*;

/// The Yan Core text of a module and the error codes of elaboration and checking.
fn checked(name: &str, src: &str, m: &j::Module, opts: Options) -> (String, Vec<String>) {
    let (m, d) = elaborate(name, src, m, opts).expect("supported");
    let checked = yan_check::check_after(name, src, &m, false, &d);
    let codes = (d.iter().chain(&checked))
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect();
    (yan_core::print(&m), codes)
}

fn yag(src: &str) -> (String, Vec<String>) {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    checked("t.yag", src, &m.expect("parses"), Options::default())
}

fn yn(src: &str) -> (String, Vec<String>) {
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    checked("t.yn", src, &h, opts)
}

const TAKES: &str = "Fn(let Fn(let Str) -> Unit) -> Unit uses io";

#[test]
fn written_uses_is_the_core_function_types_in_yan_agent() {
    let src = "def run(take: Callable[[Callable[[str], None]], None, uses(io)]) uses io:\n    take(lambda s: io.print(s))\n\n\
               pub def main() uses io:\n    run(lambda f: f(\"x\"))\n";
    let (core, codes) = yag(src);
    assert!(core.contains(TAKES), "{core}");
    assert!(codes.is_empty(), "{codes:?}");
    // Without it the type names nothing, so the closure's `io` is undeclared (R1025).
    let (_, codes) = yag(&src.replace(", uses(io)", ""));
    assert_eq!(codes, ["E301"]);
}

#[test]
fn written_uses_is_the_core_function_types_in_yan() {
    let src = "type Sink = (str) -> ()\n\nrun(k: (Sink) -> () uses io) uses io =\n  k(s -> io.print(s))\n\n\
               main() uses io =\n  run(f -> f(\"x\"))\n";
    let (core, codes) = yn(src);
    assert!(core.contains(TAKES), "{core}");
    assert!(codes.is_empty(), "{codes:?}");
    let (_, codes) = yn(&src.replace(" uses io) uses io", ") uses io"));
    assert_eq!(codes, ["E301"]);
}

#[test]
fn a_value_whose_type_uses_more_is_e201() {
    let yag_src = "def quiet(f: Callable[[str], None]):\n    f(\"x\")\n\n\
                   def loud(f: Callable[[str], None, uses(io)]) uses io:\n    quiet(f)\n";
    assert_eq!(yag(yag_src).1, ["E201"]);
    let yn_src = "quiet(f: (str) -> ()) =\n  f(\"x\")\n\nloud(f: (str) -> () uses io) uses io =\n  quiet(f)\n";
    assert_eq!(yn(yn_src).1, ["E201"]);
}

#[test]
fn uses_none_forbids_every_capability() {
    let yag_src = "def strict(f: Callable[[str], None, uses(none)]) uses io:\n    f(\"x\")\n\n\
                   pub def main() uses io:\n    strict(lambda s: io.print(s))\n";
    let (core, codes) = yag(yag_src);
    assert!(core.contains("Fn(let Str) -> Unit uses none"), "{core}");
    assert_eq!(codes, ["E301"]);
    let yn_src = "strict(f: (str) -> () uses none) uses io =\n  f(\"x\")\n\nmain() uses io =\n  strict(s -> io.print(s))\n";
    let (core, codes) = yn(yn_src);
    assert!(core.contains("Fn(let Str) -> Unit uses none"), "{core}");
    assert_eq!(codes, ["E301"]);
}

#[test]
fn a_function_with_uses_is_a_value_that_passes_them() {
    // The lambda that calls it captures `io`: given to a callee that does not declare it, E301
    // (R1025, R1526), and returned, it escapes with the capability (E306).
    let src = "def p(s: str) uses io:\n    io.print(s)\n\n\
               def each(f: Callable[[str], None]):\n    f(\"x\")\n\n\
               pub def main() uses io:\n    h: Callable[[str], None] = p\n    h(\"y\")\n";
    assert!(yag(src).1.is_empty());
    assert_eq!(yag(&format!("{src}    each(p)\n")).1, ["E301"]);
    let keep = "def p(s: str) uses io:\n    io.print(s)\n\n\
                def keep() -> Callable[[str], None] uses io:\n    return p\n";
    assert_eq!(yag(keep).1, ["E306"]);
}

#[test]
fn a_capability_set_in_a_callable_types_uses_is_not_supported_yet() {
    // `uses S` expands a capability set only on a function (R431): E017, never a wrong set.
    let src =
        "type Both = uses io, time\n\nrun(k: (str) -> () uses Both) uses io, time =\n  k(\"x\")\n";
    let (ast, d) = yan_yn::parse("t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let Err(e) = elaborate("t.yn", src, &h, opts) else {
        panic!("a capability set in a callable type's `uses` is elaborated");
    };
    assert!(
        e.what.contains("`Both` in the `uses` of a callable type"),
        "{}",
        e.what
    );
}
