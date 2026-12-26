//! Failure inference (15.3) runs on elaboration's own facts (#2699): a closure's failure counts
//! only where it passes up, as elaboration decides it (R1173, R1199, R1335 and the sources a
//! failing closure passes through), and callers of a function whose failure is handled get no
//! E315.

use super::*;

const CHECK: &str = "type Bad = { code: int }\n\n\
    check(x: int) -> int fail Bad =\n  if x < 0\n    fail Bad(code: x)\n  x\n\n\
    plain(f: (int) -> int, x: int) -> int = f(x)\n\n";

/// The Yan program `CHECK` + `src`, elaborated and checked: the error codes and the Core module.
fn yn(src: &str) -> (Vec<String>, y::Module) {
    let src = format!("{CHECK}{src}");
    let (ast, d) = yan_yn::parse("t.yn", &src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("t.yn", &src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        yn: true,
        ..Options::default()
    };
    let (m, d) = elaborate("t.yn", &src, &h, opts).expect("supported");
    let checked = yan_check::check("t.yn", &src, &m);
    let codes = d
        .iter()
        .chain(&checked)
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code.clone())
        .collect();
    (codes, m)
}

fn names(t: &y::Type) -> Vec<String> {
    match t {
        y::Type::Named(n) => vec![n.path.join(".")],
        y::Type::Union(ts) => ts.iter().flat_map(names).collect(),
        t => vec![format!("{t:?}")],
    }
}

/// The failure members inferred for the function `name` of `m`.
fn fail_of(m: &y::Module, name: &str) -> Vec<String> {
    m.items
        .iter()
        .find_map(|i| match &i.kind {
            y::ItemKind::Fn(f) if f.path == [name] => Some(f.fail.iter().flat_map(names).collect()),
            _ => None,
        })
        .unwrap_or_else(|| panic!("{name} is lowered"))
}

#[test]
fn a_closure_handled_at_the_call_that_takes_it_is_not_inferred() {
    let src = "tried(x: int) -> int =\n  let r = try plain(v -> check(v)?, x)\n  \
               match r\n    Ok(value: v) -> v\n    Err(error: e) -> e.code\n\n\
               handled(x: int) -> int = plain(v -> check(v)?, x) else e -> e.code\n\n\
               sorts(xs: List[int]) -> List[int] = sorted(xs, key: v -> check(v)?) else e -> []\n\n\
               bound(x: int) -> int =\n  let r: Result[int, Bad] = plain(v -> check(v)?, x)\n  \
               match r\n    Ok(value: v) -> v\n    Err(error: e) -> e.code\n\n\
               named(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
               plain(g, x) else e -> e.code\n\n\
               direct(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
               g(x) else e -> e.code\n\n\
               picked(c: bool, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
               let g: (int) -> int = v -> check(v)?\n  let h = if c then g else k\n  \
               h(x) else e -> e.code\n\n\
               inner(x: int) -> int = plain(v -> plain(w -> check(w)?, v), x) else e -> 0\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    for n in [
        "tried", "handled", "sorts", "bound", "named", "direct", "picked", "inner",
    ] {
        assert!(fail_of(&m, n).is_empty(), "{n}: {:?}", fail_of(&m, n));
    }
}

#[test]
fn a_closure_whose_failure_passes_up_is_inferred() {
    let src = "bare(x: int) -> int = plain(v -> check(v)?, x)\n\n\
               propagated(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  g(x)?\n\n\
               copied(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  \
               let h = g\n  plain(h, x)\n\n\
               unused(x: int) -> int =\n  let g: (int) -> int = v -> check(v)?\n  x\n\n\
               cond(c: int, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
               let h = if check(c)? > 0 then k else k\n  h(x) else e -> 0\n\n\
               pulled(xs: List[int]) -> int =\n  var n = 0\n  \
               for v in xs.iter().map(v -> check(v)?)\n    n = n + v\n  n\n";
    let (_, m) = yn(src);
    for n in ["bare", "propagated", "copied", "unused", "cond", "pulled"] {
        assert_eq!(fail_of(&m, n), ["Bad"], "{n}");
    }
}

/// #2699 item 1: the closure is an argument of the lazy `map`, whose iterator the handled
/// `collect` pulls (R1335), so nothing passes up and a caller needs no handler.
#[test]
fn a_closure_held_by_a_lazy_adapter_whose_pull_is_handled_is_not_inferred() {
    let src = "doubled(xs: List[int]) -> List[int] = \
               xs.iter().map(v -> check(v)? * 2).collect() else e -> [e.code]\n\n\
               main() uses io =\n  io.print(\"\\(doubled([1, 2]))\")\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(fail_of(&m, "doubled").is_empty());
}

/// #2699 item 2: a closure written through a `var` counts where the `var` is used, not at the
/// assignment; every call of the `var` here is handled.
#[test]
fn a_closure_written_through_a_var_counts_at_its_uses() {
    let src = "pick(c: bool, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
               let g: (int) -> int = v -> check(v)?\n  var h = k\n  if c\n    h = g\n  \
               h(x) else e -> e.code\n\n\
               escapes(c: bool, x: int) -> int =\n  let k: (int) -> int = v -> v\n  \
               let g: (int) -> int = v -> check(v)?\n  var h = k\n  if c\n    h = g\n  \
               plain(h, x)\n\n\
               main() uses io =\n  io.print(\"\\(pick(True, 4))\")\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert!(fail_of(&m, "pick").is_empty());
    assert_eq!(fail_of(&m, "escapes"), ["Bad"]);
}

/// A component fails with what its members raise outside it, through calls in either order.
#[test]
fn a_strongly_connected_component_is_inferred_together() {
    let src = "type Odd = { n: int }\n\n\
               ping(n: int) -> int =\n  if n == 0\n    return 0\n  pong(n - 1)?\n\n\
               pong(n: int) -> int =\n  if n == 7\n    fail Odd(n: n)\n  ping(n)? + check(n)?\n\n\
               top(n: int) -> int = ping(n)?\n\n\
               safe(n: int) -> int = ping(n) else e -> 0\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    for n in ["ping", "pong", "top"] {
        assert_eq!(fail_of(&m, n), ["Bad", "Odd"], "{n}");
    }
    assert!(fail_of(&m, "safe").is_empty());
}

/// A cancel scope's expiry is a failure of the function (R472).
#[test]
fn a_cancel_scope_is_inferred() {
    let src = "twice(n: int) -> int uses time =\n  with timeout(1s)\n    n * 2\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert_eq!(fail_of(&m, "twice"), ["Timeout"]);
}

/// `?` on a std call is not inferred yet (#2698 D3): it stays E310. Elaboration reports it, and
/// so does the Yan Core check of the module it writes, whose `listed` cannot fail (R1543); `yan
/// check` runs that check only on a module elaboration reports no error in.
#[test]
fn a_std_failure_is_not_inferred() {
    let src = "listed(p: str) -> int uses fs =\n  let xs = fs.list_dir(p)?\n  len(xs)\n";
    let (codes, m) = yn(src);
    assert_eq!(codes, ["E310", "E310"]);
    assert!(fail_of(&m, "listed").is_empty());
}

/// Through a chain of `?` on module functions, and not onto a `pub` function, which writes it.
#[test]
fn a_chain_of_propagations_is_inferred() {
    let src = "type E = { msg: str }\n\n\
               parse(s: str) -> int fail E = s.parse_int() else fail E(msg: copy s)\n\n\
               mid(s: str) -> int = parse(s)?\n\n\
               top(s: str) -> int = mid(s)?\n\n\
               pub run(s: str) -> int fail E = mid(s)?\n";
    let (codes, m) = yn(src);
    assert!(codes.is_empty(), "{codes:?}");
    assert_eq!(fail_of(&m, "mid"), ["E"]);
    assert_eq!(fail_of(&m, "top"), ["E"]);
}

#[test]
fn a_cancel_scope_around_a_sleep_is_inferred() {
    let src = "wait(d: Duration) -> int uses time =\n  with timeout(d)\n    time.sleep(d)?\n  0\n";
    let (_, m) = yn(src);
    assert_eq!(fail_of(&m, "wait"), ["Timeout"]);
}
