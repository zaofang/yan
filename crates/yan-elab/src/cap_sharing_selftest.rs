//! A user capability is exclusive (7.1, R342): the Yan Core its trait elaborates to is what the
//! checker reads the class from, so two `par` branches that use it are E402 and a `par` closure
//! that uses it is E417, while std capabilities stay usable from every branch (#2371).

use super::*;

/// The error codes of lowering and checking `src`.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    let checked = yan_check::check("t.yag", src, &m);
    d.iter()
        .chain(&checked)
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .map(|d| d.code.clone())
        .collect()
}

const COUNTER: &str = "@capability
trait Counter:
    def bump(self: Self) -> int: ...

def one() -> int uses counter:
    return counter.bump()

def twice(f: par Callable[[int], int]) -> int uses counter:
    par:
        a = f(1)
        b = f(2)
    return a + b

";

#[test]
fn an_exclusive_capability_in_two_branches_is_e402() {
    let op = format!(
        "{COUNTER}def both() -> int uses counter:
    par:
        a = counter.bump()
        b = counter.bump()
    return a + b
"
    );
    assert_eq!(codes(&op), ["E402"]);
    let via = op.replace("a = counter.bump()", "a = one()");
    assert_eq!(
        codes(&via.replace("b = counter.bump()", "b = one()")),
        ["E402"]
    );
    assert!(codes(&op.replace("a = counter.bump()", "a = 2")).is_empty());
}

#[test]
fn a_par_closure_that_uses_an_exclusive_capability_is_e417() {
    let arg = format!(
        "{COUNTER}def run() -> int uses counter:
    return twice(lambda x: counter.bump() + x)
"
    );
    assert_eq!(codes(&arg), ["E417"]);
    let body = format!(
        "{COUNTER}def all(xs: list[int]) -> list[int] uses counter:
    return par [one() + x for x in xs]
"
    );
    assert_eq!(codes(&body), ["E417"]);
}

#[test]
fn std_capabilities_stay_usable_from_every_branch() {
    let src = "def twice(f: par Callable[[int], int]) -> int uses rand, env:
    par:
        a = f(1)
        b = f(2)
    return a + b

def both() -> int uses io, time, env, rand:
    par:
        io.print(\"a\")
        io.print(\"b\")
    par:
        t1 = time.now()
        t2 = time.now()
    par:
        r1 = rand.below(9)
        r2 = rand.below(9)
    return twice(lambda x: rand.below(9) + len(env.args()) + x)
";
    assert_eq!(codes(src), Vec::<String>::new());
}
