use super::*;

fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("elaborates");
    d.into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error && d.code != "E323")
        .map(|d| d.code)
        .collect()
}

#[test]
fn a_mutex_of_a_non_send_value_is_not_send() {
    let src = "def f(var tx: Sender[Mutex[Rc[int]]], m: Mutex[Rc[int]]) -> None fail Cancelled:
    tx.send(m)?
";
    assert_eq!(codes(src), ["E415"]);
}

#[test]
fn a_mutex_of_a_send_value_is_send() {
    let src = "def f(var tx: Sender[Mutex[int]], m: Mutex[int]) -> None fail Cancelled:
    tx.send(m)?
";
    assert!(codes(src).is_empty());
}

/// The error codes of lowering and checking `src`.
fn checked_codes(src: &str) -> Vec<String> {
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

/// A branch that calls a closure reaches what the closure captures (R1041, #3932).
#[test]
fn a_mutex_reached_through_a_closure_is_shared_between_par_branches() {
    for f in [
        "f = lambda: a.lock().get()",
        "f: Callable[[], int] = lambda: a.lock().get()",
        "h = lambda: a.lock().get()\n    f = lambda: h() + 1",
    ] {
        let src = format!(
            "def main() uses io:\n    a = Mutex[int](0)\n    {f}\n    par:\n        x = f()\n        y = a.lock().get()\n    print(x + y)\n"
        );
        assert_eq!(checked_codes(&src), ["E709"], "{f}");
        let free = src.replace("uses io:", "uses io, nondet:");
        assert!(checked_codes(&free).is_empty(), "{f}");
    }
}
