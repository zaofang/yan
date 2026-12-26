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

/// An actor message is Send by its own type, checked once in Yan Core (6.4, R1040): a generic
/// handler at its instantiation, directly, through a generic relay and by a one-way send, each
/// one E415 (#4371); at `int` and `Arc[int]` it is accepted.
#[test]
fn a_generic_handler_is_checked_at_its_instantiation() {
    let prelude = "class A:
    n: int

def put[T](var self: A, v: T) -> None:
    self.n += 1

def relay[U](a: Actor[A], v: U) -> None:
    a.put(v) else e -> None
";
    for (call, want) in [
        ("a.put(r.share()) else e -> None", &["E415"][..]),
        ("relay(a, r.share())", &["E415"]),
        ("actor.send(a).put(r.share()) else e -> None", &["E415"]),
        ("a.put(k) else e -> None", &[]),
        ("relay(a, s.share())", &[]),
    ] {
        let src = format!(
            "{prelude}\ndef f(a: Actor[A], r: Rc[int], k: int, s: Arc[int]) -> None:\n    {call}\n"
        );
        assert_eq!(checked_codes(&src), want, "{call}");
    }
}
