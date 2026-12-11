//! Arguments run in the order they are written, keyword or not, and an assignment runs its value
//! before its target's indexes, as in Python (#3360).

use super::*;

const TICK: &str = "class P:\n    x: int\n    y: int\n\n\
    def tick(var log: list[str], s: str) -> int:\n    log.append(s)\n    return len(log)\n\n\
    def three(a: int, b: int = 7, c: int = 9) -> int:\n    return a * 100 + b * 10 + c\n\n";

/// The output of `TICK` + `src` on the interpreter; it must lower and check clean.
fn run(src: &str) -> String {
    let src = format!("{TICK}{src}");
    let (m, d) = yan_yag::parse("t.yag", &src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check("t.yag", &src, &m);
    let codes: Vec<_> = d
        .iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .collect();
    assert!(codes.is_empty(), "{codes:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn keyword_arguments_run_in_the_order_written() {
    let src = "pub def main() uses io:\n    log: list[str] = []\n    \
               n = three(c=tick(&log, \"c\"), a=tick(&log, \"a\"))\n    \
               io.print(f\"{n} {log}\")\n    log = []\n    \
               p = P(y=tick(&log, \"y\"), x=tick(&log, \"x\"))\n    \
               io.print(f\"{p.x} {p.y} {log}\")\n";
    assert_eq!(run(src), "271 ['c', 'a']\n2 1 ['y', 'x']\n");
}

#[test]
fn an_assignment_runs_its_value_before_its_target() {
    let src = "pub def main() uses io:\n    log: list[str] = []\n    arr = [0, 0, 0]\n    \
               arr[tick(&log, \"i\")] = tick(&log, \"v\")\n    io.print(f\"{arr} {log}\")\n    \
               log = []\n    m = [[0, 0], [0, 0]]\n    \
               m[tick(&log, \"i\") - 1][tick(&log, \"j\") - 2] = tick(&log, \"v\")\n    \
               io.print(f\"{m} {log}\")\n    log = []\n    ps = [P(x=0, y=0), P(x=0, y=0)]\n    \
               ps[tick(&log, \"i\") - 1].x = tick(&log, \"v\")\n    \
               io.print(f\"{ps[1].x} {log}\")\n";
    assert_eq!(
        run(src),
        "[0, 0, 1] ['v', 'i']\n[[0, 0], [0, 1]] ['v', 'i', 'j']\n1 ['v', 'i']\n"
    );
}
