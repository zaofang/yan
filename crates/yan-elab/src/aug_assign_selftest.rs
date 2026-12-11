//! An augmented assignment chooses its target's place once: each index of the target that calls
//! anything runs once, before the value (R457, #3489).

use super::*;

const TICK: &str = "def tick(var log: list[str], s: str) -> int:\n    log.append(s)\n    \
    return len(log)\n\ndef key(var log: list[str]) -> str:\n    log.append(\"key\")\n    \
    return \"a\"\n\n";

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
fn an_augmented_assignment_runs_each_index_of_its_target_once() {
    let src = "pub def main() uses io:\n    log: list[str] = []\n    arr = [5, 6, 7]\n    \
               arr[tick(&log, \"idx\") - 1] += tick(&log, \"val\")\n    \
               io.print(f\"{arr} {log}\")\n    log = []\n    d: dict[str, int] = {}\n    \
               d[key(&log)] += 1\n    d[key(&log)] += 1\n    io.print(f\"{d} {log}\")\n    \
               log = []\n    m = [[1, 2], [3, 4]]\n    \
               m[tick(&log, \"i\")][tick(&log, \"j\") - 1] *= 10\n    io.print(f\"{m} {log}\")\n";
    assert_eq!(
        run(src),
        "[7, 6, 7] ['idx', 'val']\n{'a': 2} ['key', 'key']\n[[1, 2], [3, 40]] ['i', 'j']\n"
    );
}
