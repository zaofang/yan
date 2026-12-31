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

/// The `E` codes of lowering `TICK` + `src`.
fn errors(src: &str) -> Vec<String> {
    let src = format!("{TICK}{src}");
    let (m, d) = yan_yag::parse("t.yag", &src, false);
    assert!(d.is_empty(), "{d:?}");
    let (_, d) =
        elaborate("t.yag", &src, &m.expect("parses"), Options::default()).expect("supported");
    d.into_iter()
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code)
        .collect()
}

#[test]
fn an_index_call_that_lowers_to_a_literal_runs_once() {
    let src = "pub def main() uses io:\n    log: list[str] = []\n    arr = [5, 6, 7]\n    \
               arr[len((tick(&log, \"idx\"),))] += tick(&log, \"val\")\n    \
               io.print(f\"{arr} {log}\")\n";
    assert_eq!(run(src), "[5, 8, 7] ['idx', 'val']\n");
}

#[test]
fn an_array_tuple_index_keeps_its_parts() {
    let src = "def f(var a: Array[2, 2, int], var log: list[str]):\n    \
               a[(tick(&log, \"i\") - 1, 0)] += 1\n";
    assert_eq!(errors(src), Vec::<String>::new());
}

#[test]
fn a_missing_key_starts_at_the_default_wherever_the_map_is() {
    // A map in a list, a sorted dict and a sorted dict in a record (R438, R911, #4829).
    let src = "class R:\n    s: sorted_dict[int, list[int]]\n\n\
               pub def main() uses io:\n    log: list[str] = []\n    \
               ds: list[dict[str, int]] = [{}]\n    ds[0][key(&log)] += 1\n    \
               ds[0][\"b\"] -= 1\n    io.print(f\"{ds} {log}\")\n    \
               s: sorted_dict[str, bigint] = sorted_dict({\"b\": 2})\n    \
               s[\"a\"] += 1\n    s[\"b\"] += 1\n    io.print(f\"{s}\")\n    \
               r = R(s=sorted_dict({}))\n    r.s[3] += [4]\n    r.s[3] += [5]\n    \
               io.print(f\"{r.s}\")\n";
    assert_eq!(
        run(src),
        "[{'a': 1, 'b': -1}] ['key']\nsorted_dict({'a': 1, 'b': 3})\nsorted_dict({3: [4, 5]})\n"
    );
}

#[test]
fn an_earlier_index_is_read_before_a_later_index_call() {
    // Python reads `m[i + 0]` and `m[i]` before `bump` changes `i`.
    let src = "def bump(var i: int) -> int:\n    i = 1\n    return 0\n\n\
               pub def main() uses io:\n    i = 0\n    m = [[10], [20]]\n    \
               m[i + 0][bump(&i)] += 1\n    i = 0\n    m[i][bump(&i)] += 1\n    \
               io.print(f\"{m} {i}\")\n";
    assert_eq!(run(src), "[[12], [20]] 1\n");
}

#[test]
fn a_pinned_dict_key_takes_the_key_type() {
    let src = "def zero() -> int:\n    return 0\n\n\
               pub def main() uses io:\n    d: dict[uint8, list[int]] = {0: [1]}\n    \
               d[0 + 0][zero()] += 1\n    io.print(f\"{d[0][0]}\")\n";
    assert_eq!(run(src), "2\n");
}
