//! A `bigint` keys every keyed collection on every engine (#4172): a dict, a sorted dict, a set,
//! a sorted set, a heap, a sort and a tuple comparison, ordered by value across signs and
//! widths, with the output and the missing-key panic of the interpreter on the checked machine,
//! native code and `--ub`. Native code frees every key block. A `uint128` orders the same
//! collections by its unsigned value.

mod common;

use std::process::{Command, Output};

/// Dicts, sets and sorted dicts keyed by negative, zero and huge values.
const KEYED: &str = "pub def main() uses io:
    d: dict[bigint, str] = {}
    d[bigint(3)] = \"three\"
    d[bigint(-5)] = \"minus five\"
    d[bigint(0)] = \"zero\"
    d[bigint(2) ** 100] = \"huge\"
    d[bigint(3)] = \"THREE\"
    io.print(f\"{len(d)} {d[bigint(3)]} {d[bigint(2) ** 100]} {bigint(7) in d}\")
    io.print(f\"{d}\")
    s: sorted_dict[bigint, int] = sorted_dict()
    s[bigint(2) ** 100] = 1
    s[bigint(-1) - bigint(2) ** 80] = 2
    s[bigint(0)] = 3
    s[bigint(-5)] = 4
    s[bigint(5)] = 5
    s[bigint(-2) ** 63] = 6
    s[bigint(2) ** 64] = 7
    io.print(f\"{s.keys()}\")
    t: set[bigint] = set()
    t.add(bigint(4))
    t.add(bigint(4))
    t.add(bigint(-4))
    io.print(f\"{len(t)} {bigint(-4) in t} {bigint(9) in t}\")
";

const KEYED_OUT: &str = "4 THREE huge False
{3: 'THREE', -5: 'minus five', 0: 'zero', 1267650600228229401496703205376: 'huge'}
[-1208925819614629174706177, -9223372036854775808, -5, 0, 5, 18446744073709551616, 1267650600228229401496703205376]
2 True False
";

/// A tuple whose sum field differs is unequal and reads its later fields at their own slots.
const SUM_THEN_BIGINT: &str = "type Tag = A(v: int) | B(w: int)

pub def main() uses io:
    x = (A(1), bigint(2) ** 70, \"s\")
    y = (B(1), bigint(2) ** 70, \"s\")
    z = (A(1), bigint(2) ** 70, \"s\")
    io.print(f\"{x == y} {x != y} {x == z}\")
";

const SUM_THEN_BIGINT_OUT: &str = "False True True\n";

/// The other users of the key schema: sorts, `min` and `max`, a heap, tuple keys, a sorted set
/// and sorted-dict queries.
const ORDERED: &str = "pub def main() uses io:
    a = bigint(2) ** 70
    n = bigint(-3)
    xs = [a.copy(), n.copy(), bigint(0), bigint(-2) ** 65, bigint(7)]
    xs.sort()
    io.print(f\"{xs}\")
    io.print(f\"{sorted([bigint(5), bigint(-5), bigint(0)])}\")
    io.print(f\"{(bigint(1), 2) == (bigint(1), 2)} {(bigint(1), 2) < (bigint(-1), 3)}\")
    io.print(f\"{max([bigint(-9), bigint(4)])} {min([bigint(-9), bigint(4)])}\")
    h: heap[bigint] = heap()
    h.push(bigint(9))
    h.push(bigint(-2) ** 70)
    h.push(bigint(0))
    io.print(f\"{h}\")
    d: dict[tuple[bigint, str], int] = {}
    d[(bigint(1), \"a\")] = 1
    d[(bigint(1), \"a\")] = 2
    d[(bigint(-1), \"a\")] = 3
    io.print(f\"{d}\")
    ss: sorted_set[bigint] = sorted_set()
    ss.add(bigint(3))
    ss.add(bigint(-3))
    ss.add(bigint(2) ** 65)
    ss.add(bigint(3))
    io.print(f\"{ss}\")
    s: sorted_dict[bigint, int] = sorted_dict()
    s[bigint(-10)] = 1
    s[bigint(10)] = 2
    io.print(f\"{s.floor(bigint(0))} {s.ceiling(bigint(0))} {s.first()} {s.last()}\")
";

const ORDERED_OUT: &str = "[-36893488147419103232, -3, 0, 7, 1180591620717411303424]
[-5, 0, 5]
True False
4 -9
heap([0, 9, 1180591620717411303424])
{(1, 'a'): 2, (-1, 'a'): 3}
sorted_set({-3, 3, 36893488147419103232})
(-10, 1) (10, 2) (-10, 1) (10, 2)
";

/// The same uses of the key schema with `uint128`, whose values from 2**127 on order past the
/// smaller ones (#4172): its two words order as one unsigned value.
const UINT128: &str = "def big() -> uint128:
    return 340282366920938463463374607431768211455

def mid() -> uint128:
    return 170141183460469231731687303715884105728

pub def main() uses io:
    xs: list[uint128] = [big(), 0, mid(), 1]
    xs.sort()
    io.print(f\"{xs}\")
    io.print(f\"{max(xs)} {min(xs)} {(big(), 1) < (1, 1)}\")
    h: heap[uint128] = heap()
    h.push(big())
    h.push(1)
    io.print(f\"{h}\")
    s: sorted_dict[uint128, int] = sorted_dict()
    s[big()] = 1
    s[0] = 2
    s[18446744073709551616] = 3
    s[mid()] = 4
    io.print(f\"{s.keys()}\")
";

const UINT128_OUT: &str = "[0, 1, 170141183460469231731687303715884105728, 340282366920938463463374607431768211455]
340282366920938463463374607431768211455 0 False
heap([1, 340282366920938463463374607431768211455])
[0, 18446744073709551616, 170141183460469231731687303715884105728, 340282366920938463463374607431768211455]
";

/// A heap of `bigint`s pops in value order, as the heap itself orders them, not a sorted copy
/// as its display shows.
const HEAP_POPS: &str = "pub def main() uses io:
    h: heap[bigint] = heap()
    h.push(bigint(2) ** 70)
    h.push(bigint(0))
    h.push(bigint(9))
    h.push(bigint(-2) ** 65)
    a = h.pop()
    b = h.pop()
    c = h.pop()
    d = h.pop()
    io.print(f\"{a} {b} {c} {d} {len(h)}\")
";

const HEAP_POPS_OUT: &str = "-36893488147419103232 0 9 1180591620717411303424 0\n";

/// A missing key of a dict (`false`) or a sorted dict.
fn missing(sorted: bool) -> String {
    let (ty, new) = if sorted {
        ("sorted_dict[bigint, int]", "sorted_dict()")
    } else {
        ("dict[bigint, int]", "{}")
    };
    format!(
        "pub def main() uses io:
    d: {ty} = {new}
    d[bigint(1)] = 1
    io.print(f\"{{d[bigint(1)]}}\")
    io.print(f\"{{d[bigint(-2) ** 71]}}\")
"
    )
}

const ENGINES: [&[&str]; 4] = [
    &["--backend", "interp"],
    &["--backend", "machine"],
    &["--backend", "cranelift", "--report-live"],
    &["--ub"],
];

fn run(name: &str, flags: &[&str], src: &str) -> Output {
    let tag: String = flags
        .concat()
        .chars()
        .filter(char::is_ascii_alphanumeric)
        .collect();
    let dir = std::env::temp_dir().join(format!("yan-bigint-keys-{name}-{tag}"));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("m.yag");
    std::fs::write(&file, src).unwrap();
    Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(&file)
        .output()
        .unwrap()
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn bigint_keys_agree_on_every_engine() {
    for (name, src, want) in [
        ("keyed", KEYED, KEYED_OUT),
        ("ordered", ORDERED, ORDERED_OUT),
        ("uint128", UINT128, UINT128_OUT),
        ("sum-then-bigint", SUM_THEN_BIGINT, SUM_THEN_BIGINT_OUT),
        ("heap-pops", HEAP_POPS, HEAP_POPS_OUT),
    ] {
        for flags in ENGINES {
            let out = run(name, flags, src);
            let err = text(&out.stderr);
            assert!(out.status.success(), "{name} {flags:?}: {err}");
            assert_eq!(text(&out.stdout), want, "{name} {flags:?}");
            if flags.contains(&"--report-live") {
                assert!(err.contains("live: 0"), "{name}: {err}");
            }
        }
    }
}

#[test]
fn a_missing_bigint_key_panics_alike_on_every_engine() {
    for sorted in [false, true] {
        let src = missing(sorted);
        let what = if sorted { "sorted dict" } else { "dict" };
        let want = format!("panic(bounds): key -2361183241434822606848 is not in the {what}");
        for flags in ENGINES {
            let out = run(&format!("missing-{sorted}"), flags, &src);
            let err = text(&out.stderr);
            assert_eq!(out.status.code(), Some(101), "{what} {flags:?}: {err}");
            assert_eq!(text(&out.stdout), "1\n", "{what} {flags:?}");
            assert!(err.contains(&want), "{what} {flags:?}: {err}");
        }
    }
}
