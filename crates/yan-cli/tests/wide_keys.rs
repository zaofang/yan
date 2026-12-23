//! The wide, time and civil keys on every engine (#4174): `int128`, `uint128`, `Duration`,
//! `Instant` and the civil types key dicts, sorted dicts and sets alike on the interpreter, the
//! checked machine, native code and `--ub`, with one entry per value, the interpreter's order,
//! and the interpreter's missing-key panic. Every `uint128` is its own key, from 0 to
//! `2**128 - 1`. The payload hash of a missing key is the interpreter's on the machine
//! (`ubtest`'s payload tests) and in the runtime entry points native code calls (`yan_rt::map`'s
//! tests): native code leaves it in its process, so this test reads the rest.

mod common;

use std::process::{Command, Output};

const KEYED: &str = "def i(x: int128) -> int128:
    return x

def u(x: uint128) -> uint128:
    return x

def umax() -> uint128:
    return 340282366920938463463374607431768211455

def half() -> uint128:
    return 170141183460469231731687303715884105728

pub def main() uses io:
    w: dict[uint128, int] = {}
    w[u(0)] = 1
    w[half()] = 2
    w[umax()] = 3
    w[u(18446744073709551616)] = 4
    w[half()] = 5
    io.print(f\"{len(w)} {w[half()]} {w[umax()]} {u(1) in w}\")
    s: sorted_dict[uint128, int] = sorted_dict()
    s[umax()] = 1
    s[u(0)] = 2
    s[half()] = 3
    io.print(f\"{s.keys()}\")
    a: set[int128] = set()
    a.add(i(-170141183460469231731687303715884105728))
    a.add(i(170141183460469231731687303715884105727))
    a.add(i(-170141183460469231731687303715884105728))
    io.print(f\"{len(a)}\")
    d: dict[Duration, int] = {}
    d[Duration.seconds(-90)] = 1
    d[Duration.seconds(-90)] = 2
    d[Duration.millis(1)] = 3
    io.print(f\"{d}\")
    t: sorted_dict[Instant, int] = sorted_dict()
    t[Instant.from_unix_seconds(5)] = 1
    t[Instant.from_unix_seconds(-5)] = 2
    io.print(f\"{t.keys()}\")
    p: dict[PlainDate, str] = {}
    p[PlainDate(2024, 2, 29)] = \"leap\"
    p[PlainDate(1969, 12, 31)] = \"before\"
    io.print(f\"{p}\")
    c: dict[tuple[PlainDateTime, Period], int] = {}
    c[(PlainDateTime(PlainDate(2024, 2, 29), PlainTime(9, 5, 0, 500000000)), Period(days=1))] = 1
    c[(PlainDateTime(PlainDate(2024, 2, 29), PlainTime(9, 5, 0, 500000000)), Period(days=1))] = 2
    io.print(f\"{c}\")
    ny = TimeZone(\"America/New_York\")
    z: dict[TimeZone, int] = {}
    z[ny] = 1
    z[TimeZone.utc()] = 2
    z[TimeZone(\"America/New_York\")] = 3
    io.print(f\"{z}\")
";

const KEYED_OUT: &str = "4 5 3 False
[0, 170141183460469231731687303715884105728, 340282366920938463463374607431768211455]
2
{-PT1M30S: 2, PT0.001S: 3}
[1969-12-31T23:59:55Z, 1970-01-01T00:00:05Z]
{2024-02-29: 'leap', 1969-12-31: 'before'}
{(2024-02-29T09:05:00.5, P1D): 2}
{America/New_York: 3, UTC: 2}
";

/// A module's own `TimeZone` and `PlainTime`, records with std names and their own layouts
/// (R1417), key a dict by their fields as any record does: an `id` of 0 is no zone and an `ns`
/// past one day no time of day (#4182 review). Nothing here shows one: native code still shows
/// a record of a std name as the std type (#4181).
const OWN_STD_NAMES: &str = "@derive(Eq, Hash)
class TimeZone:
    id: int

@derive(Eq, Hash)
class PlainTime:
    ns: int

pub def main() uses io:
    z: dict[TimeZone, int] = {}
    z[TimeZone(id=0)] = 1
    z[TimeZone(id=7)] = 2
    z[TimeZone(id=0)] = 3
    io.print(f\"{len(z)} {z[TimeZone(id=0)]} {TimeZone(id=7) in z} {TimeZone(id=9) in z}\")
    t: dict[PlainTime, int] = {}
    t[PlainTime(ns=-1)] = 1
    t[PlainTime(ns=100000000000000)] = 2
    t[PlainTime(ns=-1)] = 3
    io.print(f\"{len(t)} {t[PlainTime(ns=-1)]} {PlainTime(ns=5) in t}\")
    s: sorted_dict[PlainTime, int] = sorted_dict()
    s[PlainTime(ns=100000000000000)] = 1
    s[PlainTime(ns=-1)] = 2
    io.print(f\"{len(s)} {s[PlainTime(ns=-1)]} {s[PlainTime(ns=100000000000000)]}\")
    io.print(f\"{t[PlainTime(ns=86400000000000)]}\")
";

const OWN_STD_NAMES_OUT: &str = "2 3 True False
2 3 False
2 2 1
";

/// A missing key of type `ty` made by `key`, in a dict or a sorted dict (`sorted`).
fn missing(ty: &str, key: &str, sorted: bool) -> String {
    let (coll, new) = if sorted {
        ("sorted_dict", "sorted_dict()")
    } else {
        ("dict", "{}")
    };
    format!(
        "def i(x: int128) -> int128:
    return x

def umax() -> uint128:
    return 340282366920938463463374607431768211455

pub def main() uses io:
    k = {key}
    d: {coll}[{ty}, int] = {new}
    io.print(\"start\")
    io.print(f\"{{d[k]}}\")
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
    // Per process, so concurrent test runs never share a file.
    let dir = common::TempDir::new(&format!("yan-wide-keys-{name}-{tag}"));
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
fn wide_time_and_civil_keys_agree_on_every_engine() {
    for flags in ENGINES {
        let out = run("keyed", flags, KEYED);
        let err = text(&out.stderr);
        assert!(out.status.success(), "{flags:?}: {err}");
        assert_eq!(text(&out.stdout), KEYED_OUT, "{flags:?}");
        if flags.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{err}");
        }
    }
}

#[test]
fn a_module_s_own_std_named_records_key_by_their_fields_on_every_engine() {
    for flags in ENGINES {
        let out = run("own-std-names", flags, OWN_STD_NAMES);
        let err = text(&out.stderr);
        assert_eq!(out.status.code(), Some(101), "{flags:?}: {err}");
        assert_eq!(text(&out.stdout), OWN_STD_NAMES_OUT, "{flags:?}: {err}");
        assert!(
            err.contains("panic(bounds): key PlainTime is not in the dict"),
            "{flags:?}: {err}"
        );
    }
}

#[test]
fn a_missing_wide_time_or_civil_key_panics_alike_on_every_engine() {
    // (the key type, the key, how the message shows it: a number by value, else its type)
    let cases = [
        (
            "int128",
            "i(-170141183460469231731687303715884105728)",
            "-170141183460469231731687303715884105728",
        ),
        (
            "uint128",
            "umax()",
            "340282366920938463463374607431768211455",
        ),
        ("Duration", "Duration.seconds(-3)", "-PT3S"),
        (
            "Instant",
            "Instant.from_unix_seconds(5)",
            "1970-01-01T00:00:05Z",
        ),
        ("PlainDate", "PlainDate(2024, 2, 29)", "PlainDate"),
        ("PlainTime", "PlainTime(9, 5)", "PlainTime"),
        (
            "PlainDateTime",
            "PlainDateTime(PlainDate(2024, 2, 29), PlainTime(9, 5))",
            "PlainDateTime",
        ),
        ("Period", "Period(days=2)", "Period"),
        ("TimeZone", "TimeZone.utc()", "TimeZone"),
    ];
    for (ty, key, shown) in cases {
        for sorted in [false, true] {
            // `Period` and `TimeZone` have no order, so no sorted dict holds them.
            if sorted && matches!(ty, "Period" | "TimeZone") {
                continue;
            }
            let what = if sorted { "sorted dict" } else { "dict" };
            let src = missing(ty, key, sorted);
            let want = format!("panic(bounds): key {shown} is not in the {what}");
            for flags in ENGINES {
                let out = run(&format!("missing-{ty}-{sorted}"), flags, &src);
                let err = text(&out.stderr);
                assert_eq!(out.status.code(), Some(101), "{ty} {what} {flags:?}: {err}");
                assert_eq!(text(&out.stdout), "start\n", "{ty} {what} {flags:?}");
                assert!(err.contains(&want), "{ty} {what} {flags:?}: {err}");
            }
        }
    }
}
