//! `int128` and `uint128` are copy scalars in two words (4.2 rule 2, #4175): a value stored into
//! a list, tuple, dict, record or `Some`, passed to a `take` parameter, used as an `else`
//! fallback, captured by a closure or bound by a pattern stays readable, with the same output on
//! the interpreter, the machine, native code and `--ub`, whose move tracking marked such a value
//! moved. `Duration`, `Instant`, `MonoInstant` and the civil types are not copy: a later use of
//! one that left is E413 on every engine, and its `copy` runs alike everywhere.

mod common;

use std::process::{Command, Output};

const ENGINES: [&[&str]; 4] = [
    &["--backend", "interp"],
    &["--backend", "machine"],
    &["--backend", "cranelift"],
    &["--ub"],
];

/// Every place a wide integer leaves its local by value, each followed by a use of the local.
const WIDE: &str = "class Box:
    u: uint128
    i: int128

def bump(take x: uint128) -> uint128:
    return x + 1

def neg(take x: int128) -> int128:
    return -x

def check(x: uint128) -> uint128 fail str:
    if x > 100:
        fail \"big\"
    return x

pub def main() uses io:
    u: uint128 = 18446744073709551621
    i: int128 = -18446744073709551619
    us = [u]
    it = (i, u, 1)
    du: dict[str, uint128] = {\"u\": u}
    di: dict[int128, int] = {i: 1}
    b = Box(u=u, i=i)
    x = b.u
    bs = [x, b.u]
    bt = (b.i, 0)
    o = Some(i)
    small: uint128 = 9
    r = check(small) else e -> small
    f = lambda: [u]
    g = lambda: (i, i)
    match o:
        case Some(v):
            vs = [v]
            io.print(f\"{v} {vs}\")
        case None:
            io.print(\"none\")
    io.print(f\"{bump(small)} {small} {neg(i)} {i} {r}\")
    io.print(f\"{u} {us} {i} {it}\")
    io.print(f\"{du} {di}\")
    io.print(f\"{b.u} {b.i} {bs} {bt} {x}\")
    io.print(f\"{f()} {g()} {u} {i}\")
";

const WIDE_OUT: &str = "-18446744073709551619 [-18446744073709551619]
10 9 18446744073709551619 -18446744073709551619 9
18446744073709551621 [18446744073709551621] -18446744073709551619 (-18446744073709551619, 18446744073709551621, 1)
{'u': 18446744073709551621} {-18446744073709551619: 1}
18446744073709551621 -18446744073709551619 [18446744073709551621, 18446744073709551621] (-18446744073709551619, 0) 18446744073709551621
[18446744073709551621] (-18446744073709551619, -18446744073709551619) 18446744073709551621 -18446744073709551619
";

/// The 128-bit time values and a civil date, each copied where it leaves.
const TIME: &str = "pub def main() uses io, time:
    d = Duration.millis(3)
    i = Instant.from_unix_seconds(0)
    m = time.monotonic()
    p = PlainDate(2026, 1, 2)
    ds = [d.copy()]
    it = (i.copy(), 1)
    ms = [m.copy()]
    ps = {1: p.copy()}
    io.print(f\"{d} {ds[0]} {i} {it[0]} {m == ms[0]} {p} {ps[1]}\")
";

const TIME_OUT: &str =
    "PT0.003S PT0.003S 1970-01-01T00:00:00Z 1970-01-01T00:00:00Z True 2026-01-02 2026-01-02\n";

fn run(name: &str, flags: &[&str], src: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("yan-wide-copy-{name}-{}", flags.join("")));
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
fn wide_integers_stay_readable_after_a_copy_on_every_engine() {
    for (name, src, want) in [("wide", WIDE, WIDE_OUT), ("time", TIME, TIME_OUT)] {
        for flags in ENGINES {
            let out = run(name, flags, src);
            assert!(
                out.status.success(),
                "{name} {flags:?}: {}{}",
                text(&out.stdout),
                text(&out.stderr)
            );
            assert_eq!(text(&out.stdout), want, "{name} {flags:?}");
        }
    }
}

#[test]
fn time_values_are_not_copy_on_any_engine() {
    for (ty, make) in [
        ("duration", "Duration.millis(3)"),
        ("instant", "Instant.from_unix_seconds(0)"),
        ("mono", "time.monotonic()"),
        ("date", "PlainDate(2026, 1, 2)"),
        ("time-of-day", "PlainTime(2, 30)"),
    ] {
        let src = format!(
            "pub def main() uses io, time:\n    v = {make}\n    xs = [v]\n    io.print(f\"{{v}} {{len(xs)}}\")\n"
        );
        for flags in ENGINES {
            let out = run(&format!("not-copy-{ty}"), flags, &src);
            let err = text(&out.stderr);
            assert!(
                !out.status.success() && err.contains("E413"),
                "{ty} {flags:?}: {}{err}",
                text(&out.stdout)
            );
        }
    }
}
