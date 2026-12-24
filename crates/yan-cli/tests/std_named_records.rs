//! A module's own record with a std type's name is an ordinary record on every engine (R1274,
//! R1417, 17.2, #4181). Native lowering recognized the built-in std types laid out as records
//! (`Duration`, `Instant`, `MonoInstant`, the civil types, `TimeZone`, `int128`, `uint128`,
//! `Command`, `Secret`, `sorted_dict` and `sorted_set`) by the record's name alone, so a
//! module's own `class Duration` showed as a duration on the machine, cranelift and `--ub`, a
//! `class PlainDate` as a date, and showing an own `class PlainTime` past one day panicked
//! "within a day". They show, compare, key and match as the interpreter's records now, with the
//! fields equal to the std type's (`Duration`, `PlainTime`, `TimeZone`) or not (`PlainDate`).
//! The std types themselves still show, key, match and measure as before.

mod common;

use std::process::{Command, Output};

/// Own records of std names, through `show`, `==`, ordering, dict, sorted dict, set and sorted
/// set keys, and `match`.
const OWN: &str = "@derive(Eq, Hash, Ord)
class Duration:
    hi: int
    lo: uint64

@derive(Eq, Hash, Ord)
class Instant:
    hi: int
    lo: uint64

@derive(Eq, Hash, Ord)
class PlainDate:
    days: int
    note: str

@derive(Eq, Hash, Ord)
class PlainTime:
    ns: int

@derive(Eq, Hash)
class TimeZone:
    id: int

@derive(Eq, Hash)
class Period:
    years: int
    months: int
    weeks: int
    days: int

def kind(d: Duration) -> str:
    match d:
        case Duration(hi=0, lo=l):
            return f\"small {l}\"
        case Duration(hi=h):
            return f\"big {h}\"

def place(p: PlainDate) -> str:
    match p:
        case PlainDate(days=0, note=n):
            return f\"epoch {n}\"
        case PlainDate(note=\"x\"):
            return \"x\"
        case _:
            return \"other\"

def zone(z: TimeZone) -> str:
    match z:
        case TimeZone(id=0):
            return \"none\"
        case TimeZone(id=i):
            return f\"zone {i}\"

pub def main() uses io:
    d = Duration(hi=1, lo=2)
    io.print(f\"{d.copy()} {[d.copy()]} {d.copy() == Duration(hi=1, lo=2)} {d < Duration(hi=1, lo=3)} {kind(Duration(hi=0, lo=7))} {kind(d.copy())}\")
    i = Instant(hi=-1, lo=5)
    io.print(f\"{i.copy()} {(i.copy(), 1)} {i.copy() < Instant(hi=0, lo=0)}\")
    p = PlainDate(days=1, note=\"a\")
    io.print(f\"{p.copy()} {place(PlainDate(days=0, note='e'))} {place(PlainDate(days=3, note='x'))} {place(p.copy())}\")
    t = PlainTime(ns=100000000000000)
    io.print(f\"{t.copy()} {t.copy() > PlainTime(ns=-1)} {[PlainTime(ns=-1)]}\")
    z = TimeZone(id=0)
    io.print(f\"{z.copy()} {z.copy() == TimeZone(id=0)} {z.copy() != TimeZone(id=7)} {zone(z.copy())} {zone(TimeZone(id=7))}\")
    q = Period(years=1, months=2, weeks=3, days=4)
    io.print(f\"{q.copy()} {q.copy() == Period(years=1, months=2, weeks=3, days=4)}\")
    dd: dict[Duration, int] = {}
    dd[d.copy()] = 1
    dd[Duration(hi=0, lo=0)] = 2
    dd[d] = 3
    io.print(f\"{dd} {dd.get(Duration(hi=0, lo=0))}\")
    st: sorted_dict[PlainTime, str] = sorted_dict()
    st[t] = \"late\"
    st[PlainTime(ns=-1)] = \"early\"
    io.print(f\"{st}\")
    si: sorted_set[Instant] = sorted_set()
    si.add(Instant(hi=0, lo=9))
    si.add(i)
    io.print(f\"{si}\")
    zs: set[TimeZone] = set()
    zs.add(TimeZone(id=7))
    zs.add(TimeZone(id=7))
    io.print(f\"{zs} {TimeZone(id=7) in zs} {z in zs}\")
    pq: dict[PlainDate, Period] = {}
    pq[p] = q
    io.print(f\"{pq}\")
";

const OWN_OUT: &str = "Duration(hi=1, lo=2) [Duration(hi=1, lo=2)] True True small 7 big 1
Instant(hi=-1, lo=5) (Instant(hi=-1, lo=5), 1) True
PlainDate(days=1, note='a') epoch e x other
PlainTime(ns=100000000000000) True [PlainTime(ns=-1)]
TimeZone(id=0) True True none zone 7
Period(years=1, months=2, weeks=3, days=4) True
{Duration(hi=1, lo=2): 3, Duration(hi=0, lo=0): 2} 2
sorted_dict({PlainTime(ns=-1): 'early', PlainTime(ns=100000000000000): 'late'})
sorted_set({Instant(hi=-1, lo=5), Instant(hi=0, lo=9)})
{TimeZone(id=7)} True False
{PlainDate(days=1, note='a'): Period(years=1, months=2, weeks=3, days=4)}
";

/// The other built-in names: own records shown and compared, never taken for the std type.
const OWN_MORE: &str = "@derive(Eq)
class PlainDateTime:
    days: int
    ns: int

@derive(Eq)
class MonoInstant:
    hi: int
    lo: uint64

class Command:
    program: str
    args: list[str]

@derive(Eq)
class Secret:
    value: int

class SortedMap:
    keys: list[int]
    vals: list[int]

class SortedSet:
    items: list[str]

pub def main() uses io:
    io.print(f\"{PlainDateTime(days=1, ns=-1)} {PlainDateTime(days=1, ns=-1) == PlainDateTime(days=1, ns=-1)}\")
    io.print(f\"{MonoInstant(hi=0, lo=5)} {[Secret(value=3)]} {Secret(value=3) == Secret(value=4)}\")
    io.print(f\"{Command(program='git', args=['--version'])}\")
    io.print(f\"{SortedMap(keys=[1], vals=[2])} {SortedSet(items=['a'])}\")
";

const OWN_MORE_OUT: &str = "PlainDateTime(days=1, ns=-1) True
MonoInstant(hi=0, lo=5) [Secret(value=3)] False
Command(program='git', args=['--version'])
SortedMap(keys=[1], vals=[2]) SortedSet(items=['a'])
";

/// The std types, which keep their own show, keys, literal patterns and `decreases` check.
const STD: &str = "def i(x: int128) -> int128:
    return x

def u(x: uint128) -> uint128:
    return x

def sign(x: int128) -> str:
    match x:
        case 0:
            return \"zero\"
        case -170141183460469231731687303715884105728:
            return \"min\"
        case _:
            return \"other\"

def down(n: int128) -> int128:
    decreases n
    if n <= 0:
        return n
    return down(n - 1)

pub def main() uses io:
    io.print(f\"{Duration.seconds(-90)} {[Instant.from_unix_seconds(5)]} {PlainDate(2024, 2, 29)} {PlainTime(9, 5)}\")
    io.print(f\"{PlainDateTime(PlainDate(2024, 2, 29), PlainTime(9, 5))} {Period(days=2)} {TimeZone.utc()} {i(-5)} {u(7)}\")
    io.print(f\"{Command('git', ['--version'])} {Secret(3)} {sign(i(0))} {sign(i(-170141183460469231731687303715884105728))} {sign(i(3))} {down(i(3))}\")
    sd: sorted_dict[PlainDate, Duration] = sorted_dict()
    sd[PlainDate(2024, 2, 29)] = Duration.millis(1)
    sd[PlainDate(1969, 12, 31)] = Duration.seconds(-1)
    io.print(f\"{sd}\")
    ss: sorted_set[int128] = sorted_set()
    ss.add(i(5))
    ss.add(i(-5))
    io.print(f\"{ss} {ss.first()}\")
    z: dict[TimeZone, Period] = {}
    z[TimeZone(\"America/New_York\")] = Period(months=1)
    z[TimeZone.utc()] = Period(weeks=2)
    io.print(f\"{z} {Duration.seconds(1) < Duration.seconds(2)} {PlainTime(9, 5) == PlainTime(9, 5)}\")
";

const STD_OUT: &str = "-PT1M30S [1970-01-01T00:00:05Z] 2024-02-29 09:05:00
2024-02-29T09:05:00 P2D UTC -5 7
Command(['git', '--version']) Secret(***) zero min other 0
sorted_dict({1969-12-31: -PT1S, 2024-02-29: PT0.001S})
sorted_set({-5, 5}) -5
{America/New_York: P1M, UTC: P2W} True True
";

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
    let dir = common::TempDir::new(&format!("yan-std-named-{name}-{tag}"));
    let file = dir.join("m.yag");
    std::fs::write(&file, src).unwrap();
    Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(&file)
        .output()
        .unwrap()
}

fn agree(name: &str, src: &str, want: &str) {
    for flags in ENGINES {
        let out = run(name, flags, src);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{name} {flags:?}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            want,
            "{name} {flags:?}: {err}"
        );
        if flags.contains(&"--report-live") {
            assert!(err.contains("live: 0"), "{name}: {err}");
        }
    }
}

#[test]
fn own_records_of_std_names_are_records_on_every_engine() {
    agree("own", OWN, OWN_OUT);
}

#[test]
fn own_records_of_other_built_in_names_are_records_on_every_engine() {
    agree("own-more", OWN_MORE, OWN_MORE_OUT);
}

#[test]
fn std_types_still_show_key_and_match_as_std_types() {
    agree("std", STD, STD_OUT);
}
