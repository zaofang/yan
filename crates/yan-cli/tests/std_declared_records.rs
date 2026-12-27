//! A module's own record named like a record std declares is an ordinary record on every engine
//! (R1274, R1417, 17.2, #4188). Std's `EncodingError`, `TimeError`, `CliError`, `SysError`,
//! `ProcError`, `JsonError`, `CsvError`, `Error`, `FsError`, `OsStr`, `DirEntry`,
//! `ReplayDiverged` and `ZonedDateTime` were bare records in Yan Core like the module's own, and
//! native lowering and the interpreter keyed std's behaviour on the bare name, so showing a
//! module's own `EncodingError` was an internal error on every engine. A module that declares a
//! type of a std type's name now holds std's as its copy `std.<module>.<name>`, reached or not,
//! and every engine asks whose a record is before it gives it std's behaviour. Std's own records
//! still show, fail and propagate as std's, alone and beside a module's own of their names.

mod common;

use std::process::{Command, Output};

/// A module's own records of std records' names, with no std use: shown, compared, matched, as
/// dict keys, as fields, and as failures.
const OWN: &str = r#"@derive(Eq, Hash)
class EncodingError:
    note: str

@derive(Eq, Hash)
class TimeError:
    at: int
    reason: str

@derive(Eq, Hash)
class CliError:
    message: str
    help: bool

@derive(Eq, Hash)
class SysError:
    code: int

@derive(Eq, Hash)
class ProcError:
    program: str

@derive(Eq, Hash)
class JsonError:
    line: int
    col: int

@derive(Eq, Hash)
class CsvError:
    row: int

@derive(Eq, Hash)
class Error:
    message: str

@derive(Eq, Hash)
class FsError:
    path: str
    reason: str

@derive(Eq, Hash)
class OsStr:
    bytes: int

@derive(Eq, Hash)
class DirEntry:
    name: str

@derive(Eq, Hash)
class ReplayDiverged:
    task: str
    index: int

@derive(Eq, Hash)
class ZonedDateTime:
    zone: str

class Holder:
    e: EncodingError
    t: TimeError
    z: ZonedDateTime
    s: SysError

def kind(e: EncodingError) -> str:
    match e:
        case EncodingError(note="x"):
            return "x"
        case EncodingError(note=n):
            return f"other {n}"

def when(t: TimeError) -> str:
    match t:
        case TimeError(at=0):
            return "zero"
        case TimeError(reason=r):
            return r

def bad(n: int) -> int fail ProcError:
    if n < 0:
        fail ProcError(program="neg")
    return n

def lost(n: int) -> int fail ReplayDiverged:
    if n < 0:
        fail ReplayDiverged(task="t", index=n)
    return n

pub def main() uses io:
    io.print(f"{EncodingError(note='x')} {kind(EncodingError(note='x'))} {kind(EncodingError(note='y'))}")
    io.print(f"{TimeError(at=0, reason='r')} {when(TimeError(at=0, reason='r'))} {when(TimeError(at=1, reason='s'))}")
    io.print(f"{CliError(message='m', help=False)} {SysError(code=4)} {ProcError(program='p')}")
    io.print(f"{JsonError(line=1, col=2)} {CsvError(row=3)} {Error(message='e')}")
    io.print(f"{FsError(path='p', reason='r')} {OsStr(bytes=5)} {DirEntry(name='d')}")
    io.print(f"{ReplayDiverged(task='t', index=1)} {ZonedDateTime(zone='z')}")
    h = Holder(e=EncodingError(note="h"), t=TimeError(at=2, reason="q"), z=ZonedDateTime(zone="w"), s=SysError(code=9))
    io.print(f"{h.e} {h.t} {h.z} {h.s}")
    io.print(f"{EncodingError(note='a') == EncodingError(note='a')} {SysError(code=1) == SysError(code=2)} {ZonedDateTime(zone='z') == ZonedDateTime(zone='z')}")
    d: dict[TimeError, int] = {}
    d[TimeError(at=1, reason="a")] = 1
    d[TimeError(at=1, reason="a")] = 2
    d[TimeError(at=2, reason="a")] = 3
    s: dict[SysError, str] = {}
    s[SysError(code=1)] = "one"
    io.print(f"{d} {s}")
    io.print(f"{bad(-1) else e -> e.program.len()} {bad(2) else e -> 0}")
    io.print(f"{lost(-3) else e -> e.index} {lost(4) else e -> 0}")
    m = bad(-1) else e -> 0
    io.print(f"{m}")
"#;

const OWN_OUT: &str = r#"EncodingError(note='x') x other y
TimeError(at=0, reason='r') zero s
CliError(message='m', help=False) SysError(code=4) ProcError(program='p')
JsonError(line=1, col=2) CsvError(row=3) Error(message='e')
FsError(path='p', reason='r') OsStr(bytes=5) DirEntry(name='d')
ReplayDiverged(task='t', index=1) ZonedDateTime(zone='z')
EncodingError(note='h') TimeError(at=2, reason='q') ZonedDateTime(zone='w') SysError(code=9)
True False True
{TimeError(at=1, reason='a'): 2, TimeError(at=2, reason='a'): 3} {SysError(code=1): 'one'}
3 2
-3 4
0
"#;

/// Std's records with no module type beside them: shown, failed with, propagated by `?` and
/// bound by `else e`.
const STD: &str = r#"class Bad:
    msg: str

@derive(Wire, Show, Eq)
class Row:
    a: int

def enc(n: int) -> str fail EncodingError:
    return f"{chr(n)?}"

def tz(s: str) -> str fail TimeError:
    z = ZonedDateTime.parse(s)?
    return f"{z} {z.zone}"

def js(s: str) -> str fail JsonError:
    return json.dump_value(json.parse_value(s)?)

def cs(s: str) -> str:
    rows = csv.parse[Row](s) else e -> [Row(a=e.row * 100 + e.line)]
    return f"{rows}"

def rd(p: str) -> str fail FsError uses fs:
    return fs.read(p)?

type Color = Dark() | Light()

@derive(Cli)
class Count:
    path: str
    color: Color

def check(xs: list[str]) -> str fail CliError:
    a = cli.parse_args[Count](xs)?
    return f"{a.path} {a.color}"

def entries(p: str) -> str fail FsError uses fs:
    es = fs.read_dir(p)?
    return f"{es}"

def inner() -> int fail Bad:
    fail Bad(msg="inner")

def outer() -> int fail Error:
    return inner().context("outer")?

def ctx() -> str fail Error:
    return f"{outer()?}"

def run(c: Command) -> str fail ProcError uses proc:
    out = proc.run(c)?
    return f"{out.code}"

pub def main() uses io, fs, proc:
    io.print(enc(66) else e -> f"{e}")
    io.print(enc(-1) else e -> f"{e} {e.at} {e.reason}")
    io.print(tz("2024-03-10T03:00:00-04:00[America/New_York]") else e -> f"{e}")
    io.print(tz("2024-03-10T03:00:00-05:00[America/New_York]") else e -> f"{e} {e.at}")
    io.print(js("[1, 2]") else e -> f"{e}")
    io.print(js("[1,") else e -> f"{e}")
    io.print(cs("a\nx\n"))
    io.print(cs("a\n1\n"))
    io.print(ctx() else e -> f"{e} {e.message} {e.context}")
    io.print(check(["a.txt", "dark"]) else e -> f"{e}")
    io.print(check(["a.txt", "red"]) else e -> f"{e} {e.help}")
    with fs = fake_fs({"a.txt": "hi", "d/x": "1"}):
        io.print(rd("a.txt") else e -> f"{e.reason}")
        io.print(rd("b.txt") else e -> f"{e.path} {e.reason}")
        io.print(entries("d") else e -> f"{e}")
    with proc = fake_proc({}):
        io.print(run(Command("ls")) else e -> f"{e} {e.reason}")
"#;

const STD_OUT: &str = r#"B
invalid scalar value at 0 0 Scalar()
2024-03-10T03:00:00-04:00[America/New_York] America/New_York
time zone offset mismatch at 19 19
[1,2]
line 1, col 4: unexpected end of input
[Row(a=102)]
[Row(a=1)]
Error(message="Bad(msg='inner')", context=['outer']) Bad(msg='inner') ['outer']
a.txt Dark()
error: invalid value 'red' for <color>: expected one of dark, light
usage: count [options] <path> <color> False
hi
b.txt not found
[DirEntry(name_os=OsStr(bytes=b'x'), path_os=OsStr(bytes=b'd/x'))]
ls: not in fake_proc NotFound()
"#;

/// [`STD`] in a module that declares its own records of std's names and names std's through
/// their modules, `encoding.EncodingError` (R1498): std's still show and propagate as std's, and
/// the module's own show, compare and key as records.
const BESIDE: &str = r#"@derive(Eq, Hash)
class EncodingError:
    at: int
    reason: str

@derive(Eq, Hash)
class TimeError:
    at: int
    reason: str

@derive(Eq, Hash)
class JsonError:
    line: int

@derive(Eq, Hash)
class CliError:
    message: str
    help: bool

@derive(Eq, Hash)
class Error:
    message: str
    context: list[str]

@derive(Eq, Hash)
class FsError:
    path: str
    reason: str

@derive(Eq, Hash)
class DirEntry:
    name: str

@derive(Eq, Hash)
class OsStr:
    text: str

@derive(Eq, Hash)
class ProcError:
    program: str
    reason: str
    message: str

class Bad:
    msg: str

@derive(Wire, Show, Eq)
class Row:
    a: int

def enc(n: int) -> str fail encoding.EncodingError:
    return f"{chr(n)?}"

def tz(s: str) -> str fail time.TimeError:
    z = ZonedDateTime.parse(s)?
    return f"{z} {z.zone}"

def js(s: str) -> str fail json.JsonError:
    return json.dump_value(json.parse_value(s)?)

def cs(s: str) -> str:
    rows = csv.parse[Row](s) else e -> [Row(a=e.row * 100 + e.line)]
    return f"{rows}"

def rd(p: str) -> str fail fs.FsError uses fs:
    return fs.read(p)?

type Color = Dark() | Light()

@derive(Cli)
class Count:
    path: str
    color: Color

def check(xs: list[str]) -> str fail cli.CliError:
    a = cli.parse_args[Count](xs)?
    return f"{a.path} {a.color}"

def entries(p: str) -> str fail fs.FsError uses fs:
    es = fs.read_dir(p)?
    return f"{es}"

def inner() -> int fail Bad:
    fail Bad(msg="inner")


def run(c: Command) -> str fail proc.ProcError uses proc:
    out = proc.run(c)?
    return f"{out.code}"

pub def main() uses io, fs, proc:
    io.print(enc(66) else e -> f"{e}")
    io.print(enc(-1) else e -> f"{e} {e.at} {e.reason}")
    io.print(tz("2024-03-10T03:00:00-04:00[America/New_York]") else e -> f"{e}")
    io.print(tz("2024-03-10T03:00:00-05:00[America/New_York]") else e -> f"{e} {e.at}")
    io.print(js("[1, 2]") else e -> f"{e}")
    io.print(js("[1,") else e -> f"{e}")
    io.print(cs("a\nx\n"))
    io.print(cs("a\n1\n"))
    io.print(check(["a.txt", "dark"]) else e -> f"{e}")
    io.print(check(["a.txt", "red"]) else e -> f"{e} {e.help}")
    with fs = fake_fs({"a.txt": "hi", "d/x": "1"}):
        io.print(rd("a.txt") else e -> f"{e.reason}")
        io.print(rd("b.txt") else e -> f"{e.path} {e.reason}")
        io.print(entries("d") else e -> f"{e}")
    with proc = fake_proc({}):
        io.print(run(Command("ls")) else e -> f"{e} {e.reason}")
    a = EncodingError(at=1, reason="r")
    b = TimeError(at=2, reason="t")
    j = JsonError(line=3)
    io.print(f"{a} {b} {j} {[j.copy()]}")
    c = CliError(message="m", help=True)
    g = Error(message="e", context=["c"])
    f = FsError(path="p", reason="q")
    io.print(f"{c} {g} {f}")
    n = DirEntry(name="n")
    o = OsStr(text="o")
    p = ProcError(program="g", reason="r", message="m")
    io.print(f"{n} {o} {p}")
    d: dict[FsError, int] = {}
    d[FsError(path="p", reason="q")] = 1
    d[FsError(path="p", reason="q")] = 2
    d[FsError(path="x", reason="q")] = 3
    io.print(f"{d} {a == EncodingError(at=1, reason='r')} {a == EncodingError(at=2, reason='r')}")
"#;

const BESIDE_OUT: &str = r#"B
invalid scalar value at 0 0 Scalar()
2024-03-10T03:00:00-04:00[America/New_York] America/New_York
time zone offset mismatch at 19 19
[1,2]
line 1, col 4: unexpected end of input
[Row(a=102)]
[Row(a=1)]
a.txt Dark()
error: invalid value 'red' for <color>: expected one of dark, light
usage: count [options] <path> <color> False
hi
b.txt not found
[DirEntry(name_os=OsStr(bytes=b'x'), path_os=OsStr(bytes=b'd/x'))]
ls: not in fake_proc NotFound()
EncodingError(at=1, reason='r') TimeError(at=2, reason='t') JsonError(line=3) [JsonError(line=3)]
CliError(message='m', help=True) Error(message='e', context=['c']) FsError(path='p', reason='q')
DirEntry(name='n') OsStr(text='o') ProcError(program='g', reason='r', message='m')
{FsError(path='p', reason='q'): 2, FsError(path='x', reason='q'): 3} True False
"#;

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
    let dir = common::TempDir::new(&format!("yan-std-declared-{name}-{tag}"));
    let file = dir.join("m.yag");
    std::fs::write(&file, src).unwrap();
    Command::new(common::yan())
        .arg("run")
        .args(flags)
        .arg(&file)
        .output()
        .unwrap()
}

/// Every engine prints `want`, the interpreter's output.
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
fn own_records_of_std_declared_names_are_records_on_every_engine() {
    agree("own", OWN, OWN_OUT);
}

#[test]
fn std_declared_records_still_show_fail_and_propagate_on_every_engine() {
    agree("std", STD, STD_OUT);
}

#[test]
fn std_declared_records_beside_own_records_of_their_names_on_every_engine() {
    agree("beside", BESIDE, BESIDE_OUT);
}
