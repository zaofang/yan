//! A std signature resolves its type names in std (17.2, #4110): a module that declares its own
//! `EncodingError`, or its own `EncodingReason`, and calls `chr` gets `chr`'s std error, with
//! the same output on the interpreter, the machine, native code and `--ub`. What elaboration
//! makes or recognizes of a std type names it the same way (#4125): a derived `From`, a std
//! default, `Cancelled` and the log levels, `seeded(state)` and `Regex`'s methods, and what
//! native code recognizes of a std failure: an actor's `Stopped` and `Deadlock`, a cancelled
//! `par` branch and a shield's `ShieldTimeout`. A failure elaboration adds where no signature
//! names it is std's too (#4145): a send's `Full` and a handler call's `Stopped`, which no
//! `error.Stopped` names, and a remote call's transport failures; std.chan's `Full[T]` and
//! std.actor's `Full` stay two types.

mod common;

use std::process::{Command, Output};

/// The issue's program: an own `EncodingError` whose reason is the module's sum.
const OWN_ERROR: &str = "type Foo = A() | B()

class EncodingError:
    at: int
    reason: Foo

def kind(r: EncodingReason) -> char:
    match r:
        case Scalar():
            return c's'
        case Utf8():
            return c'u'
        case Hex():
            return c'h'
        case Base64():
            return c'b'

def mine() -> EncodingError:
    return EncodingError(at=7, reason=B())

def text(n: int) -> str fail encoding.EncodingError:
    c = chr(n)?
    return f\"{c}\"

def main() uses io:
    c = chr(65) else e -> c'x'
    io.print(f\"{c}\")
    io.print(f\"{chr(-1) else e -> kind(e.reason)}\")
    io.print(text(66) else e -> f\"{e}\")
    io.print(text(0xD800) else e -> f\"{e} {e.at}\")
    io.print(f\"{mine().at}\")
";

const OWN_ERROR_OUT: &str = "A\ns\nB\ninvalid scalar value at 0 0\n7\n";

/// An own `EncodingReason`, which std's `EncodingError` does not take as its reason.
const OWN_REASON: &str = "type EncodingReason = Custom()

def name(r: EncodingReason) -> str:
    match r:
        case Custom():
            return \"custom\"

def main() uses io:
    c = chr(65) else e -> c'x'
    io.print(f\"{c}\")
    io.print(f\"{chr(0x110000) else e -> c'?'}\")
    io.print(name(Custom()))
";

const OWN_REASON_OUT: &str = "A\n?\ncustom\n";

/// Item 7: `floor_div`'s omitted `NearestEven()` is std's beside a module's own `Round` that
/// takes the variant's name; `sqrt` defaults its rounding the same way.
const OWN_ROUND: &str = "type Round = NearestEven() | Up()

def pick(r: Round) -> int:
    match r:
        case NearestEven():
            return 0
        case Up():
            return 1

def main() uses io:
    io.print(f\"{math.floor_div(7.0, 2.0)} {math.sqrt(4.0)} {pick(Up())}\")
";

const OWN_ROUND_OUT: &str = "3.0 2.0 1\n";

/// Item 8: `time.sleep` fails with std's `Cancelled` beside a module's own; native code reads
/// the failure an `else` discards by the copy's name.
const OWN_CANCELLED: &str = "class Cancelled:
    why: str

def nap() -> None uses time:
    time.sleep(1 * ms) else return

def main() uses io, time:
    nap()
    io.print(Cancelled(why=\"mine\").why)
";

const OWN_CANCELLED_OUT: &str = "mine\n";

/// Item 9: `log.warn` is `log.event(WarnLevel(), ...)` with std's level beside a module's own
/// `Level`, and `log.info` names std's `InfoLevel` though the module's `Level` has one too.
const OWN_LEVEL: &str = "type Level = InfoLevel() | Loud()

def name(l: Level) -> str:
    match l:
        case InfoLevel():
            return \"mine\"
        case Loud():
            return \"loud\"

def main() uses io, log:
    log.info(\"hello\", n=1)
    log.warn(\"careful\")
    io.print(name(InfoLevel()))
";

const OWN_LEVEL_OUT: &str = "mine\n";

/// Item 13: a record of the module named as a variant of std's `Level`, and `log.InfoLevel()` where `log` is the
/// capability.
const OWN_LEVEL_RECORD: &str = "class InfoLevel:
    n: int

def main() uses io, log:
    log.info(\"hello\", n=1)
    log.event(log.WarnLevel(), \"careful\", [])
    io.print(f\"{InfoLevel(n=2).n}\")
";

const OWN_LEVEL_RECORD_OUT: &str = "2\n";

/// Item 10: `seeded(state)` restores std's `RandState` beside a module's own.
const OWN_RAND_STATE: &str = "class RandState:
    n: int

def two() -> str uses rand:
    a = rand.next_u64()
    b = rand.next_u64()
    return f\"{a} {b}\"

pub def main() uses io, rand:
    with rand = seeded(7):
        st = rand.state() else return
        x = two()
        with rand = seeded(st):
            io.print(f\"{two() == x}\")
    io.print(f\"{RandState(n=3).n}\")
";

const OWN_RAND_STATE_OUT: &str = "True\n3\n";

/// Item 11: std `Regex`'s methods stay reachable beside a module's own `Regex`.
const OWN_REGEX: &str = "class Regex:
    pat: str

def find(p: str, s: str) -> list[str] fail regex.RegexError:
    r = regex.compile(p)?
    return r.find_all_text(s)

pub def main() uses io:
    io.print(f\"{find(r'\\d+', 'a12b3') else e -> []}\")
    io.print(Regex(pat=\"x\").pat)
";

const OWN_REGEX_OUT: &str = "['12', '3']\nx\n";

/// Item 6: a derived `From` from std's `EncodingError` beside a module's own, through a `?` on
/// `chr` and on a function of the module.
const OWN_FROM: &str = "class EncodingError:
    note: str

@derive(From)
type AppError = Enc(e: encoding.EncodingError) | Mine(m: EncodingError)

def raw(n: int) -> char fail encoding.EncodingError:
    return chr(n)?

def direct(n: int) -> char fail AppError:
    return chr(n)?

def through(n: int) -> char fail AppError:
    return raw(n)?

def kind(e: AppError) -> str:
    match e:
        case Enc(e=x):
            return f\"enc {x.at}\"
        case Mine(m=x):
            return x.note

def text(n: int) -> str fail AppError:
    c = direct(n)?
    d = through(n)?
    return f\"{c}{d}\"

def main() uses io:
    io.print(text(65) else e -> kind(e))
    io.print(text(-1) else e -> kind(e))
    io.print(text(-1) else e -> kind(e))
    io.print(kind(Mine(m=EncodingError(note=\"mine\"))))
";

const OWN_FROM_OUT: &str = "AA\nenc 0\nenc 0\nmine\n";

/// A handler call and a send fail with std's `Stopped` and `Deadlock` beside a module's own:
/// native code maps the runtime's failed status to the copy's member, never to `unreachable`.
const OWN_STOPPED: &str = "class Stopped:
    why: str

class Deadlock:
    why: str

class C:
    n: int

def inc(var self: C, by: int) -> int fail str:
    if by < 0:
        fail \"negative\"
    self.n += by
    return self.n

def get(var self: C) -> int:
    return self.n

def add(var self: C, by: int):
    self.n += by

def ping(var self: C, other: Actor[C]) -> int fail error.Stopped | Timeout | Cancelled | error.Deadlock:
    self.n += 1
    return other.ping(other)?

def main() uses io:
    c = actor.spawn(C(n=0))
    print(c.inc(1) else e -> -1)
    print(c.inc(-1) else e -> -1)
    print(c.get() else e -> -2)
    actor.send(c).add(5) else e -> print(\"undelivered\")
    a = actor.spawn(C(n=0))
    print(a.ping(a) else e -> -3)
    print(a.get() else -4)
    print(Stopped(why=\"mine\").why + Deadlock(why=\"too\").why)
";

const OWN_STOPPED_OUT: &str = "1\n-1\n-2\nundelivered\n-3\n-4\nminetoo\n";

/// A `par concurrent` ranks std's `Cancelled` below every other failure beside a module's own
/// `Cancelled`, so the failing branch's `Bad` wins (R394).
const OWN_CANCELLED_PAR: &str = "class Cancelled:
    why: str

@derive(Show)
class Bad:
    n: int

def wait(var rx: Receiver[int]) -> None fail error.Cancelled:
    _ = rx.recv()?

def boom(n: int) -> None fail Bad:
    fail Bad(n=n)

def only_one_fails() -> str fail error.Cancelled | Bad:
    _, rx = Channel[int](0)
    _, rx2 = Channel[int](0)
    par concurrent:
        wait(&rx)?
        boom(7)?
        wait(&rx2)?
    return \"ok\"

pub def main() uses io:
    with sched = sequential():
        io.print(only_one_fails() else err -> f\"{err}\")
    io.print(Cancelled(why=\"mine\").why)
";

const OWN_CANCELLED_PAR_OUT: &str = "Bad(n=7)\nmine\n";

/// A shield's own expiry leaves as std's `ShieldTimeout` beside a module's own (R812).
const OWN_SHIELD_TIMEOUT: &str = "class ShieldTimeout:
    why: str

def hold() -> str fail Cancelled | Timeout | error.ShieldTimeout uses io, time, shield:
    with shield(10 * ms):
        time.sleep(1 * s)?
    return \"ok\"

pub def main() uses io, time, shield:
    with time = virtual(time.now()):
        io.print(hold() else err -> f\"{err}\")
    io.print(ShieldTimeout(why=\"mine\").why)
";

const OWN_SHIELD_TIMEOUT_OUT: &str = "ShieldTimeout()\nmine\n";

/// #4145: a `Reject` send fails with std.actor's `Full` beside a module's own `Full`, which no
/// signature of the module names.
const OWN_FULL: &str = "class Full:
    why: str

class Log:
    n: int

def add(var self: Log, v: int):
    self.n += v

def total(var self: Log) -> int:
    return self.n

def main() uses io, nondet:
    a: Actor[Log, Reject] = actor.spawn(Log(n=0), capacity=1)
    actor.send(a).add(1) else e -> print(f\"{e}\")
    actor.send(a).add(2) else e -> print(f\"{e}\")
    print(a.total() else -1)
    print(Full(why=\"mine\").why)
";

const OWN_FULL_OUT: &str = "Undelivered(reason=Full(), args=(2,))\n1\nmine\n";

/// #4145: std.chan's `Full[T]` and std.actor's `Full` in one module, each its own type, with
/// and without a module's own `Full`, which names chan's through its module.
const BOTH_FULL: &str = "class Log:
    n: int

def add(var self: Log, v: int):
    self.n += v

def total(var self: Log) -> int:
    return self.n

def push(var tx: Sender[int], v: int) -> str fail Full[int] | Cancelled uses nondet:
    tx.try_send(v)?
    return \"sent\"

def main() uses io, nondet:
    a: Actor[Log, Reject] = actor.spawn(Log(n=0), capacity=1)
    actor.send(a).add(1) else e -> print(f\"{e}\")
    actor.send(a).add(2) else e -> print(f\"{e}\")
    print(a.total() else -1)
    tx, rx = Channel[int](1)
    print(push(&tx, 1) else e -> f\"{e}\")
    print(push(&tx, 2) else e -> f\"{e}\")
";

const BOTH_FULL_OUT: &str = "Undelivered(reason=Full(), args=(2,))\n1\nsent\nFull(value=2)\n";

/// #4145: a handler call fails with std's `Stopped`, whose `StopReason` std declares too,
/// beside a module's own `Stopped` that no `error.Stopped` names.
const OWN_STOPPED_UNNAMED: &str = "class Stopped:
    why: str

class C:
    n: int

def inc(var self: C, by: int) -> int fail str:
    if by < 0:
        fail \"negative\"
    self.n += by
    return self.n

def get(var self: C) -> int:
    return self.n

def add(var self: C, by: int):
    self.n += by

def main() uses io:
    c = actor.spawn(C(n=0))
    print(c.inc(1) else e -> -1)
    print(c.inc(-1) else e -> -1)
    print(c.get() else e -> -2)
    actor.send(c).add(5) else e -> print(\"undelivered\")
    print(Stopped(why=\"mine\").why)
";

const OWN_STOPPED_UNNAMED_OUT: &str = "1\n-1\n-2\nundelivered\nmine\n";

/// #4145: a call through `Remote` fails with std.cluster's transport failures beside a module's
/// own of those names.
const OWN_TRANSPORT: &str = "class Unreachable:
    why: str

class Rejected:
    why: str

class SchemaMismatch:
    why: str

class Counter:
    n: int

def bump(var self: Counter, by: int) -> int:
    self.n += by
    return self.n

@remote
def make(start: int) -> Counter:
    return Counter(n=start)

pub def main() -> None uses io, cluster:
    with cluster = sim(2, 7):
        ns = cluster.nodes()
        a = cluster.spawn(ChildSpec(make, (10,)), placement=On(ns[1]))
        io.print(f\"{a.bump(5) else e -> -1}\")
    io.print(Unreachable(why=\"u\").why + Rejected(why=\"r\").why + SchemaMismatch(why=\"s\").why)
";

const OWN_TRANSPORT_OUT: &str = "15\nurs\n";

fn run(name: &str, flags: &[&str], src: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("yan-std-shadow-{name}-{}", flags.join("")));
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

/// [`BOTH_FULL`] with a module's own `Full`, so the channel's is written `chan.Full`.
fn both_full_own() -> String {
    let src = BOTH_FULL.replace("fail Full[int]", "fail chan.Full[int]");
    format!("class Full:\n    why: str\n\n{src}    print(Full(why=\"mine\").why)\n")
}

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn a_module_shadowing_chrs_error_types_runs_alike_on_every_engine() {
    for (name, src, want) in [
        ("error", OWN_ERROR, OWN_ERROR_OUT),
        ("reason", OWN_REASON, OWN_REASON_OUT),
        ("round", OWN_ROUND, OWN_ROUND_OUT),
        ("cancelled", OWN_CANCELLED, OWN_CANCELLED_OUT),
        ("level", OWN_LEVEL, OWN_LEVEL_OUT),
        ("level-record", OWN_LEVEL_RECORD, OWN_LEVEL_RECORD_OUT),
        ("rand", OWN_RAND_STATE, OWN_RAND_STATE_OUT),
        ("regex", OWN_REGEX, OWN_REGEX_OUT),
        ("stopped", OWN_STOPPED, OWN_STOPPED_OUT),
        ("cancelled-par", OWN_CANCELLED_PAR, OWN_CANCELLED_PAR_OUT),
        ("shield-timeout", OWN_SHIELD_TIMEOUT, OWN_SHIELD_TIMEOUT_OUT),
        ("full", OWN_FULL, OWN_FULL_OUT),
        ("both-full", BOTH_FULL, BOTH_FULL_OUT),
        (
            "both-full-own",
            both_full_own().as_str(),
            &*format!("{BOTH_FULL_OUT}mine\n"),
        ),
        (
            "stopped-unnamed",
            OWN_STOPPED_UNNAMED,
            OWN_STOPPED_UNNAMED_OUT,
        ),
        ("transport", OWN_TRANSPORT, OWN_TRANSPORT_OUT),
    ] {
        for flags in [
            &["--backend", "interp"][..],
            &["--backend", "machine"],
            &["--backend", "cranelift"],
            &["--ub"],
        ] {
            let out = run(name, flags, src);
            assert!(
                out.status.success(),
                "{name} {flags:?}: {}{}",
                text(&out.stdout),
                text(&out.stderr)
            );
            assert_eq!(text(&out.stdout), want, "{name} {flags:?}");
            if name.starts_with("level") {
                let log = text(&out.stderr);
                for line in ["level=info msg=hello n=1", "level=warn msg=careful"] {
                    assert!(log.contains(line), "{flags:?}: {log}");
                }
            }
        }
    }
}

/// Item 6, on every engine.
#[test]
fn a_derived_from_of_a_std_copy_converts_its_failure() {
    for flags in [
        &["--backend", "interp"][..],
        &["--backend", "cranelift"],
        &["--ub"],
    ] {
        let out = run("from", flags, OWN_FROM);
        assert!(
            out.status.success(),
            "{flags:?}: {}{}",
            text(&out.stdout),
            text(&out.stderr)
        );
        assert_eq!(text(&out.stdout), OWN_FROM_OUT, "{flags:?}");
    }
}

/// The default rounding of `math`'s functions beside a module's own `Round` (item 12), and
/// std.actor's `Full` named in a `fail` type with and without one of the module's (#4166 item 3).
#[test]
fn std_names_written_beside_a_modules_own_run_alike_on_every_engine() {
    let round = "type Round = NearestEven() | Far()

def main() uses io:
    io.print(f\"{math.exp(0.0)} {math.pow(2.0, 3.0)} {math.hypot(3.0, 4.0)}\")
    io.print(f\"{math.pown(3.0, 2)} {math.remainder(5.0, 3.0)} {NearestEven()}\")
";
    let full = "def f(n: int) -> int fail actor.Full:
    return n

def main() uses io:
    io.print(f\"{f(1) else 5}\")
";
    let own_full = format!("type Full = Full(n: int)\n\n{full}    io.print(f\"{{Full(3)}}\")\n");
    for (name, src, want) in [
        ("round", round, "1.0 8.0 5.0\n9.0 -1.0 NearestEven()\n"),
        ("full", full, "1\n"),
        ("own-full", &own_full, "1\nFull(n=3)\n"),
    ] {
        for flags in [
            &["--backend", "interp"][..],
            &["--backend", "machine"],
            &["--backend", "cranelift"],
            &["--ub"],
        ] {
            let out = run(name, flags, src);
            assert_eq!(
                (&*text(&out.stdout), &*text(&out.stderr)),
                (want, ""),
                "{name} {flags:?}"
            );
        }
    }
}

/// Item 13: what raise writes for std's level beside a module's own is a program that runs the same.
#[test]
fn std_levels_raise_to_what_elaborates_again() {
    for (name, src, want) in [
        ("raised-level", OWN_LEVEL, OWN_LEVEL_OUT),
        ("raised-record", OWN_LEVEL_RECORD, OWN_LEVEL_RECORD_OUT),
    ] {
        let dir = std::env::temp_dir().join(format!("yan-std-shadow-{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        let view = |from: &str, text_in: &str, to: &str| {
            let file = dir.join(from);
            std::fs::write(&file, text_in).unwrap();
            let out = Command::new(common::yan())
                .args(["view", "--as", to])
                .arg(&file)
                .output()
                .unwrap();
            assert!(out.status.success(), "{name}: {}", text(&out.stderr));
            text(&out.stdout)
        };
        let raised = view("m.yir", &view("m.yag", src, "yir"), "yag");
        let out = run(name, &["--backend", "interp"], &raised);
        assert_eq!(text(&out.stdout), want, "{raised}{}", text(&out.stderr));
    }
}

/// Item 8: W818 and the W855 blocking check see std's `Cancelled` beside a module's own.
#[test]
fn cancelled_lints_see_std_cancelled_beside_a_modules_own() {
    let check = |name: &str, src: &str| {
        let dir = std::env::temp_dir().join(format!("yan-std-shadow-check-{name}"));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("m.yag");
        std::fs::write(&file, src).unwrap();
        let out = Command::new(common::yan())
            .arg("check")
            .arg(&file)
            .output()
            .unwrap();
        text(&out.stdout) + &text(&out.stderr)
    };
    let discard = "class Cancelled:
    why: str

def nap() -> None uses time:
    time.sleep(10 * ms) else return
";
    assert!(check("w818", discard).contains("W818"));
    let shield = "class Cancelled:
    why: str

def hold() -> int fail error.Cancelled | Timeout | ShieldTimeout uses time, shield:
    with shield(1 * s):
        time.sleep(1 * ms)?
        return 1
";
    let out = check("w855", shield);
    assert!(!out.contains("W855"), "{out}");
}
