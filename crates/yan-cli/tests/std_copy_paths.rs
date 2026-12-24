//! A std copy's path in hand-written Yan Core (17.2, R1498, R1500, #4200): the Yan Core parser
//! reads `std.encoding.EncodingError` as the one segment elaboration writes, so a `.yir` that
//! holds std's `EncodingError` and `Round` beside the module's own runs alike on every engine,
//! and `yan view` raises the module's own types and round-trips both ways byte for byte.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

/// Hand-written Yan Core: copies in a type, a declaration, a constructor and a pattern.
const BY_HAND: &str = r#"module by_hand

pub record std.encoding.EncodingError { pub at: i64, pub reason: EncodingReason }

pub sum EncodingReason { Utf8, Hex, Base64, Scalar }

pub sum std.math.Round { NearestEven, Up, Down, TowardZero }

sum Round { NearestEven, Up }

record EncodingError { note: Str }

fn pick(let r: Round) -> i64 {
    match r {
        NearestEven => {
            ret 0
        }
        Up => {
            ret 1
        }
    }
}

fn side(let r: std.math.Round) -> i64 {
    match r {
        NearestEven => {
            ret 0
        }
        Up => {
            ret 1
        }
        Down => {
            ret 2
        }
        TowardZero => {
            ret 3
        }
    }
}

fn at_of(let e: std.encoding.EncodingError) -> i64 {
    match e {
        std.encoding.EncodingError { at: a, reason: _ } => {
            ret a
        }
    }
}

fn text(let n: i64) -> Str fail std.encoding.EncodingError {
    let c: char = std.prelude.chr(let n)?
    let s: Str = std.fmt.show[char](let c)
    ret s
}

fn main(cap io: Io) -> Unit {
    let own: EncodingError = EncodingError { note: "x" }
    let s1: Str = std.fmt.show[EncodingError](let own)
    std.io.print(cap io, let s1)
    let r1: Result[Str, std.encoding.EncodingError] = try text(let 66)
    match r1 {
        Ok { value: v } => {
            std.io.print(cap io, let v)
        }
        Err { error: e } => {
            let s2: Str = std.fmt.show[std.encoding.EncodingError](let e)
            std.io.print(cap io, let s2)
        }
    }
    let r2: Result[Str, std.encoding.EncodingError] = try text(let 55296)
    match r2 {
        Ok { value: v } => {
            std.io.print(cap io, let v)
        }
        Err { error: e } => {
            let s3: Str = std.fmt.show[std.encoding.EncodingError](let e)
            let s4: Str = std.text.concat(let s3, let " ")
            let n: i64 = at_of(let e)
            let s5: Str = std.fmt.show[i64](let n)
            let s6: Str = std.text.concat(let s4, let s5)
            std.io.print(cap io, let s6)
        }
    }
    let even: std.math.Round = std.math.Round.NearestEven {}
    let f: f64 = std.math.floor_div(let 7.0, let 2.0, let even)
    let s7: Str = std.fmt.show[f64](let f)
    let mine: i64 = pick(let Up)
    let s8: Str = std.fmt.show[i64](let mine)
    let up: std.math.Round = std.math.Round.Up {}
    let u: i64 = side(let up)
    let s9: Str = std.fmt.show[i64](let u)
    let down: std.math.Round = std.math.Round.Down {}
    let w: i64 = side(let down)
    let s10: Str = std.fmt.show[i64](let w)
    let t1: Str = std.text.concat(let s7, let " ")
    let t2: Str = std.text.concat(let t1, let s8)
    let t3: Str = std.text.concat(let t2, let " ")
    let t4: Str = std.text.concat(let t3, let s9)
    let t5: Str = std.text.concat(let t4, let " ")
    let t6: Str = std.text.concat(let t5, let s10)
    std.io.print(cap io, let t6)
    let built: std.encoding.EncodingError = std.encoding.EncodingError { at: 9, reason: Hex }
    let s11: Str = std.fmt.show[std.encoding.EncodingError](let built)
    let s12: Str = std.text.concat(let s11, let " ")
    let k: i64 = at_of(let built)
    let s13: Str = std.fmt.show[i64](let k)
    let s14: Str = std.text.concat(let s12, let s13)
    std.io.print(cap io, let s14)
    ret ()
}
"#;

const BY_HAND_OUT: &str =
    "EncodingError(note='x')\nB\ninvalid scalar value at 0 0\n3.0 1 1 2\ninvalid hex at 9 9\n";

/// A module that holds std's `EncodingError` only as its copy, which native layout refused as a
/// compound type while the parser split its path.
const ALONE: &str = r#"module only_copy

pub record std.encoding.EncodingError { pub at: i64, pub reason: EncodingReason }

pub sum EncodingReason { Utf8, Hex, Base64, Scalar }

fn main(cap io: Io) -> Unit {
    let e: std.encoding.EncodingError = std.encoding.EncodingError { at: 9, reason: Hex }
    let s: Str = std.fmt.show[std.encoding.EncodingError](let e)
    std.io.print(cap io, let s)
    ret ()
}
"#;

/// The Yan Core elaboration writes for [`YAG`].
const ELABORATED: &str = r#"module m

pub record OsStr { pub bytes: Bytes }

pub record std.encoding.EncodingError { pub at: i64, pub reason: EncodingReason }

pub sum EncodingReason { Utf8, Hex, Base64, Scalar }

pub sum FpClass { SignalingNan, QuietNan, NegativeInfinity, NegativeNormal, NegativeSubnormal, NegativeZero, PositiveZero, PositiveSubnormal, PositiveNormal, PositiveInfinity }

pub sum std.math.Round { NearestEven, Up, Down, TowardZero }

sum Round { NearestEven, Up }

record EncodingError { note: Str }

fn pick(let r: Round) -> i64 {
    match r {
        NearestEven => {
            ret 0
        }
        Up => {
            ret 1
        }
    }
}

fn side(let r: std.math.Round) -> i64 {
    match r {
        NearestEven => {
            ret 0
        }
        Up => {
            ret 1
        }
        Down => {
            ret 2
        }
        TowardZero => {
            ret 3
        }
    }
}

fn text(let n: i64) -> Str fail std.encoding.EncodingError {
    let c: char = std.prelude.chr(let n)?
    let _t1: Str = std.fmt.show[char](let c)
    ret _t1
}

fn main(cap io: Io) -> Unit {
    let _t1: EncodingError = EncodingError { note: "x" }
    let _t2: Str = std.fmt.show[EncodingError](let _t1)
    std.io.print(cap io, let _t2)
    let _t3: Result[Str, std.encoding.EncodingError] = try text(let 66)
    jp _k4(sink _v5: Str) {
        std.io.print(cap io, let _v5)
        let _t8: Result[Str, std.encoding.EncodingError] = try text(let 55296)
        jp _k9(sink _v10: Str) {
            std.io.print(cap io, let _v10)
            let _t17: std.math.Round = std.math.Round.NearestEven {}
            let _t18: f64 = std.math.floor_div(let 7.0, let 2.0, let _t17)
            let _t19: Str = std.fmt.show[f64](let _t18)
            let _t20: Str = std.text.concat(let _t19, let " ")
            let _t21: i64 = pick(let Up)
            let _t22: Str = std.fmt.show[i64](let _t21)
            let _t23: Str = std.text.concat(let _t20, let _t22)
            let _t24: Str = std.text.concat(let _t23, let " ")
            let _t25: std.math.Round = std.math.Round.Up {}
            let _t26: i64 = side(let _t25)
            let _t27: Str = std.fmt.show[i64](let _t26)
            let _t28: Str = std.text.concat(let _t24, let _t27)
            std.io.print(cap io, let _t28)
            ret ()
        }
        match _t8 {
            Ok { value: _o11 } => {
                jump _k9(_o11)
            }
            Err { error: e } => {
                let _t12: Str = std.fmt.show[std.encoding.EncodingError](let e)
                let _t13: Str = std.text.concat(let _t12, let " ")
                let _t14: i64 = e.at
                let _t15: Str = std.fmt.show[i64](let _t14)
                let _t16: Str = std.text.concat(let _t13, let _t15)
                jump _k9(_t16)
            }
        }
    }
    match _t3 {
        Ok { value: _o6 } => {
            jump _k4(_o6)
        }
        Err { error: e } => {
            let _t7: Str = std.fmt.show[std.encoding.EncodingError](let e)
            jump _k4(_t7)
        }
    }
}
"#;

/// The Yan Agent that [`ELABORATED`] raises to, read back from its text.
const YAG: &str = r#"type Round = NearestEven() | Up()

class EncodingError:
    note: str

def pick(r: Round) -> int:
    match r:
        case NearestEven():
            return 0
        case Up():
            return 1

def side(r: math.Round) -> int:
    match r:
        case NearestEven():
            return 0
        case Up():
            return 1
        case Down():
            return 2
        case TowardZero():
            return 3

def text(n: int) -> str fail encoding.EncodingError:
    c = chr(n)?
    return f"{c}"

def main() uses io:
    io.print(f"{EncodingError(note='x')}")
    io.print(text(66) else e -> f"{e}")
    io.print(text(55296) else e -> f"{e} {e.at}")
    io.print(f"{math.floor_div(7.0, 2.0)} {pick(Up())} {side(math.Up())}")
"#;

fn write(name: &str, file: &str, src: &str) -> PathBuf {
    let dir =
        std::env::temp_dir().join(format!("yan-std-copy-paths-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(file);
    std::fs::write(&path, src).unwrap();
    path
}

fn yan(args: &[&str], file: &Path) -> String {
    let out = Command::new(common::yan())
        .args(args)
        .arg(file)
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(
        out.status.success(),
        "{args:?}: {}{}",
        text(&out.stdout),
        text(&out.stderr)
    );
    text(&out.stdout)
}

#[test]
fn hand_written_std_copies_run_alike_on_every_engine() {
    let file = write("run", "by_hand.yir", BY_HAND);
    let alone = write("alone", "only_copy.yir", ALONE);
    for flags in [
        &["run", "--backend", "interp"][..],
        &["run", "--backend", "machine"],
        &["run", "--backend", "cranelift"],
        &["run", "--ub"],
    ] {
        assert_eq!(yan(flags, &file), BY_HAND_OUT, "{flags:?}");
        assert_eq!(yan(flags, &alone), "invalid hex at 9\n", "{flags:?}");
    }
}

#[test]
fn std_copies_round_trip_through_view() {
    let core = write("yir", "m.yir", ELABORATED);
    assert_eq!(yan(&["view", "--as", "yir"], &core), ELABORATED);
    assert_eq!(yan(&["view", "--as", "yag"], &core), YAG);
    let agent = write("yag", "m.yag", YAG);
    assert_eq!(yan(&["view", "--as", "yir"], &agent), ELABORATED);
    assert_eq!(yan(&["view", "--as", "yag"], &agent), YAG);
    let by_hand = write("by-hand", "by_hand.yir", BY_HAND);
    assert_eq!(yan(&["view", "--as", "yir"], &by_hand), BY_HAND);
}
