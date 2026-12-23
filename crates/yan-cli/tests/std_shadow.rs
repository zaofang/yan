//! A std signature resolves its type names in std (17.2, #4110): a module that declares its own
//! `EncodingError`, or its own `EncodingReason`, and calls `chr` gets `chr`'s std error, with
//! the same output on the interpreter, the machine, native code and `--ub`.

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

fn text(b: &[u8]) -> String {
    String::from_utf8_lossy(b).into_owned()
}

#[test]
fn a_module_shadowing_chrs_error_types_runs_alike_on_every_engine() {
    for (name, src, want) in [
        ("error", OWN_ERROR, OWN_ERROR_OUT),
        ("reason", OWN_REASON, OWN_REASON_OUT),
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
        }
    }
}
