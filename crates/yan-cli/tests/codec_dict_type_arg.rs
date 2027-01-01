//! The type `dict[str, int]`, written as in an annotation, is the type argument of a codec call
//! (13.2 `postfix`, #2830): the program runs alike on the interpreter and Cranelift, `yan fmt`
//! keeps it, and `yan view --as yag` prints it back as written.

mod common;

use std::process::Command;

const PROGRAM: &str = "pub def main() uses io:
    d = json.parse[dict[str, int]](\"{\\\"k\\\":1}\") else err -> {}
    io.print(f\"{len(d)}\")
";

#[test]
fn a_dict_type_argument_runs_and_prints_back_as_written() {
    let dir = common::TempDir::new("yan-codec-dict");
    let file = dir.join("m.yag");
    std::fs::write(&file, PROGRAM).unwrap();
    let run = |args: &[&str]| {
        Command::new(common::yan())
            .args(args)
            .arg(&file)
            .output()
            .unwrap()
    };
    for backend in ["interp", "cranelift"] {
        let o = run(&["run", "--backend", backend]);
        let err = String::from_utf8_lossy(&o.stderr);
        assert!(o.status.success(), "{backend}: {err}");
        assert_eq!(
            String::from_utf8_lossy(&o.stdout),
            "1\n",
            "{backend}: {err}"
        );
    }
    let view = run(&["view", "--strict", "--as", "yag"]);
    let err = String::from_utf8_lossy(&view.stderr);
    assert!(view.status.success(), "{err}");
    assert_eq!(String::from_utf8_lossy(&view.stdout), PROGRAM, "{err}");
    let fmt = run(&["fmt", "--check"]);
    assert!(fmt.status.success(), "{fmt:?}");
}

/// A dict is an object at a `str` key and an array of pairs at any other, and a value of another
/// kind is an error that names the one it is read as (R875, #5086).
#[test]
fn an_error_names_the_kind_that_the_key_type_gives_a_dict() {
    let dir = common::TempDir::new("yan-codec-dict-kind");
    let file = dir.join("m.yag");
    let src = "def ids(t: str) -> str fail JsonError:
    return f\"{json.parse[dict[int, int]](t)?}\"

def words(t: str) -> str fail JsonError:
    return f\"{json.parse[dict[str, int]](t)?}\"

pub def main() uses io:
    io.print(ids(\"{}\") else e -> f\"{e}\")
    io.print(words(\"[]\") else e -> f\"{e}\")
";
    std::fs::write(&file, src).unwrap();
    for backend in ["interp", "cranelift"] {
        let o = (Command::new(common::yan()).args(["run", "--backend", backend]))
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(
            String::from_utf8_lossy(&o.stdout),
            "line 1, col 1: $: expected array, found object\n\
             line 1, col 1: $: expected object, found array\n",
            "{backend}: {o:?}"
        );
    }
}
