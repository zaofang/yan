//! E200 for a call that names the `abort` handler anywhere but where the manifest does (R1617).

use crate::{Build, check_build};

/// The lines of the E200 findings in `src`.
fn lines(src: &str, freestanding: bool) -> Vec<u32> {
    let (m, parsed) = yan_core::parse("m.yir", src);
    assert!(parsed.is_empty(), "{parsed:?}");
    let build = Build {
        freestanding,
        ..Default::default()
    };
    (check_build("m.yir", src, &m.unwrap(), build, &[]).iter())
        .filter(|d| d.code == "E200")
        .map(|d| d.span.line)
        .collect()
}

const STOP: &str =
    "module m\n\nfn stop(let kind: Str, let message: Str) -> Unit {\n    ret ()\n}\n\n";
const CALL: &str = "    std.panic.handled_by(let stop)\n";

#[test]
fn main_starts_with_the_call_on_a_freestanding_platform_alone() {
    let first = format!("{STOP}fn main() -> Unit {{\n{CALL}    ret ()\n}}\n");
    assert_eq!(lines(&first, true), [0u32; 0]);
    assert_eq!(lines(&first, false), [8]);
    let second = format!("{STOP}fn main() -> Unit {{\n{CALL}{CALL}    ret ()\n}}\n");
    assert_eq!(lines(&second, true), [9]);
    let other = format!(
        "{STOP}fn arm() -> Unit {{\n{CALL}    ret ()\n}}\n\nfn main() -> Unit {{\n    arm()\n    ret ()\n}}\n"
    );
    assert_eq!(lines(&other, true), [8]);
}

#[test]
fn a_handler_captures_nothing() {
    let main = |captures: &str| {
        format!(
            "{STOP}fn main() -> Unit {{\n    var t: i64 = 1\n    let h: Fn(let Str, let Str) -> Unit = fn [{captures}](let k: Str, let m: Str) -> Unit {{\n        ret ()\n    }}\n    std.panic.handled_by(let h)\n    ret ()\n}}\n"
        )
    };
    assert_eq!(lines(&main("inout t"), true), [12]);
    let plain = main("").replace("    var t: i64 = 1\n", "");
    assert_eq!(lines(&plain, true), [0u32; 0]);
}
