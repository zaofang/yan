//! Native code builds a list's `iter().map(f)` in full at the call, where the interpreter calls
//! `f` as the loop pulls each item. Until native iterators are lazy (#1091), a closure that may
//! have an effect or panic is E017 there rather than a run in another order (#4647), unless its
//! chain is drained at once; a pure, total closure runs on both with the same output.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const EFFECT: &str = "def show(x: int) -> int uses io:
    io.print(f\"pull {x}\")
    return x

pub def main() uses io:
    xs = [1, 2, 3]
    for x in xs.iter().map(lambda v: show(v)):
        io.print(f\"item {x}\")
";

// `10 // v` panics at the second item, after the interpreter has printed the first.
const PANIC: &str = "pub def main() uses io:
    xs = [1, 0]
    for x in xs.iter().map(lambda v: 10 // v):
        io.print(f\"item {x}\")
";

// The default `+` of `accumulate` overflows at the second item.
const ACCUMULATE: &str = "pub def main() uses io:
    for x in itertools.accumulate([1, 9223372036854775807]):
        io.print(f\"item {x}\")
";

const TOTAL: &str = "pub def main() uses io:
    xs = [1, 2, 3]
    for x in xs.iter().filter(lambda v: v > 1 and v < 9).map(lambda v: (v, v ^ 1)):
        io.print(f\"item {x}\")
    for y in itertools.accumulate(xs, lambda a, b: a ^ b):
        io.print(f\"acc {y}\")
";

// G5's `luhn` shape: each chain is drained by the statement that makes it, with one stage that
// may have an effect or panic, so eager and lazy evaluation run the same calls in order.
const DRAINED: &str = "def show(x: int) -> int uses io:
    io.print(f\"pull {x}\")
    return x

pub def main() uses io:
    xs = [1, 2]
    ys = xs.iter().map(lambda v: show(v)).collect()
    zs = xs.iter().map(lambda v: 10 // v).filter(lambda v: v > 5).collect()
    io.print(f\"{ys} {zs}\")
    ds = \"4a2\".chars().map(lambda c: str(c).parse_int() else -1).collect()
    io.print(f\"{ds} {len(set(xs.iter().map(lambda v: v * 10)))}\")
";

fn write(dir: &Path, name: &str, src: &str) -> PathBuf {
    let file = dir.join(name);
    std::fs::write(&file, src).unwrap();
    file
}

fn run(backend: &str, file: &Path) -> (String, String, Option<i32>) {
    let out = Command::new(common::yan())
        .args(["run", "--backend", backend])
        .arg(file)
        .output()
        .unwrap();
    (
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
        out.status.code(),
    )
}

#[test]
fn a_lazy_adapter_closure_with_an_effect_or_panic_is_refused_natively() {
    let dir = std::env::temp_dir().join(format!("yan-lazy-adapter-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let cases = [
        (
            "effect.yag",
            EFFECT,
            "pull 1\nitem 1\npull 2\nitem 2\npull 3\nitem 3\n",
            "7:14 main: `xs.iter().map`",
            "a closure that may have an effect or panic passed to the lazy `std.iter.ops.map`",
        ),
        (
            "panic.yag",
            PANIC,
            "item 10\n",
            "3:14 main: `xs.iter().map`",
            "a closure that may have an effect or panic passed to the lazy `std.iter.ops.map`",
        ),
        (
            "accumulate.yag",
            ACCUMULATE,
            "item 1\n",
            "2:14 main: `itertools.accumulate`",
            "a default `+` that may panic in the lazy `std.itertools.accumulate`",
        ),
    ];
    for (name, src, interp, at, what) in cases {
        let file = write(&dir, name, src);
        let (stdout, _, _) = run("interp", &file);
        assert_eq!(stdout, interp, "{name}");
        let (stdout, stderr, code) = run("cranelift", &file);
        assert!(stdout.is_empty(), "{name}: {stdout}");
        assert_eq!(code, Some(1), "{name}: {stderr}");
        let want = format!(
            "E017 {}:{at} {what} in native code: not supported by this toolchain yet\n",
            file.display()
        );
        assert_eq!(stderr, want, "{name}");
    }
    for (name, src, want) in [
        (
            "total.yag",
            TOTAL,
            "item (2, 3)\nitem (3, 2)\nacc 1\nacc 3\nacc 0\n",
        ),
        (
            "drained.yag",
            DRAINED,
            "pull 1\npull 2\n[1, 2] [10]\n[4, -1, 2] 2\n",
        ),
    ] {
        let file = write(&dir, name, src);
        for backend in ["interp", "cranelift"] {
            let (stdout, stderr, code) = run(backend, &file);
            assert_eq!(stdout, want, "{name} {backend}: {stderr}");
            assert_eq!(code, Some(0), "{name} {backend}");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}
