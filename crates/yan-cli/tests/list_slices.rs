//! A slice prints back as written (law 1 of 16.5, #2835). Elaboration lowers `xs[a:b:c]` on a
//! `list` to `std.list.slice_clamped`, and `v[a:b]` on a `View` or a `MutView` to
//! `std.slices.slice_clamped` or `std.mut_slices.slice_clamped`; raise printed the call, so
//! `xs[1:]` came back as `xs.slice_clamped(1, None, None)`. The slice is now the default printing
//! and the `Method` mark keeps a written `xs.slice_clamped(..)`, which has the same tree. A
//! lenient `v[a:b]` by `int` ends on a `StrView` (N50) prints back as written too.

mod common;

use std::path::Path;
use std::process::Command;

/// Every slice form on a list, and the call written as a method.
const CANONICAL: &str = r#"def main() uses io:
    xs = [1, 2, 3, 4, 5]
    k = 2
    m = -k
    a = xs[1:]
    b = xs[:2]
    c = xs[1:3]
    d = xs[::2]
    e = xs[-2:]
    f = xs[:-1]
    g = xs[::-1]
    h = xs[k:m]
    i = xs[1:4:2]
    j = xs.slice_clamped(1, None, None)
    n = xs.slice_clamped(None, None, -2)
    io.print(f"{a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {n} {xs[3:]}")
"#;

const OUT: &str = "[2, 3, 4, 5] [1, 2] [2, 3] [1, 3, 5] [4, 5] [1, 2, 3, 4] [5, 4, 3, 2, 1] [3] [2, 4] [2, 3, 4, 5] [5, 3, 1] [4, 5]\n";

/// Slices of a `View` and a `MutView`, with a written `v.slice_clamped(..)`.
const VIEWS: &str = r#"def total(v: View[int]) -> int:
    t = 0
    for y in v:
        t += y
    return t

def tail(v: View[int]) -> View[int] from v:
    return v[1:]

def head(v: View[int], k: int) -> View[int] from v:
    return v.slice_clamped(None, k)

def fill(m: MutView[int], x: int) -> None:
    for i in range(len(m)):
        m[i] = x

def halves(m: MutView[int]) -> None:
    n = len(m) // 2
    fill(m[:n], 1)
    fill(m[n:], 2)

pub def main() uses io:
    xs = [1, 2, 3, 4]
    w: View[int] = xs
    print(f"{total(tail(w))} {total(head(w, 2))} {total(w[1:3])}")
    halves(&xs)
    print(xs)
"#;

/// `v[a:b]` by `int` ends on a `StrView`, read leniently (N50).
const STR_VIEW: &str = r#"pub def main() uses io:
    s = "héllo"
    v: StrView = s
    io.print(f"[{v[2:]}] [{v[:2]}] [{v[-3:4]}]")
"#;

fn yan_in(dir: &Path, args: &[&str]) -> (bool, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.success(), text(out.stdout), text(out.stderr))
}

fn ok_in(dir: &Path, args: &[&str]) -> String {
    let (ok, out, err) = yan_in(dir, args);
    assert!(ok, "{args:?}: {err}");
    out
}

#[test]
fn list_slices_raise_back_to_what_was_written_and_elaborate_to_the_same_core() {
    let dir = common::TempDir::new("yan-list-slices-raise");
    std::fs::write(dir.join("m.yag"), CANONICAL).unwrap();
    assert_eq!(
        ok_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]),
        CANONICAL
    );
    // Without marks a slice prints as a slice, which has the written call's tree.
    let bare = ok_in(&dir, &["view", "--as", "yag", "--bare", "m.yag"]);
    assert!(bare.contains("    j = xs[1:]\n"), "{bare}");
    std::fs::write(dir.join("bare.yag"), &bare).unwrap();
    let hashes = |f: &str| {
        ok_in(&dir, &["hash", f])
            .lines()
            .map(|l| l.split('\t').take(2).collect::<Vec<_>>().join("\t"))
            .collect::<Vec<_>>()
    };
    assert_eq!(hashes("m.yag"), hashes("bare.yag"), "{bare}");
    // From Yan Core alone.
    let core = ok_in(&dir, &["view", "--as", "yir", "m.yag"]);
    std::fs::write(dir.join("c.yir"), &core).unwrap();
    let raised = ok_in(&dir, &["view", "--as", "yag", "c.yir"]);
    assert!(raised.contains("xs[::-1]"), "{raised}");
    std::fs::write(dir.join("r.yag"), &raised).unwrap();
    let again = ok_in(&dir, &["view", "--as", "yir", "r.yag"]);
    let body = |t: &str| t.lines().skip(1).collect::<Vec<_>>().join("\n");
    assert_eq!(body(&again), body(&core), "{raised}");
}

#[test]
fn list_slices_run_alike_on_the_interpreter_and_native_code() {
    let dir = common::TempDir::new("yan-list-slices-run");
    std::fs::write(dir.join("m.yag"), CANONICAL).unwrap();
    for backend in ["interp", "cranelift"] {
        assert_eq!(
            ok_in(&dir, &["run", "--backend", backend, "m.yag"]),
            OUT,
            "{backend}"
        );
    }
}

#[test]
fn view_slices_print_as_slices_and_a_written_call_as_a_call() {
    let dir = common::TempDir::new("yan-list-slices-views");
    std::fs::write(dir.join("m.yag"), VIEWS).unwrap();
    let raised = ok_in(&dir, &["view", "--as", "yag", "m.yag"]);
    for line in [
        "    return v[1:]\n",
        "    return v.slice_clamped(None, k)\n",
        "    fill(m[:n], 1)\n",
        "    fill(m[n:], 2)\n",
    ] {
        assert!(raised.contains(line), "{line}: {raised}");
    }
    assert!(!raised.contains("slices.slice_clamped"), "{raised}");
    let (_, _, err) = yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]);
    assert!(!err.contains(": Method at"), "{err}");
    for backend in ["interp", "cranelift"] {
        assert_eq!(
            ok_in(&dir, &["run", "--backend", backend, "m.yag"]),
            "9 3 5\n[1, 1, 2, 2]\n",
            "{backend}"
        );
    }
}

#[test]
fn a_lenient_str_view_slice_prints_back_as_written() {
    let dir = common::TempDir::new("yan-list-slices-str-view");
    std::fs::write(dir.join("m.yag"), STR_VIEW).unwrap();
    let raised = ok_in(&dir, &["view", "--as", "yag", "m.yag"]);
    for slice in ["v[2:]", "v[:2]", "v[-3:4]"] {
        assert!(raised.contains(slice), "{slice}: {raised}");
    }
    assert!(!raised.contains("slice_clamped"), "{raised}");
    let (_, _, err) = yan_in(&dir, &["view", "--as", "yag", "--strict", "m.yag"]);
    assert!(!err.contains("Lenient(\"N50\")"), "{err}");
}
