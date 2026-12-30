//! Lists, pointers and address-taken locals hold each value at its real size (RFC 0083 L2, #1522):
//! every backend prints what the interpreter does, natively with no block left live.

mod common;

use std::path::Path;
use std::process::Command;

fn agree(program: &str) {
    let file = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/layout")
        .join(program);
    let run = |args: &[&str]| {
        let out = Command::new(common::yan())
            .args(args)
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(out.status.success(), "{args:?}: {err}");
        (String::from_utf8_lossy(&out.stdout).into_owned(), err)
    };
    let (want, _) = run(&["run"]);
    assert_eq!(
        run(&["run", "--backend", "machine", "--ub=deny-leaks"]).0,
        want
    );
    let (got, err) = run(&["run", "--backend", "cranelift", "--report-live"]);
    assert_eq!(got, want);
    assert!(err.contains("live: 0"), "{err}");
}

#[test]
fn lists_of_narrow_and_mixed_elements() {
    agree("lists.yag");
}

#[test]
fn deques_heaps_and_dicts_built_from_lists() {
    agree("collections.yag");
}

#[test]
fn views_slices_and_sorts() {
    agree("views.yag");
}

#[test]
fn json_and_csv() {
    agree("codecs.yag");
}

#[test]
fn pointers_to_elements_and_locals() {
    agree("ffi/pointers.yn");
}

#[test]
fn values_sent_to_another_node() {
    agree("remote.yag");
}

#[test]
fn records_with_a_fixed_layout_lie_as_core_mem_says() {
    agree("ffi/fixed.yn");
}

/// A sum's fixed layout overlays its variants, which compiled code does not do yet (#1523), so no
/// pointer reaches one.
#[test]
fn a_pointer_to_a_sum_with_a_fixed_layout_is_refused() {
    let dir = common::TempDir::new("fixed-sum");
    let file = dir.join("ffi/sum.yn");
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    let src = "@layout(ordered)\ntype S = A(x: u8) | B(y: u32)\n\nmain() uses io =\n  var xs: List[S] = [A(x: 1)]\n  io.print(\"\\(xs.as_ptr() == xs.as_ptr())\")\n";
    std::fs::write(&file, src).unwrap();
    for backend in ["machine", "cranelift"] {
        let out = Command::new(common::yan())
            .args(["run", "--backend", backend])
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{backend}");
        assert!(err.contains("E017") && err.contains("`@layout`"), "{err}");
    }
}

/// Padding is never written, so `--ub` stops a typed read of it (6.9 item 6).
#[test]
fn a_read_of_padding_is_item_6() {
    let dir = common::TempDir::new("padding");
    let file = dir.join("ffi/pad.yn");
    std::fs::create_dir_all(file.parent().unwrap()).unwrap();
    let src = "@layout(ordered)\ntype H = { a: u8, b: u32 }\n\nmain() =\n  var h = H(a: 1, b: 2)\n  let p = Ptr.of(&h).cast[u8]()\n  unsafe  -- safety: inside h\n    assert p.read() == 1\n    assert p.offset(1).read() == 0\n";
    std::fs::write(&file, src).unwrap();
    let out = Command::new(common::yan())
        .args(["run", "--backend", "machine", "--ub"])
        .arg(&file)
        .output()
        .unwrap();
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("ub(6)") && err.contains("never written"),
        "{err}"
    );
}

/// In an `ffi` module `core.mem` also answers for a type of default layout (5.2, D3), with the
/// layout compiled code uses.
#[test]
fn core_mem_tells_the_default_layout_in_an_ffi_module() {
    agree("ffi/default.yn");
}
