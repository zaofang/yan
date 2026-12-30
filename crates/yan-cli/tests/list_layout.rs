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
