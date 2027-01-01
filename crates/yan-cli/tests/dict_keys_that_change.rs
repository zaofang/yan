//! One search of a dict serves the next use of the same key only while nothing can have changed the key (#5174).
//! Every backend would share the mistake, so what the programs print is written down here.

mod common;

use std::process::Command;

fn prints(src: &str, want: &str) {
    let src = format!("{}/../../{src}", env!("CARGO_MANIFEST_DIR"));
    for flags in [&[][..], &["--backend", "cranelift"], &["--ub"]] {
        let out = Command::new(common::yan())
            .arg("run")
            .args(flags)
            .arg(&src)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{flags:?}: {err}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), want, "{flags:?}");
    }
}

#[test]
fn a_pointer_writes_to_a_key() {
    prints(
        "crates/yan-cli/tests/ffi/keys_through_pointers.yn",
        "{1: 1, 9: 1}\n{1: 2, 9: 2}\n",
    );
}

#[test]
fn a_key_changes_or_its_name_is_used_again() {
    prints(
        "examples/difftest/dict_keys_that_change.yn",
        "{'A': 3, 'B': 4} Z\n\
         {b'ABC': 9, b'EF': 1} True\n\
         {b'ab': 1, b'zz': 10, b'bc': 3, b'abcd': 1, b'a': 2} [b'abcd', b'a'] b'abcd'\n\
         {1: 1, 9: 1}\n",
    );
}
