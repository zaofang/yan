//! `--ub` judges an access by its pointer's provenance (6.6, 6.7 item 2) and a value by the bytes
//! it is read from (item 6): each program of `provenance/ub/` ends as its `-- ub:` line says.

mod common;

use std::path::Path;
use std::process::Command;

#[test]
fn an_access_ends_as_its_program_says() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/provenance/ub");
    let mut ran = 0;
    for file in std::fs::read_dir(&dir).unwrap() {
        let file = file.unwrap().path();
        let src = std::fs::read_to_string(&file).unwrap();
        let want = src.lines().find_map(|l| l.strip_prefix("-- ub: ")).unwrap();
        let out = Command::new(common::yan())
            .args(["run", "--backend", "machine", "--ub"])
            .arg(&file)
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        match want {
            "none" => assert!(out.status.success(), "{}: {err}", file.display()),
            n => assert!(
                err.contains(&format!("ub({n})")),
                "{}: {err}",
                file.display()
            ),
        }
        ran += 1;
    }
    assert_eq!(ran, 7);
}
