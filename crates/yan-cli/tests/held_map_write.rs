//! A write into a map held in a field or an element lends the map (R457, #4729), as
//! `r.items.append(x)` lends a list. A copy of the map per insertion made filling a table of n
//! keys take n squared steps.

mod common;

use std::process::Command;

const SRC: &str = "\
type Table = { ids: Map[str, int], rows: List[Map[str, int]] }

pub main() uses io =
  var t = Table(ids: {\"a\": 1}, rows: [{\"b\": 2}])
  t.ids[\"c\"] = 3
  t.ids[\"a\"] = t.ids[\"c\"] + 4
  t.rows[0][\"d\"] = 5
  io.print(t.ids)
  io.print(t.rows)
";

#[test]
fn a_write_into_a_held_map_copies_no_map() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("t.yn"), SRC).unwrap();
    let yan = |args: &[&str]| {
        let out = Command::new(common::yan())
            .args(args)
            .current_dir(dir.path())
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let core = yan(&["view", "--as", "yir", "t.yn"]);
    assert!(!core.contains("copy t."), "{core}");
    yan(&["build", "t.yn", "-o", "t"]);
    let native = Command::new(dir.path().join("t")).output().unwrap();
    for out in [
        String::from_utf8(native.stdout).unwrap(),
        yan(&["run", "t.yn"]),
        yan(&["run", "--ub", "t.yn"]),
    ] {
        assert_eq!(out, "{'a': 7, 'c': 3}\n[{'b': 2, 'd': 5}]\n");
    }
}
