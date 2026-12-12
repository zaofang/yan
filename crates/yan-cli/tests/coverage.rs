//! `yan test --coverage` from the command line (R303): the tests run under the interpreter's
//! exact coverage sink, the line ends with the package totals, and `.yan/coverage/` holds the
//! LCOV and JSON reports, whose counts match a hand count.

mod common;

use std::path::{Path, PathBuf};
use std::process::Command;

const CLAMP: &str = "def clamp(x: int, hi: int) -> int:
    pre hi >= 0
    post out <= hi
    ex clamp(5, 3) == 3
    ex clamp(1, 3) == 1
    if x > hi:
        return hi
    return x

def sign(n: int) -> int:
    if n < 0:
        return -1
    elif n == 0:
        return 0
    return 1

def unused() -> int:
    return 7

def test_sign():
    assert sign(5) == 1
    assert sign(0) == 0
";

fn package(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("yan-cov-cli-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (path, text) in files {
        let p = dir.join(path);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::write(p, text).unwrap();
    }
    dir
}

fn yan(dir: &Path, args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code(), text(out.stdout), text(out.stderr))
}

fn report(dir: &Path) -> (String, serde_json::Value) {
    let lcov = std::fs::read_to_string(dir.join(".yan/coverage/lcov.info")).unwrap();
    let json = std::fs::read_to_string(dir.join(".yan/coverage/coverage.json")).unwrap();
    (lcov, serde_json::from_str(&json).unwrap())
}

#[test]
fn coverage_counts_lines_branches_and_clauses_as_counted_by_hand() {
    let dir = package("hand", &[("src/m.yag", CLAMP)]);
    // A cached pass is not a run: coverage runs every test again.
    let (code, _, err) = yan(&dir, &["test"]);
    assert_eq!(code, Some(0), "{err}");
    let (code, out, err) = yan(&dir, &["test", "--coverage"]);
    assert_eq!(code, Some(0), "{err}");
    assert_eq!(
        out,
        "coverage: lines 14 of 16, functions 3 of 4, regions 13 of 15, branches 5 of 6, \
         clauses 4 of 4 | lcov: .yan/coverage/lcov.info | json: .yan/coverage/coverage.json\n\
         3 of 3 tests passed\n"
    );
    let (lcov, json) = report(&dir);
    // `clamp` runs for its two `ex` lines, (5, 3) over the bound and (1, 3) under it; `sign` for
    // 5 and 0, so `n < 0` never holds and `return -1` never runs; `unused` never runs. A
    // clause's line runs once per evaluation, and `ex` functions are not lines of the file.
    assert_eq!(
        lcov,
        "TN:\nSF:src/m.yag\n\
         FN:1,m.clamp\nFN:10,m.sign\nFN:17,m.unused\nFN:20,m.test_sign\n\
         FNDA:2,m.clamp\nFNDA:2,m.sign\nFNDA:0,m.unused\nFNDA:1,m.test_sign\n\
         FNF:4\nFNH:3\n\
         BRDA:6,0,0,1\nBRDA:6,0,1,1\n\
         BRDA:11,0,0,0\nBRDA:11,0,1,2\n\
         BRDA:13,0,0,1\nBRDA:13,0,1,1\n\
         BRF:6\nBRH:5\n\
         DA:1,2\nDA:2,2\nDA:3,2\nDA:4,1\nDA:5,1\nDA:6,2\nDA:7,1\nDA:8,1\n\
         DA:11,2\nDA:12,0\nDA:13,2\nDA:14,1\nDA:15,1\nDA:18,0\nDA:21,1\nDA:22,1\n\
         LF:16\nLH:14\nend_of_record\n"
    );
    let items = &json["files"][0]["items"];
    let clamp = &items[0];
    assert_eq!(clamp["item"], "m.clamp");
    assert_eq!(clamp["calls"], 2);
    assert_eq!(
        clamp["clauses"],
        serde_json::json!([
            {"kind": "pre", "index": 1, "clause": 0, "line": 2, "evaluated": 2, "held": 2},
            {"kind": "post", "index": 1, "clause": 1, "line": 3, "evaluated": 2, "held": 2},
            {"kind": "ex", "index": 1, "line": 4, "evaluated": 1},
            {"kind": "ex", "index": 2, "line": 5, "evaluated": 1},
        ])
    );
    assert_eq!(
        clamp["branches"]["list"],
        serde_json::json!([{"span": [6, 8, 6, 9], "ran": 2, "true": 1, "false": 1}])
    );
    let sign = &items[1];
    assert_eq!(
        (&sign["regions"]["covered"], &sign["regions"]["total"]),
        (&serde_json::json!(4), &serde_json::json!(5))
    );
    assert_eq!(items[2]["calls"], 0);
    assert_eq!(
        json["totals"]["branches"],
        serde_json::json!({"covered": 5, "total": 6})
    );
    // `--only` covers what the selected tests run; every module's code is still reported.
    let (code, out, _) = yan(&dir, &["test", "--coverage", "--only", "m.test_sign"]);
    assert_eq!(code, Some(0));
    assert!(
        out.starts_with("coverage: lines 6 of 16, functions 2 of 4,"),
        "{out}"
    );
    // `--format json` ends with the coverage record.
    let (_, out, _) = yan(&dir, &["test", "--coverage", "--format", "json"]);
    let records: serde_json::Value = serde_json::from_str(&out).unwrap();
    let last = records.as_array().unwrap().last().unwrap();
    assert_eq!(last["kind"], "coverage");
    assert_eq!(last["lcov"], ".yan/coverage/lcov.info");
    assert_eq!(
        last["totals"]["lines"],
        serde_json::json!({"covered": 14, "total": 16})
    );
}

#[test]
fn code_pulled_into_another_module_counts_in_its_own_file() {
    let dir = package(
        "pulled",
        &[
            (
                "package.yag",
                "package: Package = Package(\n    name=\"@demo/cov\",\n    version=\"0.1.0\",\n    \
                 yan=\"1.x\",\n    platform=\"cli\",\n    capabilities=[\"io\"],\n    \
                 edition=\"next\",\n)\n",
            ),
            (
                "src/a.yag",
                "pub def double(n: int) -> int:\n    if n > 100:\n        return 0\n    \
                 return n * 2\n\ndef untested() -> int:\n    return 1\n",
            ),
            ("src/b.yag", "def test_b():\n    assert a.double(2) == 4\n"),
        ],
    );
    let (code, _, err) = yan(&dir, &["test", "--coverage"]);
    assert_eq!(code, Some(0), "{err}");
    let (lcov, _) = report(&dir);
    assert!(
        lcov.starts_with(
            "TN:\nSF:src/a.yag\nFN:1,a.double\nFN:6,a.untested\nFNDA:1,a.double\n\
             FNDA:0,a.untested\nFNF:2\nFNH:1\nBRDA:2,0,0,0\nBRDA:2,0,1,1\nBRF:2\nBRH:1\n\
             DA:2,1\nDA:3,0\nDA:4,1\nDA:7,0\nLF:4\nLH:2\nend_of_record\n"
        ),
        "{lcov}"
    );
    // std code the tests reach is not the package's.
    assert_eq!(lcov.matches("SF:").count(), 2, "{lcov}");
}

/// A ghost `pre` has no check, so which written `pre` a Core `requires` checks is unknown: the
/// check is still counted, as a `requires` row of its own.
#[test]
fn a_check_beside_a_ghost_pre_is_still_counted() {
    let src = "def size(xs: list[int], ghost bound: int) -> int:
    pre len(xs) <= bound
    pre len(xs) >= 0
    return len(xs)

def test_size():
    assert size([1, 2], 5) == 2
";
    let dir = package("ghost", &[("src/m.yag", src)]);
    let (code, out, err) = yan(&dir, &["test", "--coverage"]);
    assert_eq!(code, Some(0), "{err}");
    assert!(out.contains("clauses 1 of 1"), "{out}");
    let (_, json) = report(&dir);
    assert_eq!(
        json["files"][0]["items"][0]["clauses"],
        serde_json::json!([
            {"kind": "pre", "index": 1, "line": 2, "evaluated": null},
            {"kind": "pre", "index": 2, "line": 3, "evaluated": null},
            {"kind": "requires", "index": 1, "clause": 0, "evaluated": 1, "held": 1},
        ])
    );
}

#[test]
fn coverage_with_fuzz_or_ub_is_refused() {
    let dir = package("refused", &[("m.yag", CLAMP)]);
    for with in ["--ub", "--fuzz"] {
        let mut args = vec!["test", "--coverage", with];
        if with == "--fuzz" {
            args.push("all");
        }
        let (code, _, err) = yan(&dir, &args);
        assert_eq!(code, Some(2), "{err}");
        assert!(
            err.contains(&format!("not supported yet: `yan test --coverage {with}`")),
            "{err}"
        );
    }
    assert!(!dir.join(".yan/coverage").exists());
}
