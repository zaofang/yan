//! Guard (#2681 item 6): every panic the interpreter, the checked machine, MIR lowering, native
//! code and the runtime raise names a kind of the closed list of 8.3
//! (`yan_rt::panic_kind::KINDS`), a site of `yan_rt::panic_text::SITES`, or one of the kinds
//! RFC 0128 D5 keeps outside the list (`yan_rt::panic_text::OUTSIDE`).
//!
//! It reads the sources of those crates for each spelling that raises a panic with a literal
//! kind or site key. A key computed at run time goes through `yan_rt::panic_text::describe`,
//! which stops on a key outside the lists, so a raise this scan cannot see still fails loud.

use std::path::{Path, PathBuf};

use regex::Regex;
use yan_rt::panic_text::kind_of;

/// The crates whose code raises run-time panics.
const CRATES: &[&str] = &[
    "yan-interp",
    "yan-machine",
    "yan-mir",
    "yan-cg-cranelift",
    "yan-rt",
];

/// The spellings that raise a panic at a literal site key, each with the key as group 1.
const RAISES: &[&str] = &[
    // The interpreter's `panic`, `panic_with`, `panic_fields`; the runtime's `panic`,
    // `panic_with`, `panic_at`.
    r#"\bpanic(?:_with|_fields|_at)?\(\s*"([^"]*)""#,
    // The machine's `Stop::panic`, `Stop::panic_with`, `Stop::panic_fields`.
    r#"Stop::panic(?:_with|_fields)?\(\s*"([^"]*)""#,
    // MIR terminators and the interpreter's `Op::Panic`.
    r#"(?:Term|Op)::Panic\(\s*"([^"]*)""#,
    r#"PanicFields\s*\{\s*kind:\s*"([^"]*)""#,
    // MIR lowering's `check_fields` and `check_clause`, and Cranelift's `guard` and `guard_ops`.
    r#"\b(?:check_fields|check_clause|guard|guard_ops)\([^;]*?,\s*"([^"]*)""#,
    // A literal `panic(kind)` line printed directly.
    r#""panic\(([a-z_.]+)\)"#,
    // A key bound before a raise (`yan_rt_list_at`).
    r#"\blet kind = "([^"]*)";"#,
    // A function that returns the key of its panic (`timeabi`, `bigint`, `actor`, the VM).
    r#"Err\("([a-z_]+(?:\.[a-z_]+)?)"\)"#,
];

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).expect("a crate's sources") {
        let p = e.expect("an entry").path();
        if p.is_dir() {
            sources(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

/// The source with its `#[cfg(test)]` modules and line comments cut, so a test's own panics
/// and prose about kinds are not read as raises.
fn code(text: &str) -> String {
    let body = text.split("#[cfg(test)]").next().unwrap_or("");
    body.lines()
        .map(|l| l.split_once("//").map_or(l, |(code, _)| code))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A raise at a named `&str` constant, the constant's name as group 1.
const RAISES_AT_CONST: &str = r"\bpanic(?:_with|_fields|_at)?\(\s*([A-Z][A-Z0-9_]*)\s*[,)]";

/// Every `(file, key)` the crates raise at. A key named by a constant is the constant's value,
/// read from the crate's own `const NAME: &str = "..."`.
fn raised() -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let pats: Vec<Regex> = RAISES
        .iter()
        .map(|p| Regex::new(p).expect("a pattern"))
        .collect();
    let at_const = Regex::new(RAISES_AT_CONST).expect("a pattern");
    let consts = Regex::new(r#"const ([A-Z][A-Z0-9_]*): &(?:'static )?str = "([^"]*)";"#)
        .expect("a pattern");
    let mut found = Vec::new();
    for c in CRATES {
        let mut files = Vec::new();
        sources(&root.join(c).join("src"), &mut files);
        files.sort();
        let texts: Vec<(String, String)> = files
            .iter()
            .map(|f| {
                let text = code(&std::fs::read_to_string(f).expect("a source file"));
                (
                    f.strip_prefix(&root).unwrap_or(f).display().to_string(),
                    text,
                )
            })
            .collect();
        let named: std::collections::HashMap<String, String> = texts
            .iter()
            .flat_map(|(_, t)| consts.captures_iter(t))
            .map(|m| (m[1].to_owned(), m[2].to_owned()))
            .collect();
        for (name, text) in &texts {
            for p in &pats {
                for m in p.captures_iter(text) {
                    found.push((name.clone(), m[1].to_owned()));
                }
            }
            for m in at_const.captures_iter(text) {
                let key = named
                    .get(&m[1])
                    .cloned()
                    .unwrap_or_else(|| format!("const {}", &m[1]));
                found.push((name.clone(), key));
            }
        }
    }
    found
}

#[test]
fn every_raised_panic_names_a_kind_of_the_list() {
    let found = raised();
    // The scan reads what it should: the common kinds of each backend are there.
    for k in [
        "bounds",
        "overflow",
        "div_zero",
        "contract",
        "unreachable",
        "deadlock",
    ] {
        assert!(found.iter().any(|(_, f)| f == k), "no raise of `{k}` found");
    }
    let bad: Vec<String> = found
        .iter()
        .filter(|(_, k)| kind_of(k).is_none())
        .map(|(f, k)| format!("{f}: `{k}`"))
        .collect();
    assert!(
        bad.is_empty(),
        "panics outside the closed list of 8.3 (add the kind by RFC, or a site to \
         yan_rt::panic_text::SITES):\n{}",
        bad.join("\n")
    );
}

#[test]
fn the_cranelift_guard_kinds_are_sites() {
    let src = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../yan-cg-cranelift/src/lib.rs"),
    )
    .expect("the Cranelift backend");
    let list = src
        .split("const PANIC_KINDS")
        .nth(1)
        .and_then(|s| s.split("];").next())
        .expect("PANIC_KINDS");
    let keys: Vec<&str> = list.split('"').skip(1).step_by(2).collect();
    assert!(!keys.is_empty());
    for k in keys {
        assert!(kind_of(k).is_some(), "PANIC_KINDS has `{k}`");
    }
}
