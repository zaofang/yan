//! Differential gate of #3561 step 2: the old borrow passes (the view pass and the checker in
//! `yan-check`; the surface pass in elaboration retired with #3637) against the loan analysis run
//! alone, over the conformance suite, `bench/`, `examples/` and the stored S1 drafts. Every
//! program one side rejects with E402, E406 or E414 and the other accepts is a disagreement; each
//! must be listed in `tools/loans_diff_allow.toml` with its finding (`unsound`: the old pass misses
//! a real error; `over`: the rejecting side over-rejects; `miss`: the new analysis misses one), and
//! an entry no run disagrees on is stale.
//!
//! `cargo test --release -p yan-elab --test loans_diff -- --ignored`; `LOANS_DIFF_OUT=FILE`
//! writes the full table; `LOANS_DIFF_WHY=1` prints why elaboration refused a program.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use yan_diag::{Diagnostic, Severity};
use yan_elab::{Options, elaborate};

const BORROW: [&str; 3] = ["E402", "E406", "E414"];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() {
            walk(&p, out);
        } else {
            out.push(p);
        }
    }
}

/// Every program of the corpus: its name and source. An S1 draft is named by its file and
/// `first_draft` or `final`; a draft equal to an earlier one is skipped.
fn corpus() -> Vec<(String, String)> {
    let root = root();
    let mut files = Vec::new();
    for d in ["conformance", "bench", "examples"] {
        walk(&root.join(d), &mut files);
    }
    files.sort();
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();
    for p in files {
        let name = p.strip_prefix(&root).unwrap_or(&p).display().to_string();
        let ext = p.extension().and_then(|e| e.to_str()).unwrap_or("");
        if ext == "yag" || ext == "yn" || ext == "yir" {
            if let Ok(src) = std::fs::read_to_string(&p) {
                seen.insert(src.clone());
                out.push((name, src));
            }
        } else if ext == "json" && (name.ends_with(".yag.json") || name.ends_with(".yn.json")) {
            let Ok(text) = std::fs::read_to_string(&p) else {
                continue;
            };
            let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else {
                continue;
            };
            let lang = if name.ends_with(".yn.json") {
                "yn"
            } else {
                "yag"
            };
            for key in ["first_draft", "final"] {
                if let Some(src) = v.get(key).and_then(|s| s.as_str())
                    && seen.insert(src.to_owned())
                {
                    out.push((format!("{name}#{key}.{lang}"), src.to_owned()));
                }
            }
        }
    }
    out
}

enum Verdict {
    /// Not parsed, or elaboration stopped on a non-borrow error, so no checker runs: why.
    Skipped(&'static str),
    /// Elaboration stopped on a borrow error before Yan Core existed.
    Stopped,
    /// The elaborator or the checker panicked: a failure of the gate.
    Panicked,
    Checked {
        old: BTreeSet<(String, u32)>,
        /// The part of `old` the view pass reports: what step 3 of #3561 leaves to the loan
        /// analysis when it switches that pass off.
        views: BTreeSet<(String, u32)>,
        new: BTreeSet<(String, u32)>,
    },
}

fn found(ds: &[Diagnostic]) -> BTreeSet<(String, u32)> {
    ds.iter()
        .filter(|d| BORROW.contains(&d.code.as_str()))
        .map(|d| (d.code.clone(), d.span.line))
        .collect()
}

fn is_error(ds: &[Diagnostic]) -> bool {
    ds.iter().any(|d| d.severity == Severity::Error)
}

fn verdict(name: &str, src: &str) -> Verdict {
    if name.ends_with(".yir") {
        let (m, d) = yan_core::parse("t.yir", src);
        let Some(m) = m.filter(|_| !is_error(&d)) else {
            return Verdict::Skipped("yir parse");
        };
        return checked("t.yir", src, &m, &[]);
    }
    let yn = name.ends_with(".yn");
    let file = if yn { "t.yn" } else { "t.yag" };
    let opts = Options {
        yn,
        ..Options::default()
    };
    let parsed = if yn {
        let (ast, d) = yan_yn::parse(file, src);
        if is_error(&d) {
            return Verdict::Skipped("yn parse");
        }
        match yan_yn::lower(file, src, &ast) {
            Ok((h, d)) if !is_error(&d) => h,
            _ => return Verdict::Skipped("yn lower"),
        }
    } else {
        match yan_yag::parse(file, src, false) {
            (Some(m), d) if !is_error(&d) => m,
            _ => return Verdict::Skipped("yag parse"),
        }
    };
    let elaborated = std::panic::catch_unwind(|| elaborate(file, src, &parsed, opts));
    let (m, d) = match elaborated {
        Ok(Ok(r)) => r,
        Ok(Err(u)) if u.code.is_some_and(|c| BORROW.contains(&c)) => return Verdict::Stopped,
        Ok(Err(u)) => {
            if std::env::var("LOANS_DIFF_WHY").is_ok() {
                eprintln!("{name}: {}", u.what);
            }
            return Verdict::Skipped("elab unsupported");
        }
        Err(_) => return Verdict::Panicked,
    };
    let errors = d.iter().filter(|d| d.severity == Severity::Error);
    if errors.clone().any(|d| !BORROW.contains(&d.code.as_str())) {
        return Verdict::Skipped("elab error");
    }
    checked(file, src, &m, &d)
}

/// The verdicts of the checkers on `m`, with `d` the elaborator's diagnostics.
fn checked(file: &str, src: &str, m: &yan_core::ast::Module, d: &[Diagnostic]) -> Verdict {
    let Ok(v) = std::panic::catch_unwind(|| yan_check::borrow_verdicts(file, src, m)) else {
        return Verdict::Panicked;
    };
    Verdict::Checked {
        old: found(d).union(&found(&v.old)).cloned().collect(),
        views: found(&v.views),
        new: found(&v.loans),
    }
}

#[derive(serde::Deserialize)]
struct Allow {
    #[serde(default)]
    case: Vec<Entry>,
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    program: String,
    /// The side that alone rejects: `old` or `new`.
    side: String,
    finding: String,
    issue: u32,
    /// The due date of the issue's milestone, `"YYYY-MM-DD"` (DL5, `tools/expiry.py`).
    expires: String,
}

/// `s` is a quoted `YYYY-MM-DD` date that exists, as `tools/expiry.py` reads it.
fn is_date(s: &str) -> bool {
    let b = s.as_bytes();
    let digits = |r: std::ops::Range<usize>| b[r].iter().all(u8::is_ascii_digit);
    if b.len() != 10 || b[4] != b'-' || b[7] != b'-' {
        return false;
    }
    if !(digits(0..4) && digits(5..7) && digits(8..10)) {
        return false;
    }
    let (y, m, d): (u32, u32, u32) = (
        s[..4].parse().unwrap_or(0),
        s[5..7].parse().unwrap_or(0),
        s[8..].parse().unwrap_or(0),
    );
    let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
    let days = match m {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 if leap => 29,
        2 => 28,
        _ => 0,
    };
    y >= 1 && (1..=days).contains(&d)
}

/// The allow list as committed: every entry well formed, `expires` included. A plain test, so
/// it runs on every `cargo test` and not only with the corpus run.
fn allow_list() -> Allow {
    let allow: Allow = toml::from_str(
        &std::fs::read_to_string(root().join("tools/loans_diff_allow.toml")).expect("allow file"),
    )
    .expect("allow file parses, every entry with expires");
    for e in &allow.case {
        assert!(
            ["old", "new"].contains(&e.side.as_str()),
            "{}: side",
            e.program
        );
        assert!(
            ["unsound", "over", "miss"].contains(&e.finding.as_str()),
            "{}: finding",
            e.program
        );
        assert!(e.issue > 0, "{}: issue", e.program);
        assert!(
            is_date(&e.expires),
            "{}: expires = {:?}; write \"YYYY-MM-DD\"",
            e.program,
            e.expires
        );
    }
    allow
}

#[test]
fn the_allow_list_is_well_formed() {
    allow_list();
}

#[test]
fn dates_are_read_as_tools_expiry_reads_them() {
    for ok in ["2027-01-04", "2028-02-29", "2000-02-29"] {
        assert!(is_date(ok), "{ok}");
    }
    for bad in [
        "2027-1-04",
        "2027-02-30",
        "1900-02-29",
        "20270104",
        "2027-13-01",
        "0000-01-01",
        "0000-02-29",
        "",
    ] {
        assert!(!is_date(bad), "{bad}");
    }
}

fn codes(s: &BTreeSet<(String, u32)>) -> String {
    let v: Vec<String> = s.iter().map(|(c, l)| format!("{c}:{l}")).collect();
    if v.is_empty() {
        "-".into()
    } else {
        v.join(" ")
    }
}

#[test]
#[ignore = "corpus run, minutes in release"]
fn old_and_new_borrow_checks_agree() {
    // Installs std, as every command does.
    let _ = yan_db::Database::new(false, false);
    let allow = allow_list();
    let allowed: BTreeMap<&str, &str> = (allow.case.iter())
        .map(|e| (e.program.as_str(), e.side.as_str()))
        .collect();
    let mut tally: BTreeMap<&str, usize> = BTreeMap::new();
    let mut table = String::from("| program | old | new |\n|---|---|---|\n");
    let mut lacks = String::from("| program | views | new |\n|---|---|---|\n");
    let mut bad = Vec::new();
    let mut seen = BTreeSet::new();
    for (name, src) in corpus() {
        let (old, new) = match verdict(&name, &src) {
            Verdict::Skipped(why) => {
                *tally.entry(why).or_default() += 1;
                continue;
            }
            Verdict::Stopped => {
                *tally.entry("stopped in elaboration").or_default() += 1;
                continue;
            }
            Verdict::Panicked => {
                bad.push(format!("{name}: the checker panicked"));
                continue;
            }
            Verdict::Checked { old, views, new } => {
                if !views.is_subset(&new) {
                    *tally
                        .entry("view pass finding the loan analysis lacks")
                        .or_default() += 1;
                    lacks += &format!("| {name} | {} | {} |\n", codes(&views), codes(&new));
                }
                (old, new)
            }
        };
        let side = match (old.is_empty(), new.is_empty()) {
            (true, true) => "both accept",
            (false, false) => "both reject",
            (true, false) => "new",
            (false, true) => "old",
        };
        *tally.entry(side).or_default() += 1;
        if side == "both reject" && old != new {
            *tally.entry("both reject, other places").or_default() += 1;
        }
        if old != new {
            table += &format!("| {name} | {} | {} |\n", codes(&old), codes(&new));
        }
        if side == "new" || side == "old" {
            match allowed.get(name.as_str()) {
                Some(s) if *s == side => {
                    seen.insert(name.clone());
                }
                _ => bad.push(format!(
                    "{name}: only {side} rejects ({} / {})",
                    codes(&old),
                    codes(&new)
                )),
            }
        }
    }
    let stale: Vec<&str> = allowed
        .keys()
        .filter(|p| !seen.contains(**p))
        .copied()
        .collect();
    let summary: Vec<String> = tally.iter().map(|(k, v)| format!("{k}: {v}")).collect();
    let report = format!("{}\n\n{table}\n{lacks}", summary.join("\n"));
    if let Ok(out) = std::env::var("LOANS_DIFF_OUT") {
        std::fs::write(out, &report).expect("writes the report");
    }
    eprintln!("{}", summary.join("\n"));
    assert!(
        bad.is_empty() && stale.is_empty(),
        "unlisted:\n{}\nstale:\n{}",
        bad.join("\n"),
        stale.join("\n")
    );
}
