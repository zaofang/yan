//! `yan skill` teaches what this toolchain does (R289, #4115). The test reads `skill.md`, the text
//! `yan skill` prints, and fails when an example stops checking or its `ex` lines stop passing,
//! when a diagnostic code it names is retired or unimplemented, when a std name or method it
//! teaches no longer resolves, when a `yan` command it names is gone, or when its prose or its
//! examples outgrow their R289 budget. Every list it checks against is the toolchain's own: the
//! checker resolves std names, `conformance/catalogue.toml` and `spec/code-map.toml` hold the
//! codes, and `yan --help` is the command table.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::process::Command;

const SKILL: &str = include_str!("../skill.md");

/// A taught example or name this toolchain does not yet support, with the issue that tracks it.
/// The entry pins the failure: the test fails when the failure changes or goes away, so a fixed
/// entry is deleted rather than left to hide a later regression.
struct Known {
    /// The example's function name, or the taught `receiver.name`.
    what: &'static str,
    /// The error codes `yan check` reports for it, exactly.
    codes: &'static [&'static str],
    why: &'static str,
}

const KNOWN: &[Known] = &[Known {
    what: "http.get_text",
    codes: &["E200"],
    why: "spec 17 lists std.http with get_text, but the toolchain has no http module (#2222)",
}];

fn known(what: &str) -> Option<&'static Known> {
    KNOWN.iter().find(|k| k.what == what)
}

fn yan(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(common::yan())
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    (out.status.success(), text)
}

/// The diagnostics in `yan check --format json` output.
fn diagnostics(out: &str) -> Vec<serde_json::Value> {
    out.lines()
        .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
        .flat_map(|v| v.as_array().cloned().unwrap_or_default())
        .collect()
}

fn errors(out: &str) -> Vec<serde_json::Value> {
    diagnostics(out)
        .into_iter()
        .filter(|d| d["severity"] == "error")
        .collect()
}

/// The bodies of the ```` ```yag ```` fences, and the text outside every fence.
fn split(skill: &str) -> (Vec<String>, String) {
    let (mut fences, mut prose) = (Vec::new(), String::new());
    let mut open: Option<String> = None;
    for line in skill.lines() {
        match (&mut open, line.trim_start()) {
            (None, l) if l.starts_with("```") => {
                assert_eq!(l, "```yag", "skill.md has a fence that is not yag: {line}");
                open = Some(String::new());
            }
            (Some(_), "```") => fences.push(open.take().unwrap()),
            (Some(body), _) => {
                body.push_str(line);
                body.push('\n');
            }
            (None, _) => {
                prose.push_str(line);
                prose.push('\n');
            }
        }
    }
    assert!(open.is_none(), "skill.md has an unclosed fence");
    (fences, prose)
}

/// The function an example defines: the name after its first `def`.
fn defined(example: &str) -> &str {
    let rest = example
        .lines()
        .find_map(|l| l.strip_prefix("def "))
        .unwrap_or_else(|| panic!("an example with no def:\n{example}"));
    &rest[..rest.find(['(', '[']).unwrap()]
}

fn ex_lines(example: &str) -> usize {
    example
        .lines()
        .filter(|l| l.trim_start().starts_with("ex "))
        .count()
}

/// Each example checks with no errors, and `yan test` runs and passes each of its `ex` lines.
#[test]
fn each_example_checks_and_its_ex_lines_pass() {
    let (fences, _) = split(SKILL);
    assert_eq!(fences.len(), SKILL.matches("```yag").count());
    assert!(!fences.is_empty(), "skill.md has no examples");
    let mut failures = Vec::new();
    for (i, example) in fences.iter().enumerate() {
        let name = defined(example);
        let exs = ex_lines(example);
        assert!(exs > 0, "example {} (`{name}`) has no ex line", i + 1);
        let dir = common::TempDir::new(&format!("yan-skill-drift-ex{i}"));
        let file = format!("e{}.yag", i + 1);
        std::fs::write(dir.join(&file), example).unwrap();
        let (ok, out) = yan(
            &dir,
            &["check", "--format", "json", "--max-errors", "1000", &file],
        );
        let codes: BTreeSet<String> = errors(&out)
            .iter()
            .map(|d| d["code"].as_str().unwrap().to_owned())
            .collect();
        if let Some(k) = known(name) {
            let want: BTreeSet<String> = k.codes.iter().map(|c| (*c).to_owned()).collect();
            if codes != want {
                failures.push(format!(
                    "example {} (`{name}`) is a known failure ({}), expected {want:?}, got {codes:?}; \
                     if it checks now, remove its KNOWN entry:\n{out}",
                    i + 1,
                    k.why
                ));
            }
            continue;
        }
        if !ok || !codes.is_empty() {
            failures.push(format!(
                "example {} (`{name}`) does not check:\n{out}",
                i + 1
            ));
            continue;
        }
        let (ok, out) = yan(&dir, &["test", "--format", "json"]);
        let tests: Vec<serde_json::Value> = out
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .flat_map(|v| v.as_array().cloned().unwrap_or_default())
            .filter(|t| t["kind"] == "test")
            .collect();
        let ran: Vec<&str> = tests
            .iter()
            .filter(|t| t["id"].as_str().is_some_and(|id| id.contains("#ex")))
            .map(|t| t["id"].as_str().unwrap())
            .collect();
        let passed = tests.iter().all(|t| t["verdict"] == "pass");
        if !ok || !passed || ran.len() != exs {
            failures.push(format!(
                "example {} (`{name}`): {exs} ex lines, `yan test` ran {ran:?} (all pass: {passed}):\n{out}",
                i + 1
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
}

/// The codes the skill names, by the families the catalogue uses.
fn taught_codes(skill: &str, families: &BTreeSet<char>) -> BTreeSet<String> {
    let b = skill.as_bytes();
    let mut found = BTreeSet::new();
    for i in 0..b.len().saturating_sub(3) {
        let code = &skill[i..i + 4];
        let boundary = |j: Option<&u8>| j.is_none_or(|c| !c.is_ascii_alphanumeric());
        if families.contains(&(b[i] as char))
            && b[i + 1..i + 4].iter().all(u8::is_ascii_digit)
            && boundary(i.checked_sub(1).and_then(|j| b.get(j)))
            && boundary(b.get(i + 4))
        {
            found.insert(code.to_owned());
        }
    }
    found
}

/// Every code the skill names is active in the catalogue and implemented: spec/code-map.toml maps
/// it to the crate file that emits it, not to a gap issue.
#[test]
fn each_taught_code_is_active_and_implemented() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let read = |p: &str| -> toml::Table {
        std::fs::read_to_string(root.join(p))
            .unwrap_or_else(|e| panic!("{p}: {e}"))
            .parse()
            .unwrap_or_else(|e| panic!("{p}: {e}"))
    };
    let catalogue = read("conformance/catalogue.toml");
    let catalogue = catalogue["codes"].as_table().unwrap();
    let map = read("spec/code-map.toml");
    let map = map["codes"].as_table().unwrap();
    let families: BTreeSet<char> = catalogue
        .keys()
        .map(|k| k.chars().next().unwrap())
        .collect();
    let codes = taught_codes(SKILL, &families);
    assert!(
        !codes.is_empty(),
        "skill.md names no code; this test expects at least E210"
    );
    let mut failures = Vec::new();
    for code in &codes {
        let status = catalogue
            .get(code)
            .and_then(|e| e["status"].as_str())
            .unwrap_or("not in conformance/catalogue.toml");
        if status != "active" {
            failures.push(format!("{code}: {status}"));
            continue;
        }
        match map.get(code) {
            Some(toml::Value::String(file)) => {
                let text = std::fs::read_to_string(root.join(file)).unwrap_or_default();
                if !text.contains(code.as_str()) {
                    failures.push(format!("{code}: {file} does not mention it"));
                }
            }
            Some(e) => failures.push(format!("{code}: unimplemented in spec/code-map.toml: {e}")),
            None => failures.push(format!("{code}: not in spec/code-map.toml")),
        }
    }
    assert!(failures.is_empty(), "taught codes: {}", failures.join("; "));
}

/// The placeholder receivers the skill's prose uses, with the type it gives each. A receiver not
/// listed here is read as a std module, so a new placeholder fails until it is given its type.
const RECEIVERS: &[(&str, &str)] = &[
    ("s", "str"),
    ("x", "str"),
    ("xs", "list[int]"),
    ("d", "dict[str, int]"),
    // `c.f()`: the skill's own record `C(1, "a")` and a function `f` taking it first.
    ("c", "C"),
];

fn ident(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// `receiver.name` in the prose, and the names written as a bare `.name`.
fn taught_names(prose: &str) -> (BTreeSet<(String, String)>, BTreeSet<String>) {
    let b = prose.as_bytes();
    let (mut qualified, mut bare) = (BTreeSet::new(), BTreeSet::new());
    let word = |from: usize| {
        let end = (from..b.len()).find(|&j| !ident(b[j])).unwrap_or(b.len());
        (b.get(from).is_some_and(u8::is_ascii_lowercase) || b.get(from) == Some(&b'_'))
            .then(|| &prose[from..end])
    };
    for i in 0..b.len() {
        if b[i] != b'.' || i + 1 >= b.len() {
            continue;
        }
        let Some(name) = word(i + 1) else { continue };
        let start = (0..i).rev().find(|&j| !ident(b[j])).map_or(0, |j| j + 1);
        if start == i {
            if i == 0 || b[i - 1] != b'.' {
                bare.insert(name.to_owned());
            }
            continue;
        }
        let recv = &prose[start..i];
        if recv.as_bytes()[0].is_ascii_lowercase() && (start == 0 || b[start - 1] != b'.') {
            qualified.insert((recv.to_owned(), name.to_owned()));
        }
    }
    (qualified, bare)
}

/// Every `module.f` and `value.method` the prose teaches resolves in the checker: neither E200
/// (no such name) nor E203 (no such method or operation) at it. Each name is probed in its own
/// function, so one missing name does not hide another.
#[test]
fn each_taught_std_name_resolves() {
    let (_, prose) = split(SKILL);
    let (qualified, bare) = taught_names(&prose);
    assert!(
        qualified.len() >= 3,
        "found too few taught names: {qualified:?}"
    );
    let with_receiver: BTreeSet<&str> = qualified.iter().map(|(_, n)| n.as_str()).collect();
    let unbound: Vec<&String> = bare
        .iter()
        .filter(|n| !with_receiver.contains(n.as_str()))
        .collect();
    assert!(
        unbound.is_empty(),
        "skill.md writes {unbound:?} as a bare `.name` and never with a receiver, so no type to probe it on"
    );
    let params: Vec<String> = RECEIVERS.iter().map(|(n, t)| format!("{n}: {t}")).collect();
    let params = params.join(", ");
    let mut src =
        String::from("class C:\n    a: int\n    b: str\n\n\ndef f(c: C) -> int:\n    return c.a\n");
    // Two sentinels show the probe reports a missing name at all.
    let mut probes: Vec<(String, String)> = vec![
        ("no_such_module_4115".into(), "f".into()),
        ("s".into(), "no_such_method_4115".into()),
    ];
    probes.extend(qualified.iter().cloned());
    for (i, (recv, name)) in probes.iter().enumerate() {
        src.push_str(&format!(
            "\n\ndef probe{i}({params}) -> None uses io, net, fs:\n    _ = {recv}.{name}()\n"
        ));
    }
    let dir = common::TempDir::new("yan-skill-drift-names");
    std::fs::write(dir.join("probe.yag"), &src).unwrap();
    let (_, out) = yan(
        &dir,
        &[
            "check",
            "--format",
            "json",
            "--max-errors",
            "10000",
            "probe.yag",
        ],
    );
    let mut missing: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();
    for d in errors(&out) {
        let code = d["code"].as_str().unwrap();
        if let Some(i) = d["item"]
            .as_str()
            .and_then(|it| it.strip_prefix("probe"))
            .and_then(|n| n.parse::<usize>().ok())
            && matches!(code, "E200" | "E203")
        {
            missing.entry(i).or_default().insert(code.to_owned());
        }
    }
    for (s, (recv, name)) in probes.iter().enumerate().take(2) {
        assert!(
            missing.remove(&s).is_some(),
            "the probe did not report the missing sentinel `{recv}.{name}`:\n{src}\n{out}"
        );
    }
    let mut failures = Vec::new();
    for (i, (recv, name)) in probes.iter().enumerate().skip(2) {
        let what = format!("{recv}.{name}");
        let got = missing.remove(&i).unwrap_or_default();
        match known(&what) {
            Some(k) => {
                let want: BTreeSet<String> = k.codes.iter().map(|c| (*c).to_owned()).collect();
                if got != want {
                    failures.push(format!(
                        "`{what}` is a known failure ({}), expected {want:?}, got {got:?}; \
                         if it resolves now, remove its KNOWN entry",
                        k.why
                    ));
                }
            }
            None if !got.is_empty() => {
                let typed = RECEIVERS.iter().any(|(n, _)| *n == recv);
                failures.push(format!(
                    "`{what}` does not resolve ({got:?}){}",
                    if typed {
                        String::new()
                    } else {
                        format!(
                            "; `{recv}` is read as a std module, so give it a type in RECEIVERS if it is a placeholder"
                        )
                    }
                ));
            }
            None => {}
        }
    }
    assert!(
        failures.is_empty(),
        "{}\nprobe:\n{src}\n{out}",
        failures.join("\n")
    );
}

/// Every `yan <command>` the skill names, and the command that prints it
/// (conformance/cli/skill), is in the CLI's command table.
#[test]
fn each_taught_command_exists() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let case: toml::Table = std::fs::read_to_string(root.join("conformance/cli/skill/expect.toml"))
        .unwrap()
        .parse()
        .unwrap();
    let mut taught: BTreeSet<String> = case["command"]
        .as_array()
        .and_then(|a| a.first())
        .and_then(|c| c.as_str())
        .map(str::to_owned)
        .into_iter()
        .collect();
    assert_eq!(taught.len(), 1, "conformance/cli/skill names no command");
    let mut rest = SKILL;
    while let Some(i) = rest.find("yan ") {
        let before = SKILL.len() - rest.len() + i;
        rest = &rest[i + 4..];
        if before > 0 && ident(SKILL.as_bytes()[before - 1]) {
            continue;
        }
        let cmd: String = rest
            .chars()
            .take_while(|c| c.is_ascii_lowercase() || *c == '-')
            .collect();
        if !cmd.is_empty() {
            taught.insert(cmd);
        }
    }
    let dir = common::TempDir::new("yan-skill-drift-help");
    let (ok, help) = yan(&dir, &["--help"]);
    assert!(ok, "{help}");
    let table: BTreeSet<&str> = help
        .lines()
        .skip_while(|l| *l != "Commands:")
        .skip(1)
        .take_while(|l| l.starts_with("  "))
        .filter_map(|l| l.split_whitespace().next())
        .collect();
    assert!(
        table.len() > 10,
        "no command table in `yan --help`:\n{help}"
    );
    let missing: Vec<&String> = taught
        .iter()
        .filter(|c| !table.contains(c.as_str()))
        .collect();
    assert!(
        missing.is_empty(),
        "skill.md teaches commands `yan --help` does not list: {missing:?}"
    );
}

/// R289 (21.6), as RFC 0204 amends it: the prose of `yan skill`, the primer proper, stays at or
/// under 500 tokens, and its examples, at most five, cost no more tokens than the typed-Python
/// shots the R567 harness gives the other arm. No tokenizer is pinned in the repository and none is
/// a dependency, so each bound is in bytes, at the ratio the legacy Anthropic tokenizer
/// (`tokenizer.json` of the `anthropic` 0.34.2 Python package, read with `tokenizers` 0.22.1; the
/// tokenizer the Yan Agent syntax study counted with beside o200k and cl100k) gives on that part's
/// own text (RFC 0204 D2). A PR that edits a part re-measures it here.
///
/// The prose is the text outside every fence, as `split` takes it: 493 tokens in 1,508 bytes,
/// measured 2026-12-23 on RFC 0204 appendix A at 73a13a82. 500 tokens at that ratio is 1,529 bytes.
const PROSE_TOKENS: usize = 493;
const PROSE_BYTES: usize = 1_508;
const PRIMER_TOKENS: usize = 500;

/// The examples are the fenced blocks, fences included: 635 tokens in 1,896 bytes, 2.99 bytes a
/// token, measured with the prose. The typed-Python shots, `bench/r567/shots/s*.py` rendered as
/// `bench/r567/run.py`'s `py_shots` joins them (without its `Examples:` line), are 673 tokens in
/// 2,119 bytes, 3.15 bytes a token, measured the same day at the same commit. Their 673 tokens at the
/// examples' ratio are 2,119 x 2.99 / 3.15, 2,011 bytes. Ratios are in hundredths, as D2 gives them.
const SHOTS_BYTES: usize = 2_119;
const SHOTS_BYTES_PER_TOKEN_X100: usize = 315;
const EXAMPLE_BYTES_PER_TOKEN_X100: usize = 299;
const MAX_EXAMPLES: usize = 5;

#[test]
fn the_prose_is_within_the_primer_budget() {
    let (_, prose) = split(SKILL);
    let bytes = prose.len();
    let tokens = (bytes * PROSE_TOKENS).div_ceil(PROSE_BYTES);
    let bound = PRIMER_TOKENS * PROSE_BYTES / PROSE_TOKENS;
    assert_eq!(bound, 1_529);
    assert!(
        bytes <= bound,
        "the prose of skill.md is {bytes} bytes, about {tokens} tokens at {PROSE_BYTES} bytes per \
         {PROSE_TOKENS} tokens; R289 allows {PRIMER_TOKENS} tokens, {bound} bytes"
    );
}

#[test]
fn the_examples_cost_no_more_than_the_python_shots() {
    let (fences, prose) = split(SKILL);
    assert!(
        fences.len() <= MAX_EXAMPLES,
        "skill.md has {} examples; R289 allows {MAX_EXAMPLES}",
        fences.len()
    );
    let bytes = SKILL.len() - prose.len();
    let bound = SHOTS_BYTES * EXAMPLE_BYTES_PER_TOKEN_X100 / SHOTS_BYTES_PER_TOKEN_X100;
    assert_eq!(bound, 2_011);
    assert!(
        bytes <= bound,
        "the examples of skill.md are {bytes} bytes; R289 allows no more tokens than the \
         typed-Python shots, {bound} bytes ({SHOTS_BYTES} x {EXAMPLE_BYTES_PER_TOKEN_X100} / \
         {SHOTS_BYTES_PER_TOKEN_X100})"
    );
}
