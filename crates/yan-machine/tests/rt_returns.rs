//! Guard (#4232): the runtime functions the checked interpreter calls return their failures,
//! never end the process. The machine runs `yan test --ub` and `yan run --ub` inside the `yan`
//! process, so a runtime function that calls `std::process::exit`, directly or through
//! `yan_rt::abi::panic_with`, `yan_rt_panic` or `yan_rt::actor::unsupported`, ends the whole
//! run with no verdict where the interpreter fails the test (#4225, #4232). Native entry points
//! raise those failures from statuses the Rust API returns (`yan_rt::chan::raised`).
//!
//! The scan reads yan-rt's sources and, by name, the calls of each function, and finds every
//! function from which a process exit is reachable; then it reads the machine's sources for
//! each yan-rt function they name. None of them may reach an exit, except the ones in
//! [`ALLOWED`], each with why the machine never reaches the exit. A Rust panic (`expect`,
//! `unreachable!`) is an internal invariant, not an exit, and is not counted: it would fail the
//! machine's thread loud, never print a Yan verdict.
//!
//! The scan is by name, so it over-approximates: a call resolves to every function of that name
//! in the module it names, or in the caller's own module.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::Path;

/// yan-rt functions whose paths to a process exit no call reaches, and why: each is an internal
/// invariant, and the scan does not follow an exit through it.
const ALLOWED: &[(&str, &str)] = &[
    (
        "actor::settle",
        "it pushes a `Stopped` to and drops a monitor's sender end, which the runtime alone holds \
         from `cluster.monitor` until it delivers once, with the layout checked then: its \
         `chan::checked` cannot fail",
    ),
    (
        "actor::deliver_stopped",
        "as `actor::settle`, for a `Crashed` delivery the machine completes",
    ),
    (
        "actor::end_root",
        "it drops the sender end of each monitor not yet delivered, which the runtime holds, as \
         `actor::settle`",
    ),
    (
        "chan::yan_rt_chan_new",
        "its only failure is the channel ids running out, after 2^59 channels",
    ),
    (
        "cluster::yan_rt_cluster_monitor",
        "the machine checks the sender end and its layout before the call (`RtFn::ClusterMonitor`), \
         and its delivery is `actor::settle`",
    ),
    (
        "explore::entered",
        "it speaks to the explorer of a native test's process, and the machine runs in none",
    ),
    (
        "replay::diverged",
        "only a replay of a trace file raises it, and only native code runs under one in this \
         runtime (`yan_rt::replay::replay_run`): `yan replay` refuses the machine",
    ),
];

/// The source with its `#[cfg(test)]` modules, comments, string and char literals cut, so only
/// code is read and a brace inside a literal does not end a body.
fn code(text: &str) -> String {
    let body = text.split("#[cfg(test)]").next().unwrap_or("");
    let b = body.as_bytes();
    let mut out = String::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if c == b'/' && b.get(i + 1) == Some(&b'/') {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
        } else if c == b'/' && b.get(i + 1) == Some(&b'*') {
            i += 2;
            while i + 1 < b.len() && !(b[i] == b'*' && b[i + 1] == b'/') {
                i += 1;
            }
            i += 2;
        } else if c == b'r' && matches!(b.get(i + 1), Some(b'"' | b'#')) && !ident(b, i) {
            // A raw string: `r"..."` or `r#"..."#`.
            let mut j = i + 1;
            let mut hashes = 0;
            while b.get(j) == Some(&b'#') {
                hashes += 1;
                j += 1;
            }
            if b.get(j) != Some(&b'"') {
                out.push(c as char);
                i += 1;
                continue;
            }
            j += 1;
            loop {
                if j >= b.len() {
                    break;
                }
                if b[j] == b'"'
                    && b[j + 1..]
                        .iter()
                        .take(hashes)
                        .filter(|h| **h == b'#')
                        .count()
                        == hashes
                {
                    j += 1 + hashes;
                    break;
                }
                j += 1;
            }
            out.push_str("\"\"");
            i = j;
        } else if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                i += if b[i] == b'\\' { 2 } else { 1 };
            }
            i += 1;
            out.push_str("\"\"");
        } else if c == b'\'' {
            // A char literal (`'{'`, `'\n'`, `'\u{7f}'`), or a lifetime, which is kept.
            let end = if b.get(i + 1) == Some(&b'\\') {
                b[i + 2..]
                    .iter()
                    .position(|x| *x == b'\'')
                    .map(|k| i + 2 + k)
            } else if b.get(i + 2) == Some(&b'\'') {
                Some(i + 2)
            } else {
                None
            };
            match end {
                Some(e) => {
                    out.push_str("' '");
                    i = e + 1;
                }
                None => {
                    out.push('\'');
                    i += 1;
                }
            }
        } else {
            out.push(c as char);
            i += 1;
        }
    }
    out
}

/// The byte before `i` continues an identifier.
fn ident(b: &[u8], i: usize) -> bool {
    i > 0 && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_')
}

/// A function of yan-rt: its name, whether it takes `self`, and its body.
struct Func {
    name: String,
    method: bool,
    body: String,
}

/// Each `fn` of `code` with its body, cut at its matching brace.
fn functions(code: &str) -> Vec<Func> {
    let b = code.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while let Some(k) = code[i..].find("fn ") {
        let at = i + k;
        i = at + 3;
        if ident(b, at) {
            continue;
        }
        let name: String = code[i..]
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        if name.is_empty() {
            continue;
        }
        // The body opens at the first `{` before any `;` (a declaration without a body).
        let Some(open) = code[i..].find(['{', ';']).map(|o| i + o) else {
            break;
        };
        if b[open] == b';' {
            continue;
        }
        let mut depth = 0;
        let mut end = open;
        for (j, c) in code[open..].bytes().enumerate() {
            match c {
                b'{' => depth += 1,
                b'}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = open + j;
                        break;
                    }
                }
                _ => {}
            }
        }
        let signature = &code[i..open];
        out.push(Func {
            method: signature.contains("self"),
            name,
            body: code[open..=end].to_owned(),
        });
    }
    out
}

/// A call or a function named in a body: its path segments, such as `["crate", "chan",
/// "checked"]` or `["with"]`, and whether it is a method call (`x.stop()`).
struct Call {
    path: Vec<String>,
    method: bool,
}

/// Each call or named function of `body`.
fn calls(body: &str) -> Vec<Call> {
    let b = body.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        if !(b[i].is_ascii_alphabetic() || b[i] == b'_') || ident(b, i) {
            i += 1;
            continue;
        }
        let start = i;
        while i < b.len() && (b[i].is_ascii_alphanumeric() || b[i] == b'_' || b[i] == b':') {
            i += 1;
        }
        let path: Vec<String> = body[start..i]
            .split("::")
            .filter(|s| !s.is_empty())
            .map(str::to_owned)
            .collect();
        let mut j = i;
        // A turbofish: `f::<T>(`.
        if body[j..].starts_with('<') && body[..j].ends_with("::") {
            j += body[j..].find('>').map_or(0, |k| k + 1);
        }
        while j < b.len() && b[j] == b' ' {
            j += 1;
        }
        let called = b.get(j) == Some(&b'(');
        let last_lower = path
            .last()
            .is_some_and(|s| s.starts_with(|c: char| c.is_ascii_lowercase() || c == '_'));
        // A call, or a function passed by name (`unwrap_or_else(checked)`).
        let passed = path.len() == 1 && matches!(b.get(j), Some(b')' | b','));
        if last_lower && (called || passed) {
            let method = body[..start].trim_end().ends_with('.');
            out.push(Call { path, method });
        }
    }
    out
}

/// yan-rt's functions by `module::name`, each with the functions it calls, and the functions
/// that end the process themselves.
struct Rt {
    calls: BTreeMap<String, BTreeSet<String>>,
    seeds: BTreeSet<String>,
}

fn rt() -> Rt {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../yan-rt/src");
    let mut modules: Vec<(String, String)> = std::fs::read_dir(&dir)
        .expect("yan-rt's sources")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|x| x == "rs"))
        .map(|p| {
            let m = p
                .file_stem()
                .expect("a name")
                .to_string_lossy()
                .into_owned();
            let text = std::fs::read_to_string(&p).expect("a source file");
            (if m == "lib" { String::new() } else { m }, code(&text))
        })
        .collect();
    modules.sort();
    // Each module's functions by name, with whether each name is a method's.
    let names: HashMap<&str, BTreeSet<(String, bool)>> = modules
        .iter()
        .map(|(m, c)| {
            let fs = functions(c).into_iter().map(|f| (f.name, f.method));
            (m.as_str(), fs.collect())
        })
        .collect();
    let mut rt = Rt {
        calls: BTreeMap::new(),
        seeds: BTreeSet::new(),
    };
    for (m, c) in &modules {
        for f in functions(c) {
            let key = format!("{m}::{}", f.name);
            if f.body.contains("process::exit(") {
                rt.seeds.insert(key.clone());
            }
            let callees = rt.calls.entry(key).or_default();
            for call in calls(&f.body) {
                let p = &call.path;
                // `x.stop()` is a method of the caller's module; `Self::f` either kind.
                let kinds: &[bool] = match p.first().map(String::as_str) {
                    _ if call.method => &[true],
                    Some("Self" | "self") => &[false, true],
                    _ => &[false],
                };
                let (module, name) = match p.as_slice() {
                    [name] => (m.as_str(), name.as_str()),
                    [first, name] if first == "Self" || first == "self" => {
                        (m.as_str(), name.as_str())
                    }
                    [first, name] if first == "crate" || first == "super" => ("", name.as_str()),
                    [first, module, name] if first == "crate" => (module.as_str(), name.as_str()),
                    [module, name] => (module.as_str(), name.as_str()),
                    _ => continue,
                };
                let defined = names
                    .get(module)
                    .is_some_and(|n| kinds.iter().any(|k| n.contains(&(name.to_owned(), *k))));
                if defined {
                    callees.insert(format!("{module}::{name}"));
                }
            }
        }
    }
    rt
}

impl Rt {
    /// Every function from which a process exit is reachable, not through a function of `cut`.
    fn exits(&self, cut: &BTreeSet<&str>) -> BTreeSet<String> {
        let mut exits = self.seeds.clone();
        loop {
            let more: Vec<String> = self
                .calls
                .iter()
                .filter(|(f, callees)| {
                    !exits.contains(*f)
                        && !cut.contains(f.as_str())
                        && callees.iter().any(|c| exits.contains(c))
                })
                .map(|(f, _)| f.clone())
                .collect();
            if more.is_empty() {
                return exits;
            }
            exits.extend(more);
        }
    }

    /// The chain of calls from `f` to a function that exits itself.
    fn chain(&self, f: &str, exits: &BTreeSet<String>) -> Vec<String> {
        let mut path = vec![f.to_owned()];
        let mut seen = BTreeSet::new();
        let mut at = f.to_owned();
        while !self.seeds.contains(&at) && seen.insert(at.clone()) {
            let Some(next) = self.calls[&at].iter().find(|c| exits.contains(*c)) else {
                break;
            };
            path.push(next.clone());
            at = next.clone();
        }
        path
    }
}

/// The yan-rt functions the machine's sources name, as `module::name`.
fn machine_calls(rt: &Rt) -> BTreeSet<String> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
    let mut found = BTreeSet::new();
    for e in std::fs::read_dir(&dir).expect("the machine's sources") {
        let p = e.expect("an entry").path();
        if p.extension().is_none_or(|x| x != "rs") {
            continue;
        }
        let c = code(&std::fs::read_to_string(&p).expect("a source file"));
        // `use yan_rt::sched;` and `use yan_rt::panic_text::{self as text, ..}` name a module
        // the code then calls through.
        let mut aliases: HashMap<String, String> = HashMap::new();
        for line in c.lines().map(str::trim) {
            let Some(rest) = line.strip_prefix("use yan_rt::") else {
                continue;
            };
            let rest = rest.trim_end_matches(';');
            match rest.split_once("::") {
                None => {
                    aliases.insert(rest.to_owned(), rest.to_owned());
                }
                Some((m, list)) => {
                    for item in list.trim_matches(['{', '}']).split(',').map(str::trim) {
                        if let Some(a) = item.strip_prefix("self as ") {
                            aliases.insert(a.to_owned(), m.to_owned());
                        } else {
                            found.insert(format!("{m}::{item}"));
                        }
                    }
                }
            }
        }
        for call in calls(&c).into_iter().filter(|c| !c.method) {
            let key = match call.path.as_slice() {
                [root, m, name] if root == "yan_rt" => format!("{m}::{name}"),
                [m, name] => match aliases.get(m) {
                    Some(m) => format!("{m}::{name}"),
                    None => continue,
                },
                _ => continue,
            };
            found.insert(key);
        }
    }
    found.retain(|f| rt.calls.contains_key(f));
    found
}

#[test]
fn the_runtime_functions_the_machine_calls_never_end_the_process() {
    let rt = rt();
    let allowed: BTreeMap<&str, &str> = ALLOWED.iter().copied().collect();
    let cut: BTreeSet<&str> = allowed.keys().copied().collect();
    let exits = rt.exits(&cut);
    // The scan reads what it should: the raising helpers exit, and the machine's waits are found.
    for f in [
        "abi::panic_with",
        "abi::yan_rt_panic",
        "actor::unsupported",
        "chan::checked",
        "chan::raised",
        "actor::yan_rt_actor_send",
    ] {
        assert!(exits.contains(f), "`{f}` should reach a process exit");
    }
    let called = machine_calls(&rt);
    for f in [
        "actor::take",
        "actor::send",
        "chan::send",
        "chan::recv",
        "chan::select_wait",
        "futex::wait",
        "sched::next_with",
    ] {
        assert!(
            called.contains(f),
            "the scan finds no machine call of `{f}`"
        );
    }
    let bad: Vec<String> = called
        .iter()
        .filter(|f| exits.contains(*f))
        .map(|f| rt.chain(f, &exits).join(" -> "))
        .collect();
    assert!(
        bad.is_empty(),
        "runtime functions the machine calls that can end the process; return a status the \
         machine maps to a `Stop` instead, as `chan::DEADLOCK` (#4225, #4232):\n{}",
        bad.join("\n")
    );
    // Each allowed function still reaches an exit, or its entry goes.
    let uncut = rt.exits(&BTreeSet::new());
    let stale: Vec<&str> = cut
        .iter()
        .filter(|f| !uncut.contains(**f))
        .copied()
        .collect();
    assert!(
        stale.is_empty(),
        "allowed exits that no longer exist: {stale:?}"
    );
}
