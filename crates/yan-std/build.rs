//! Generates the std source table and the intrinsic registry (R561) from the `@intrinsic` and
//! `@capability` declarations in `lib/<tier>/`, and rejects a reference to a higher tier (R562). The sources are canonical Yan Agent, one signature per line, so a line scan suffices;
//! yan-elab's selftest checks the result against the parser.

use std::fmt::Write as _;
use std::path::Path;
use std::{env, fs};

#[path = "src/tiers.rs"]
mod tiers;

use tiers::Tier;

struct Row {
    path: String,
    sig: String,
    min: usize,
    max: usize,
    effect: &'static str,
    capability: Option<String>,
    fails: bool,
    callback: bool,
    shares: bool,
}

/// Top-level comma-separated parts of `s`.
fn split_top(s: &str) -> Vec<&str> {
    let (mut out, mut depth, mut from) = (Vec::new(), 0i32, 0);
    for (i, c) in s.char_indices() {
        match c {
            '[' | '(' | '{' => depth += 1,
            ']' | ')' | '}' => depth -= 1,
            ',' if depth == 0 => {
                out.push(s[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
    }
    out.push(s[from..].trim());
    out.retain(|p| !p.is_empty());
    out
}

/// The std functions with no capability that write something their caller may share with others
/// (`Entry::shares`), by module. A test in `registry.rs` lists the others that take such a value.
const SHARES: &[(&str, &[&str])] = &[
    (
        "std.actor",
        &["lend", "put", "retake", "send", "settle", "take"],
    ),
    ("std.arena.ref", &["set"]),
    ("std.chan.receiver", &["recv", "try_recv"]),
    ("std.chan.sender", &["close", "send", "try_send"]),
    ("std.cluster", &["fault_send", "leave"]),
    ("std.cluster.group", &["join", "leave"]),
    ("std.mut_slices", &["reverse", "sort", "sort_unstable"]),
    (
        "std.ptr",
        &["heap_copy", "heap_free", "heap_remap", "take", "write"],
    ),
    ("std.scope", &["drain"]),
    (
        "std.sync.atomic",
        &[
            "compare_exchange",
            "compare_exchange_weak",
            "fetch_add",
            "fetch_and",
            "fetch_max",
            "fetch_min",
            "fetch_or",
            "fetch_sub",
            "fetch_update",
            "fetch_xor",
            "notify_all",
            "notify_one",
            "store",
            "swap",
            "wait",
        ],
    ),
    ("std.sync.cell", &["set"]),
    ("std.sync.mutex", &["lock", "try_lock"]),
    ("std.sync.mutex.guard", &["replace", "set"]),
    ("std.sync.once", &["get_or_init"]),
];

/// `def name[..](params) -> ret: ...` as a row.
fn row(path: String, line: &str, capability: Option<&str>) -> Row {
    let sig = line.trim().to_owned();
    let open = sig.find('(').expect("a signature has a parameter list");
    let mut depth = 0;
    let close = sig[open..]
        .char_indices()
        .find_map(|(i, c)| {
            match c {
                '(' | '[' => depth += 1,
                ')' | ']' => depth -= 1,
                _ => {}
            }
            (depth == 0).then_some(open + i)
        })
        .expect("balanced parameters");
    let params: Vec<&str> = split_top(&sig[open + 1..close])
        .into_iter()
        .filter(|p| *p != "/")
        .collect();
    let ret = &sig[close..];
    let shares = SHARES.iter().any(|(m, fs)| {
        (path.strip_prefix(m).and_then(|f| f.strip_prefix('.'))).is_some_and(|f| fs.contains(&f))
    });
    Row {
        path,
        min: params.iter().filter(|p| !p.contains(" = ")).count(),
        max: params.len(),
        effect: if capability.is_some() {
            "Cap"
        } else if params.iter().any(|p| p.starts_with("var ")) {
            "Mutates"
        } else {
            "Pure"
        },
        capability: capability.map(str::to_owned),
        fails: ret.contains(" fail "),
        callback: params.iter().any(|p| p.contains("Callable[")),
        shares,
        sig,
    }
}

/// A file under `lib/<tier>/`: its module path below `std.`, its tier, path and source.
struct File {
    module: String,
    tier: Tier,
    path: String,
    src: String,
}

fn files(dir: &Path, root: &Path, tier: Tier, out: &mut Vec<File>) {
    let mut entries: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            files(&p, root, tier, out);
            continue;
        }
        println!("cargo::rerun-if-changed={}", p.display());
        let rel = p.strip_prefix(root).unwrap().with_extension("");
        out.push(File {
            module: rel.to_str().unwrap().replace('/', "."),
            tier,
            path: p.to_str().unwrap().to_owned(),
            src: fs::read_to_string(&p).unwrap(),
        });
    }
}

/// The registry rows of one `.yag` source, whose declarations are one signature per line, and
/// the names of its traits and of those that are capability traits.
fn scan(
    module: &str,
    src: &str,
    rows: &mut Vec<Row>,
    caps: &mut Vec<String>,
    traits: &mut Vec<String>,
) {
    let (mut intrinsic, mut cap) = (false, false);
    let mut capability = None;
    for line in src.lines() {
        if line == "@intrinsic" {
            intrinsic = true;
        } else if line == "@capability" {
            cap = true;
        } else if line.starts_with('@') {
        } else if let Some(def) = line.strip_prefix("pub def ") {
            if intrinsic {
                let name = def.split(['[', '(']).next().unwrap();
                rows.push(row(format!("std.{module}.{name}"), line, None));
            }
            intrinsic = false;
            cap = false;
        } else if let Some(t) = line.strip_prefix("pub trait ") {
            let name = t.split([':', '[', '(']).next().unwrap();
            traits.push(name.to_owned());
            if cap {
                caps.push(name.to_owned());
                capability = Some(name);
            }
            intrinsic = false;
        } else if let Some(def) = line.strip_prefix("    def ").filter(|_| cap) {
            let name = def.split(['[', '(']).next().unwrap();
            rows.push(row(format!("std.{module}.{name}"), line, capability));
        } else if !line.starts_with(' ') && !line.is_empty() {
            intrinsic = false;
            cap = false;
        }
    }
}

/// Generates the intrinsic tables from `intrinsics.toml` and adds the `<op>_<scalar>` family and
/// the special intrinsics (assumption Y4) to the registry rows.
fn scalars(out_dir: &Path, rows: &mut Vec<Row>) {
    let t: toml::Table = fs::read_to_string("intrinsics.toml")
        .unwrap()
        .parse()
        .unwrap();
    let strs = |v: &toml::Value| -> Vec<String> {
        v.as_array()
            .expect("an array")
            .iter()
            .map(|s| s.as_str().expect("a string").to_owned())
            .collect()
    };
    // `[operands, result]`: one type per operand, so the arity is their count (#4574).
    let op_sig = |name: &str, v: &toml::Value| -> (Vec<String>, String) {
        match v.as_array().map(Vec::as_slice) {
            Some([a, r]) => (strs(a), r.as_str().expect("result is a string").to_owned()),
            _ => panic!("{name}: expected [operands, result]"),
        }
    };
    let mut push = |path: String, (arity, ret): (usize, &str)| {
        rows.push(Row {
            sig: format!("{path}: {arity} args -> {ret}"),
            path,
            min: arity,
            max: arity,
            effect: "Pure",
            capability: None,
            fails: false,
            callback: false,
            shares: false,
        });
    };
    let mut out = String::new();
    let mut special = String::from(
        "fn special(name: &str) -> Option<(&'static [&'static str], &'static str)> {\n    match name {\n",
    );
    for (name, v) in t["special"].as_table().expect("special is a table") {
        let (a, r) = op_sig(name, v);
        writeln!(
            special,
            "        {name:?} => Some((&{a:?} as &[&str], {r:?})),"
        )
        .unwrap();
        push(name.clone(), (a.len(), &r));
    }
    special.push_str("        _ => None,\n    }\n}\n");
    let conv = strs(&t["conversions"]["kinds"]);
    let bits = strs(&t["bits"]["functions"]);
    writeln!(out, "const CONVERSIONS: [&str; {}] = {conv:?};", conv.len()).unwrap();
    writeln!(
        out,
        "/// The `std.bits` functions, lowered to `<f>_<int type>` by the elaborator."
    )
    .unwrap();
    writeln!(out, "pub const BITS: [&str; {}] = {bits:?};", bits.len()).unwrap();
    let (mut family, mut ops) = (
        String::from("fn family(ty: &str) -> Option<&'static str> {\n    match ty {\n"),
        String::from(
            "fn family_op(family: &str, op: &str) -> Option<(&'static [&'static str], &'static str)> {\n    match (family, op) {\n",
        ),
    );
    for (fam, v) in &t {
        let Some(tys) = v.get("types") else { continue };
        let tys = strs(tys);
        match fam.as_str() {
            "int" => writeln!(out, "pub const INTS: [&str; {}] = {tys:?};", tys.len()).unwrap(),
            "float" => writeln!(out, "pub const FLOATS: [&str; {}] = {tys:?};", tys.len()).unwrap(),
            _ => {}
        }
        if fam != "int" {
            for ty in &tys {
                writeln!(family, "        {ty:?} => Some({fam:?}),").unwrap();
            }
        }
        for (op, s) in v["ops"].as_table().expect("ops is a table") {
            let (a, r) = op_sig(op, s);
            writeln!(
                ops,
                "        ({fam:?}, {op:?}) => Some((&{a:?} as &[&str], {r:?})),"
            )
            .unwrap();
            for ty in &tys {
                push(
                    format!("{op}_{ty}"),
                    (a.len(), if r == "self" { ty } else { &r }),
                );
            }
        }
    }
    for f in [&mut family, &mut ops] {
        f.push_str("        _ => None,\n    }\n}\n");
    }
    fs::write(
        out_dir.join("intrinsics.rs"),
        out + &special + &family + &ops,
    )
    .unwrap();
}

fn main() {
    let lib = Path::new(&env::var("CARGO_MANIFEST_DIR").unwrap()).join("lib");
    let mut all = Vec::new();
    for tier in Tier::ALL {
        let root = lib.join(tier.dir());
        files(&root, &root, tier, &mut all);
    }
    let refs: Vec<_> = all
        .iter()
        .map(|f| (f.module.as_str(), f.tier, f.src.as_str()))
        .collect();
    let bad = tiers::check(&refs);
    assert!(bad.is_empty(), "std tiers (R562):\n{}", bad.join("\n"));
    let mut yag: Vec<&File> = all.iter().filter(|f| f.path.ends_with(".yag")).collect();
    yag.sort_by(|a, b| a.module.cmp(&b.module));
    let mut sources = String::from("pub const SOURCES: &[(&str, &str)] = &[\n");
    let mut tier_rows = String::from("pub const TIERS: &[Tier] = &[\n");
    for f in &yag {
        writeln!(sources, "    ({:?}, include_str!({:?})),", f.module, f.path).unwrap();
        writeln!(tier_rows, "    Tier::{:?},", f.tier).unwrap();
    }
    let mut yn_sources = String::from("pub const YN_SOURCES: &[(&str, &str, &str)] = &[\n");
    let mut yn: Vec<&File> = all.iter().filter(|f| f.path.ends_with(".yn")).collect();
    yn.sort_by(|a, b| a.module.cmp(&b.module));
    for f in &yn {
        let file = format!("{}/{}.yn", f.tier.dir(), f.module.replace('.', "/"));
        writeln!(
            yn_sources,
            "    ({:?}, {file:?}, include_str!({:?})),",
            f.module, f.path
        )
        .unwrap();
    }
    let out_dir = Path::new(&env::var("OUT_DIR").unwrap()).to_owned();
    fs::write(
        out_dir.join("sources.rs"),
        sources + "];\n\n" + &tier_rows + "];\n\n" + &yn_sources + "];\n",
    )
    .unwrap();

    let (mut rows, mut caps, mut traits) = (Vec::new(), Vec::new(), Vec::new());
    for f in &yag {
        scan(&f.module, &f.src, &mut rows, &mut caps, &mut traits);
    }
    caps.sort();
    traits.sort();
    traits.dedup();
    scalars(&out_dir, &mut rows);
    rows.sort_by(|a, b| a.path.cmp(&b.path));
    let mut out = String::new();
    writeln!(out, "pub static ENTRIES: [Entry; {}] = [", rows.len()).unwrap();
    for r in &rows {
        let capability = r
            .capability
            .as_ref()
            .map_or_else(|| "None".into(), |t| format!("Some({t:?})"));
        writeln!(
            out,
            "    Entry {{ path: {:?}, sig: {:?}, min_args: {}, max_args: {}, effect: Effect::{}, capability: {capability}, fails: {}, callback: {}, shares: {} }},",
            r.path, r.sig, r.min, r.max, r.effect, r.fails, r.callback, r.shares
        )
        .unwrap();
    }
    writeln!(
        out,
        "];\n\n/// Ids by path, `.` spelled `_` and upper-cased.\npub mod id {{\n    use super::Id;"
    )
    .unwrap();
    for (i, r) in rows.iter().enumerate() {
        let c = r.path.replace('.', "_").to_uppercase();
        writeln!(out, "    pub const {c}: Id = Id({i});").unwrap();
    }
    writeln!(out, "}}").unwrap();
    writeln!(
        out,
        "\n/// The std capability traits, sorted.\npub static CAPABILITIES: [&str; {}] = {caps:?};",
        caps.len()
    )
    .unwrap();
    writeln!(
        out,
        "\n/// Every trait the std sources declare, sorted.\npub static TRAITS: [&str; {}] = {traits:?};",
        traits.len()
    )
    .unwrap();
    fs::write(out_dir.join("registry.rs"), out).unwrap();
    println!("cargo::rerun-if-changed=intrinsics.toml");
}
