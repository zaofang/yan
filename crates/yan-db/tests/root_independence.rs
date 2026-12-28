//! RFC 0187 D2: an item's lowered Yan Core and its diagnostics do not depend on which module of its
//! package is elaborated as the root. Each fixture package is elaborated once per module: every
//! item a root copies from a sibling must lower as it does in its own module, and every
//! diagnostic a root reports on a sibling's file must be one the sibling reports itself. The
//! package's unit (D3) gives each file what its own root reports on it, record for record, unless
//! the unit stops (D4). A run of each root takes from the unit the program its own closure
//! elaborates (D3).

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use yan_db::{Database, Loaded, Package, Role};

const MANIFEST: &str = "package: Package = Package(\n    name=\"@local/p\",\n    version=\"0.1.0\",\n    \
                        edition=\"next\",\n    yan=\"1.x\",\n    platform=\"cli\",\n    \
                        capabilities=[\"io\"],\n)\n";

/// The package around `path`: the nearest directory with a `package.yag`, with its modules.
fn builder(path: &Path, _: Option<&Path>) -> Vec<Package> {
    let Some(root) = path.ancestors().find(|d| d.join("package.yag").is_file()) else {
        return Vec::new();
    };
    let root: PathBuf = root.to_owned();
    vec![Package {
        name: Some("p".into()),
        role: Role::Root,
        workspace: root.clone(),
        // The package consents to its own `ffi/` modules (12).
        manifest: yan_elab::Manifest {
            allow_ffi: vec!["p".into()],
            ..Default::default()
        },
        foreign: Default::default(),
        layout: Vec::new(),
        modules: yan_db::scan_layout(&root).0,
        deps: Vec::new(),
        dev_deps: Vec::new(),
        tools: Vec::new(),
        sub_item_lint: false,
        pins: Vec::new(),
        refused: Vec::new(),
        root,
    }]
}

/// Where the fixture file `rel` goes: under the package's `ffi/` directory when it names it, else
/// under `src/`.
fn source(root: &Path, rel: &str) -> PathBuf {
    if rel.starts_with("ffi/") {
        root.join(rel)
    } else {
        root.join("src").join(rel)
    }
}

/// The module the fixture file `rel` holds: `ffi.t` for `ffi/t.yn`.
fn module_of(rel: &str) -> String {
    rel.rsplit_once('.')
        .map_or(rel, |(m, _)| m)
        .replace('/', ".")
}

/// `text` with every `module.` qualifier that starts a name removed.
fn unqualified(text: &str, module: &str) -> String {
    let prefix = format!("{module}.");
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(&prefix) {
        let starts = rest[..i]
            .chars()
            .next_back()
            .is_none_or(|c| !(c.is_alphanumeric() || c == '_' || c == '.'));
        out.push_str(&rest[..i]);
        if !starts {
            out.push_str(&prefix);
        }
        rest = &rest[i + prefix.len()..];
    }
    out.push_str(rest);
    out
}

/// One item of `m` printed alone, without the module line and its own `pub`, with every name of the
/// package's `modules` unqualified: the form a copy and the original share. The fixtures give each
/// item a name no other module of the package uses.
fn item_text(m: &yan_core::ast::Module, i: usize, modules: &[String]) -> String {
    let one = yan_core::ast::Module {
        items: vec![m.items[i].clone()],
        ..m.clone()
    };
    let printed = yan_core::print(&one);
    let body = printed.split_once('\n').map_or("", |(_, b)| b).trim_start();
    modules.iter().fold(
        body.strip_prefix("pub ").unwrap_or(body).to_owned(),
        |t, m| unqualified(&t, m),
    )
}

/// The differences between roots in the package made of `files` (path under `src/`, text).
fn differences(files: &[(&str, &str)]) -> Vec<String> {
    differences_lines(files, false)
}

/// [`differences`]; with `unmoved`, a program's lines are compared in their own modules' lines,
/// for a root whose own closure leaves some lines of a copy unmoved.
fn differences_lines(files: &[(&str, &str)], unmoved: bool) -> Vec<String> {
    yan_db::install_graph_builder(builder);
    let dir = tempfile::Builder::new()
        .prefix("rootind")
        .tempdir()
        .unwrap();
    let root = dir.path();
    std::fs::write(root.join("package.yag"), MANIFEST).unwrap();
    std::fs::create_dir(root.join("src")).unwrap();
    for (rel, text) in files {
        let path = source(root, rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let module = module_of;
    let modules: Vec<String> = files.iter().map(|(rel, _)| module(rel)).collect();
    let mut db = Database::new(false, false);
    // (home module, item) to (root, text), and each root's diagnostics.
    let mut texts: BTreeMap<(String, String), Vec<(String, String)>> = BTreeMap::new();
    let mut diags = BTreeMap::new();
    let mut out = Vec::new();
    let mut stopped = Vec::new();
    for (rel, _) in files {
        let this = module(rel);
        let file = db.open(&source(root, rel)).unwrap();
        match yan_db::load(&db, file).as_ref().unwrap() {
            Loaded::Ready(m, _, _) => {
                for (i, h) in yan_core::hash::hash_module(m).unwrap().iter().enumerate() {
                    // A copy's key starts with its module's path, the longest that prefixes it.
                    let copied = modules
                        .iter()
                        .filter(|m| {
                            **m != this
                                && h.key
                                    .strip_prefix(m.as_str())
                                    .is_some_and(|r| r.starts_with('.'))
                        })
                        .max_by_key(|m| m.len());
                    let (home, name) = match copied {
                        Some(home) => (home.clone(), h.key[home.len() + 1..].to_owned()),
                        None => (this.clone(), h.key.clone()),
                    };
                    let text = item_text(m, i, &modules);
                    texts
                        .entry((home, name))
                        .or_default()
                        .push((this.clone(), text));
                }
            }
            Loaded::Stopped(d) => {
                stopped.push(this.clone());
                out.push(format!(
                    "root {this} stops: {:?}",
                    d.iter().map(|d| &d.code).collect::<Vec<_>>()
                ));
            }
        }
        let file_name = source(root, rel).display().to_string();
        let all = yan_db::module_diagnostics(&db, file).as_ref().unwrap();
        // The unit's report of the file is the file's own root's, on the file itself (D3).
        let own: Vec<_> = all
            .iter()
            .filter(|d| d.file == file_name)
            .cloned()
            .collect();
        match yan_db::unit_diagnostics(&db, file).unwrap() {
            Some(unit) if unit != own => out.push(format!(
                "the unit reports on {this}:\n{unit:#?}\nits own root:\n{own:#?}"
            )),
            Some(_) => {}
            None => out.push(format!("the unit of {this} stops")),
        }
        let d: Vec<(String, String, String, u32, u32, String)> = all
            .iter()
            .map(|d| {
                (
                    d.file.clone(),
                    d.code.clone(),
                    d.item.clone(),
                    d.span.line,
                    d.span.col,
                    d.message.clone(),
                )
            })
            .collect();
        diags.insert(file_name, (this, d));
    }
    for ((home, name), seen) in &texts {
        let Some((_, own)) = seen.iter().find(|(r, _)| r == home) else {
            continue;
        };
        for (r, text) in seen {
            if text != own {
                out.push(format!(
                    "{home}.{name} from root {r}:\n{text}\nin its own module:\n{own}"
                ));
            }
        }
    }
    // A run of each root takes its program from a unit, the package's when the root reaches every
    // module of it, or its closure's (D3): item for item, line for line and trivia for trivia
    // what its own closure elaborates.
    for (rel, _) in files {
        let path = source(root, rel);
        let mut closure = Database::new(false, false);
        closure.check_named(std::slice::from_ref(&path));
        for (scope, db) in [("package", &mut db), ("closure", &mut closure)] {
            let file = db.open(&path).unwrap();
            out.extend(program_differences(
                db,
                file,
                &format!("{} ({scope})", module(rel)),
                unmoved,
            ));
        }
    }
    // The modules each root's link reads, directly or through each other.
    let mut reach: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (rel, _) in files {
        let file = db.open(&source(root, rel)).unwrap();
        let named = yan_db::named_modules(&db, file)
            .iter()
            .map(|f| {
                let path = f.path(&db);
                files
                    .iter()
                    .find(|(r, _)| source(root, r) == *path)
                    .map_or_else(
                        || module(&path.file_name().unwrap().to_string_lossy()),
                        |(r, _)| module(r),
                    )
            })
            .collect();
        reach.insert(module(rel), named);
    }
    let reaches = |from: &str, to: &str| reach.get(from).is_some_and(|n| n.iter().any(|m| m == to));
    // Nothing is lost: a root reports each diagnostic its own module reports on an item the root
    // copies, so the unit, which copies every item, reports each once. A module that reaches the
    // root names the root's items as the root does not, and is its copies' one report.
    let of = |root: &str| {
        diags
            .iter()
            .find(|(_, (r, _))| r == root)
            .map(|(f, (_, d))| (f.as_str(), d.as_slice()))
    };
    for ((home, name), seen) in &texts {
        let Some((file, own)) = of(home) else {
            continue;
        };
        let qualified = format!("{home}.{name}");
        let is_item = |x: &&(String, String, String, u32, u32, String)| {
            x.0 == file && (&x.2 == name || x.2 == qualified)
        };
        // A module that stops with an error in the item is the one report of its copies (#3858).
        if stopped.contains(home) && own.iter().filter(is_item).any(|x| x.1.starts_with('E')) {
            continue;
        }
        for x in own.iter().filter(is_item) {
            for (r, _) in seen.iter().filter(|(r, _)| r != home && !reaches(home, r)) {
                if !of(r).is_some_and(|(_, d)| d.contains(x)) {
                    out.push(format!(
                        "root {r} copies {qualified} and does not report {x:?}"
                    ));
                }
            }
        }
    }
    for (file, (r, d)) in &diags {
        for x in d.iter().filter(|x| &x.0 != file) {
            let home = diags
                .get(&x.0)
                .map(|(_, d)| d.as_slice())
                .unwrap_or_default();
            if !home.contains(x) {
                out.push(format!(
                    "root {r} reports {x:?}, which its own module does not"
                ));
            }
        }
    }
    out
}

/// How the program a run of `file` takes from its unit differs from the one its own closure
/// elaborates, `root` naming it; nothing when the unit gives none.
fn program_differences(
    db: &Database,
    file: yan_db::SourceFile,
    root: &str,
    unmoved: bool,
) -> Vec<String> {
    let Some(Loaded::Ready(u, ut, _)) = yan_db::unit_loaded(db, file).as_ref().unwrap() else {
        return Vec::new();
    };
    let Loaded::Ready(m, t, _) = yan_db::load(db, file).as_ref().unwrap() else {
        return vec![format!(
            "root {root} runs the unit's program, and its own closure stops"
        )];
    };
    // `line: N` as N in its own module's lines.
    let own_lines = |text: String| -> String {
        if !unmoved {
            return text;
        }
        let mut out = String::new();
        let mut rest = text.as_str();
        while let Some(i) = rest.find("line: ") {
            let (head, tail) = rest.split_at(i + "line: ".len());
            out.push_str(head);
            let digits = tail.bytes().take_while(u8::is_ascii_digit).count();
            let n: u64 = tail[..digits].parse().unwrap_or(0);
            out.push_str(&(n % u64::from(yan_diag::PULLED)).to_string());
            rest = &tail[digits..];
        }
        out.push_str(rest);
        out
    };
    let items = |m: &yan_core::ast::Module| {
        let mut v: Vec<String> = m
            .items
            .iter()
            .map(|it| own_lines(format!("{it:#?}")))
            .collect();
        v.sort();
        v
    };
    let (a, b) = (items(u), items(m));
    let mut out = Vec::new();
    if (&u.path, &u.header) != (&m.path, &m.header) {
        out.push(format!(
            "root {root}: the unit's program is module {:?}, its own {:?}",
            u.path, m.path
        ));
    }
    for x in a.iter().filter(|x| !b.contains(x)) {
        out.push(format!("root {root}: only the unit's program has\n{x}"));
    }
    for x in b.iter().filter(|x| !a.contains(x)) {
        out.push(format!("root {root}: only its own closure has\n{x}"));
    }
    // The unit's text has no module docstring of its own: a run reads no comment.
    let doc = match yan_db::front(db, file).as_ref().unwrap() {
        yan_db::Front::Hir(h, _) => h.doc.as_ref().map(|d| d.text.clone()),
        _ => None,
    };
    let mut t = t.clone();
    t.retain(|_, path, x| {
        !(path.is_empty()
            && matches!(x, yan_surface::Trivia::Comment { text, attach: yan_surface::Attach::Leading }
                if Some(text) == doc.as_ref()))
    });
    let t = &t;
    if ut != t {
        let entries = |t: &yan_surface::TriviaTable| -> Vec<String> {
            t.entries().map(|e| format!("{e:?}")).collect()
        };
        let names = |m: &yan_core::ast::Module, t: &yan_surface::TriviaTable| -> Vec<String> {
            let mut v: Vec<String> = yan_core::hash::hash_module(m)
                .unwrap()
                .iter()
                .map(|h| {
                    let id = h.identity.to_string();
                    let ns: Vec<&str> = (0..).map_while(|k| t.name(&id, k)).collect();
                    format!("{} {} {ns:?}", h.key, t.has_names(&id))
                })
                .collect();
            v.sort();
            v
        };
        let (ea, eb) = (entries(ut), entries(t));
        let (na, nb) = (names(u, ut), names(m, t));
        let only = |a: &[String], b: &[String]| -> Vec<String> {
            a.iter().filter(|x| !b.contains(x)).cloned().collect()
        };
        out.push(format!(
            "root {root}: the unit's program has other trivia: only the unit's {:?} {:?}, only its \
             own closure's {:?} {:?}",
            only(&ea, &eb),
            only(&na, &nb),
            only(&eb, &ea),
            only(&nb, &na)
        ));
    }
    out
}

fn assert_independent(files: &[(&str, &str)]) {
    assert_independent_stopping(files, &[]);
}

/// [`assert_independent`] for a package whose modules `stops` stop with errors of their own.
fn assert_independent_stopping(files: &[(&str, &str)], stops: &[&str]) {
    let d: Vec<_> = differences(files)
        .into_iter()
        .filter(|d| {
            !stops
                .iter()
                .any(|m| d.starts_with(&format!("root {m} stops: ")))
                // A module that stops stops its unit, and each module falls back to its own root.
                && !(!stops.is_empty() && d.starts_with("the unit of "))
        })
        .collect();
    assert!(d.is_empty(), "{}", d.join("\n\n"));
}

/// [`assert_independent`] for a package with `ffi/` modules, which the unit does not take (its
/// modules are the package's source modules), so its roots are compared with each other only.
fn assert_independent_without_unit(files: &[(&str, &str)]) {
    let d: Vec<_> = differences(files)
        .into_iter()
        .filter(|d| !d.starts_with("the unit of "))
        .collect();
    assert!(d.is_empty(), "{}", d.join("\n\n"));
}

#[test]
fn a_yn_module_and_a_warning_reached_from_two_roots() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(f\"{m1.h([1, 2])} {m2.k(3)}\")\n",
        ),
        (
            "m1.yag",
            "\"\"\"Module 1.\"\"\"\n\npub def g(x: int) -> int:\n    \"\"\"G.\"\"\"\n    y = 1\n    \
             return x\n\npub def h(xs: list[int]) -> int:\n    \"\"\"H.\"\"\"\n    return g(len(xs)) + \
             m2.k(1)\n",
        ),
        (
            "m2.yn",
            "--- Module 2.\n\n--- K.\npub k(x: int) -> int =\n  ex k(1) == 2\n  x + 1\n",
        ),
    ]);
}

#[test]
fn a_name_an_attribute_adds_written_bare_in_its_module() {
    let main = [
        "@attribute",
        "listed(d: DeclInfo) -> List[Decl] =",
        "  match d.subject",
        "    Type(ty:) -> [meta.const_item(\"facts\", \"hello\")]",
        "    _ -> []",
        "",
        "@listed",
        "type Pair = { a: int }",
        "",
        "pub main() uses io =",
        "  io.print(facts)",
        "  io.print(b.say())",
        "",
    ]
    .join("\n");
    assert_independent(&[
        ("main.yn", &main),
        ("b.yn", "--- B.\npkg say() -> str = \"b\"\n"),
    ]);
}

#[test]
fn a_derived_block_of_a_sibling_trait_run_at_stage_0() {
    let main = [
        "@derive(traits.Describe)",
        "pkg type Mine = { pub a: int, pkg b: int, c: int }",
        "",
        "pub main() uses io =",
        "  io.print(Mine(a: 1, b: 2, c: 3).describe())",
        "",
    ]
    .join("\n");
    let traits = [
        "--- Describe.",
        "pub trait Describe",
        "  describe(self) -> str",
        "  derived",
        "    describe(self) -> str =",
        "      var out = prefix()",
        "      #for f in fields(meta.info(Self))",
        "        out = out + \" \" + f.name",
        "      out",
        "",
        "prefix() -> str = \"fields:\"",
        "",
        "fields(i: TypeInfo) -> List[FieldInfo] =",
        "  match i",
        "    Record(info:) -> info.fields",
        "    _ -> []",
        "",
    ]
    .join("\n");
    assert_independent(&[("main.yn", &main), ("traits.yn", &traits)]);
}

#[test]
fn a_module_cycle() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(a.even(4))\n",
        ),
        (
            "a.yag",
            "\"\"\"A.\"\"\"\n\npub def even(n: int) -> bool:\n    \"\"\"Even.\"\"\"\n    if n == 0:\n        \
             return True\n    return b.odd(n - 1)\n",
        ),
        (
            "b.yag",
            "\"\"\"B.\"\"\"\n\npub def odd(n: int) -> bool:\n    \"\"\"Odd.\"\"\"\n    if n == 0:\n        \
             return False\n    return a.even(n - 1)\n",
        ),
    ]);
}

#[test]
fn generics_and_nat_parameters_across_modules() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(g.one(g.mk[3](1)))\n    \
             io.print(g.count([1, 2]))\n    io.print(g.count([\"a\"]))\n",
        ),
        (
            "g.yag",
            "\"\"\"G.\"\"\"\n\npub class Grid[n: Nat, T]:\n    \"\"\"A grid.\"\"\"\n    xs: list[T]\n\n\
             pub def mk[n: Nat](x: int) -> Grid[n, int]:\n    \"\"\"Make.\"\"\"\n    return Grid(xs=[x])\n\n\
             pub def one(gr: Grid[3, int]) -> int:\n    \"\"\"One.\"\"\"\n    return gr.xs[0]\n\n\
             pub def count[T](xs: list[T]) -> int:\n    \"\"\"Count.\"\"\"\n    return len(xs)\n",
        ),
    ]);
}

#[test]
fn a_constant_failure_and_capabilities_across_modules() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    r = m1.run(2) else e -> 0\n    io.print(r)\n",
        ),
        (
            "m1.yag",
            "\"\"\"M1.\"\"\"\n\nlimit: int = 3\n\ndef helper(n: int) -> int fail str:\n    \"\"\"Helper.\"\"\"\n    if n > limit:\n        fail \"big\"\n    return n\n\ndef say(n: int) uses io:\n    \"\"\"Say.\"\"\"\n    io.print(n)\n\npub def run(n: int) -> int fail str uses io:\n    \"\"\"Run.\"\"\"\n    say(n)\n    return helper(n)?\n",
        ),
    ]);
}

#[test]
fn a_capability_error_reached_from_another_root() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    r = m1.run(2) else e -> 0\n    io.print(r)\n",
        ),
        (
            "m1.yag",
            "\"\"\"M1.\"\"\"\n\nlimit: int = 3\n\ndef helper(n: int) -> int fail str:\n    \"\"\"Helper.\"\"\"\n    if n > limit:\n        fail \"big\"\n    return n\n\ndef say(n: int):\n    \"\"\"Say.\"\"\"\n    io.print(n)\n\npub def run(n: int) -> int fail str uses io:\n    \"\"\"Run.\"\"\"\n    say(n)\n    return helper(n)?\n",
        ),
    ]);
}

/// A root's own closure lowers a copy's use of its module's free subscript at the subscript's own
/// lines, not moved down as the copy's other lines are; the unit's program has them moved.
#[test]
fn a_free_subscript_used_by_a_copied_item() {
    let d = differences_lines(&FREE_SUBSCRIPT, true);
    assert!(d.is_empty(), "{}", d.join("\n\n"));
}

const FREE_SUBSCRIPT: [(&str, &str); 4] = [
    (
        "main.yag",
        "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(b.first(3))\n",
    ),
    (
        "a.yn",
        "--- A.\n\n--- A box.\npub type Box = { v: int }\n\n--- Make.\npub mk(n: int) -> Box =\n  \
             ex mk(1).v == 1\n  Box(v: n)\n\nsub at(self: Box, k: int) -> int =\n  yield self.v\n\n\
             --- Get.\npub get(bx: Box) -> int =\n  ex get(mk(2)) == 2\n  bx.at(0)\n\n\
             lemma quiet(n: int) =\n  post n + 0 == n\n  assert n + 0 == n\n\n\
             lonely(n: int) -> int =\n  let y = 1\n  n\n",
    ),
    (
        "b.yn",
        "--- B.\n\n--- First.\npub first(n: int) -> int =\n  ex first(1) == 1\n  a.get(a.mk(n))\n",
    ),
    (
        "c.yag",
        "\"\"\"C.\"\"\"\n\ndef lonely(n: int) -> int:\n    \"\"\"Lonely.\"\"\"\n    io.print(n)\n    return n\n",
    ),
];

#[test]
fn a_lenient_yag_item_copied_into_a_yn_root() {
    assert_independent(&[
        (
            "main.yn",
            "--- Entry.\nmain() uses io =\n  io.print(p.parse(\"123\"))\n",
        ),
        (
            "p.yag",
            "\"\"\"P.\"\"\"\n\npub def parse(s: str) -> int:\n    \"\"\"Parse.\"\"\"\n    return int(s)\n",
        ),
    ]);
}

/// A template is lowered per instance with its own module's options, whichever module
/// instantiates it (#3505 item 1): its `unsafe` block is ffi code from a root outside `ffi/`. The
/// root does not copy `two`, whose instance would otherwise be the one both lower.
#[test]
fn a_template_of_an_ffi_module_instantiated_from_another() {
    assert_independent_without_unit(&[
        (
            "main.yn",
            "--- Entry.\nmain() uses io =\n  io.print(ffi.t.k[2]())\n",
        ),
        (
            "ffi/t.yn",
            "--- T.\n\n--- K.\npub k[n: Nat]() -> int =\n  unsafe  -- safety: the block yields a \
             constant and touches no memory (6.8: values valid for their type)\n    n + 1\n\n\
             --- Two.\npub two() -> int =\n  ex two() == 3\n  k[2]()\n",
        ),
    ]);
}

/// A copied impl's methods are lowered with its own module's options (#3505 item 2): a `.yag`
/// method's `int(s)` takes the lenient reading under a `.yn` root.
#[test]
fn a_lenient_yag_impl_copied_into_a_yn_root() {
    assert_independent(&[
        (
            "main.yn",
            "--- Entry.\nmain() uses io =\n  io.print(p.mk(1).parse(\"122\"))\n",
        ),
        (
            "p.yag",
            "\"\"\"P.\"\"\"\n\npub trait Parse:\n    \"\"\"Parse.\"\"\"\n    def parse(self: Self, s: str) \
             -> int: ...\n\npub class Reader:\n    \"\"\"Reader.\"\"\"\n    base: int\n\npub def mk(b: int) \
             -> Reader:\n    \"\"\"Make.\"\"\"\n    return Reader(base=b)\n\nimpl Parse for Reader:\n    \
             def parse(self: Self, s: str) -> int:\n        return int(s) + self.base\n",
        ),
    ]);
}

/// A default body a `.yag` trait gives an impl of a `.yn` root is the trait's module's code, and
/// takes its lenient `int(s)`.
#[test]
fn a_lenient_yag_default_body_inherited_by_a_yn_impl() {
    assert_independent(&[
        (
            "main.yn",
            "--- Entry.\n\n--- R.\npub type R = { b: int }\n\nimpl p.Parse for R\n  base(self) -> int = \
             self.b\n\nmain() uses io =\n  io.print(R(b: 1).parse(\"122\"))\n",
        ),
        (
            "p.yag",
            "\"\"\"P.\"\"\"\n\npub trait Parse:\n    \"\"\"Parse.\"\"\"\n    def base(self: Self) -> int: \
             ...\n    def parse(self: Self, s: str) -> int:\n        return int(s) + self.base()\n",
        ),
    ]);
}

#[test]
fn an_elaboration_error_in_a_copied_item() {
    assert_independent_stopping(
        &[
            (
                "main.yag",
                "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(m1.ok(2))\n",
            ),
            (
                "m1.yag",
                "\"\"\"M1.\"\"\"\n\npub def ok(n: int) -> int:\n    \"\"\"Ok.\"\"\"\n    return bad(n)\n\n\
             def bad(n: int) -> int:\n    \"\"\"Bad.\"\"\"\n    return nothere(n)\n",
            ),
        ],
        &["m1"],
    );
}

#[test]
fn a_warning_in_a_module_cycle() {
    assert_independent(&[
        (
            "main.yag",
            "\"\"\"Entry point.\"\"\"\n\npub def main() uses io:\n    io.print(a.even(4))\n",
        ),
        (
            "a.yag",
            "\"\"\"A.\"\"\"\n\npub def even(n: int) -> bool:\n    \"\"\"Even.\"\"\"\n    y = 1\n    if n == 0:\n        \
             return True\n    return b.odd(n - 1)\n\npub def num(s: str) -> int:\n    \"\"\"Num.\"\"\"\n    \
             return int(s)\n",
        ),
        (
            "b.yag",
            "\"\"\"B.\"\"\"\n\npub def odd(n: int) -> bool:\n    \"\"\"Odd.\"\"\"\n    if n == a.num(\"0\"):\n        \
             return False\n    return a.even(n - 1)\n",
        ),
    ]);
}

#[test]
fn an_attribute_function_of_a_yag_module_applied_in_a_yn_root() {
    assert_independent_stopping(
        &[
            (
                "main.yn",
                "--- Entry.\n\n--- Tagged.\n@m1.tag\npub type Box = { v: int }\n\nmain() uses io =\n  \
                 io.print(1)\n",
            ),
            (
                "m1.yag",
                "\"\"\"M1.\"\"\"\n\n@attribute\npub def tag(d: DeclInfo) -> list[Decl]:\n    \"\"\"Tag.\"\"\"\n    \
                 return [meta.const_item(d.name + \"_n\", 1)]\n",
            ),
        ],
        &["m1"],
    );
}

/// A run of a root takes its program from the unit, unless the unit's stage 0 reflected on
/// declarations, where a run elaborates its own closure (#3461).
#[test]
fn a_run_takes_its_program_from_the_unit() {
    let runs = |files: &[(&str, &str)]| {
        yan_db::install_graph_builder(builder);
        let dir = tempfile::Builder::new()
            .prefix("unitrun")
            .tempdir()
            .unwrap();
        std::fs::write(dir.path().join("package.yag"), MANIFEST).unwrap();
        std::fs::create_dir(dir.path().join("src")).unwrap();
        for (rel, text) in files {
            std::fs::write(dir.path().join("src").join(rel), text).unwrap();
        }
        let main = dir.path().join("src").join(files[0].0);
        let mut db = Database::new(false, false);
        db.check_named(std::slice::from_ref(&main));
        let f = db.open(&main).unwrap();
        yan_db::unit_program(&db, f).as_ref().unwrap().is_some()
    };
    let shapes = "--- Shapes.\npub type Shape = Circle(r: int) | Square(s: int)\n\n--- Area.\npub area(s: Shape) -> int =\n  match s\n    Circle(r:) -> 3 * r * r\n    Square(s:) -> s * s\n";
    let main = "pub main() uses io =\n  io.print(\"\\(shapes.area(shapes.Circle(r: 2)))\")\n";
    assert!(runs(&[("main.yn", main), ("shapes.yn", shapes)]));
    let reflects = "name(t: Type) -> str =\n  match meta.info(t)\n    Sum(info:) -> info.name\n    _ -> \"?\"\n\nlet shown: str = #name(shapes.Shape)\n\npub main() uses io =\n  io.print(shown)\n";
    assert!(!runs(&[("main.yn", reflects), ("shapes.yn", shapes)]));
}
