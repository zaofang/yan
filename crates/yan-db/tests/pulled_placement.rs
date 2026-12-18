//! A diagnostic in an item a root copies from a sibling module is placed on the sibling's file and
//! lines, as the sibling reports it, never at line 1 of the root (R1475).

use std::path::{Path, PathBuf};

use yan_db::{Database, Package, Role};

const MANIFEST: &str = "package: Package = Package(name=\"@local/p\", version=\"0.1.0\", \
                        edition=\"next\", yan=\"1.x\", platform=\"cli\", capabilities=[\"io\"])\n";

fn builder(path: &Path, _: Option<&Path>) -> Vec<Package> {
    let Some(root) = path.ancestors().find(|d| d.join("package.yag").is_file()) else {
        return Vec::new();
    };
    let root: PathBuf = root.to_owned();
    vec![Package {
        name: Some("p".into()),
        role: Role::Root,
        workspace: root.clone(),
        manifest: Default::default(),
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

/// An error in the body of a copied `impl From` for a builtin type, whose lowered function name
/// carries no module of its own before #3799.
#[test]
fn an_error_in_a_copied_from_impl_is_placed_on_its_own_file() {
    yan_db::install_graph_builder(builder);
    let dir = tempfile::Builder::new().prefix("pulled").tempdir().unwrap();
    let root = dir.path();
    std::fs::write(root.join("package.yag"), MANIFEST).unwrap();
    std::fs::create_dir(root.join("src")).unwrap();
    let main = root.join("src/main.yn");
    let conv = root.join("src/conv.yn");
    std::fs::write(
        &main,
        "pub main() uses io =\n  io.print(str(conv.parse(3)))\n",
    )
    .unwrap();
    std::fs::write(
        &conv,
        "--- C.\npkg type Oops = { code: int }\n\nimpl From[Oops] for int\n  \
         convert(e: Oops) -> int = \"no\"\n\npkg parse(n: int) -> int = n\n",
    )
    .unwrap();
    let mut db = Database::new(false, false);
    let file = db.open(&main).unwrap();
    let d = yan_db::diagnostics(&db, file).as_ref().unwrap().clone();
    let home = db.open(&conv).unwrap();
    let own = yan_db::diagnostics(&db, home).as_ref().unwrap().clone();
    let conv = conv.display().to_string();
    assert!(d.iter().all(|x| x.file == conv), "{d:#?}");
    // `conv` reports the error itself; the root's copy does not report it again (#3882).
    assert!(d.iter().all(|x| x.code != "E201"), "{d:#?}");
    assert!(
        own.iter()
            .any(|x| x.code == "E201" && (x.span.line, x.span.col) == (5, 29)),
        "{own:#?}"
    );
}
