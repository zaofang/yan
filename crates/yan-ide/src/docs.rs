//! The doc index of one module (18.9, R312, R314, R317): what `yan doc` renders as JSON, as the
//! agent view and as coverage. Signatures are Yan Agent text whatever the source surface (R312).

use std::collections::BTreeMap;

use serde::Serialize;
use yan_db::docs::DocIndex;
use yan_db::{Db, Front, SourceFile};
use yan_hir as h;

/// Bumped on any change to the JSON shape (R312).
pub const SCHEMA: u32 = 5;

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ModuleDocs {
    /// The module's dotted path under `src/`.
    pub module: String,
    pub file: String,
    pub doc: Option<Doc>,
    pub items: Vec<ItemDocs>,
    /// What `yan test` last found for each `ex` line and doc fence of the module, by test id
    /// (`m.f#ex1`, `m.T.f#fence2`, `m#fence1`); `None` until the verdict cache is read (RFC 0163).
    #[serde(skip_serializing_if = "Option::is_none")]
    pub examples: Option<BTreeMap<String, Check>>,
}

/// The verdict of one example for its current code, in `yan test`'s verdict names (RFC 0163).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Verdict {
    Pass,
    Fail,
    /// The deterministic step budget ran out (R309).
    Budget,
    /// The cache holds no verdict for the example's current code.
    Unchecked,
}

impl Verdict {
    pub fn name(self) -> &'static str {
        match self {
            Verdict::Pass => "pass",
            Verdict::Fail => "fail",
            Verdict::Budget => "budget",
            Verdict::Unchecked => "unchecked",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Check {
    pub verdict: Verdict,
    /// The panic kind of a failed example, as `yan test` reports it.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub panic: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ItemDocs {
    pub name: String,
    pub kind: &'static str,
    #[serde(rename = "pub")]
    pub public: bool,
    pub line: u32,
    /// The decorator and `def` lines, or the first line of any other item.
    pub signature: String,
    /// `pre`, `post`, `ex`, `decreases` and `cost` lines, in order.
    pub contracts: Vec<String>,
    /// A function's capabilities: `None` with no `uses` clause, empty for `uses none`.
    pub uses: Option<Vec<String>>,
    /// The types of a function's `fail` clause.
    pub fails: Vec<String>,
    /// The item's `@deprecated`, `@since`, `@non_exhaustive` and `@layout` lines (R314 facts).
    pub facts: Vec<String>,
    /// What an impl implements, for the relations of its trait and its type (R314).
    #[serde(rename = "impl")]
    pub impl_of: Option<ImplOf>,
    pub doc: Option<Doc>,
    /// The declaration whose doc `doc` is, when the item has none of its own (R1316).
    pub inherited_from: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct ImplOf {
    /// The trait's path as written.
    #[serde(rename = "trait")]
    pub trait_: String,
    /// The implementing type in Yan Agent spelling.
    #[serde(rename = "for")]
    pub for_ty: String,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Doc {
    pub summary: String,
    pub body: String,
    pub sections: Vec<Section>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Section {
    pub tag: &'static str,
    pub text: String,
    pub entries: Vec<Entry>,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Entry {
    pub name: String,
    pub text: String,
}

impl From<&h::doc::Doc> for Doc {
    fn from(d: &h::doc::Doc) -> Self {
        Doc {
            summary: d.summary.clone(),
            body: d.body.clone(),
            sections: d
                .sections
                .iter()
                .map(|s| Section {
                    tag: s.tag,
                    text: s.text.clone(),
                    entries: s
                        .entries
                        .iter()
                        .map(|e| Entry {
                            name: e.name.clone(),
                            text: e.text.clone(),
                        })
                        .collect(),
                })
                .collect(),
        }
    }
}

/// The doc index of `file`, a Yan Agent or Yan module named `module`.
pub fn index(db: &dyn Db, file: SourceFile, module: &str) -> Result<ModuleDocs, String> {
    let path = file.path(db).display().to_string();
    let m = match yan_db::front(db, file).as_ref().map_err(Clone::clone)? {
        Front::Hir(m, _) => m,
        Front::Stopped(_) => return Err(format!("{path} has errors; run `yan check`")),
        Front::Yir(_) => return Err(format!("{path}: `yan doc` reads Yan Agent and Yan")),
    };
    let index = yan_db::doc_index(db, file).as_ref();
    Ok(ModuleDocs {
        module: module.to_owned(),
        file: path,
        doc: index.and_then(|i| i.module.as_ref()).map(Doc::from),
        items: m.items.iter().filter_map(|it| item(it, index)).collect(),
        examples: None,
    })
}

fn item(it: &h::Item, index: Option<&DocIndex>) -> Option<ItemDocs> {
    use h::ItemKind as K;
    let kind = match &it.kind {
        K::Func(_) => "function",
        K::Lemma(_) => "lemma",
        K::Sub(_) => "subscript",
        K::Record(_) => "record",
        K::Type(_) => "type",
        K::Trait(_) => "trait",
        K::Impl(_) => "impl",
        K::Const { .. } => "const",
        K::Extern(_) => "extern",
        K::Verbatim(_) => return None,
    };
    let record = index.and_then(|i| i.of(it));
    let printed = yan_yag::print(&crate::single(&head(it)));
    let (mut signature, contracts) = crate::split_header(&crate::header(&printed));
    if matches!(it.kind, K::Record(_) | K::Trait(_)) {
        signature = members(&printed);
    }
    let (uses, fails) = match &it.kind {
        K::Func(f) | K::Lemma(f) | K::Sub(f) => (
            f.uses.as_ref().map(|_| yan_db::docs::uses(f)),
            yan_db::docs::fails(f),
        ),
        _ => (None, Vec::new()),
    };
    let facts = printed
        .lines()
        .take_while(|l| l.starts_with('@'))
        .filter(|l| {
            let name = l[1..].split(['(', ' ']).next().unwrap_or("");
            FACTS.contains(&name)
        })
        .map(str::to_owned)
        .collect();
    let impl_of = match &it.kind {
        K::Impl(i) => Some(ImplOf {
            trait_: i.trait_.join("."),
            for_ty: yan_yag::print_type(&i.for_ty),
        }),
        _ => None,
    };
    Some(ItemDocs {
        name: it.kind.name().to_owned(),
        kind,
        public: it.vis.is_pub(),
        line: it.span.line,
        signature,
        contracts,
        uses,
        fails,
        facts,
        impl_of,
        doc: record.map(|r| Doc::from(&r.doc)),
        inherited_from: record.and_then(|r| r.inherited_from.clone()),
    })
}

/// Decorators shown as facts on an item page (R314).
const FACTS: [&str; 4] = ["deprecated", "since", "non_exhaustive", "layout"];

/// `it` without body statements: the header is all the index prints, and a Yan body may hold
/// statements Yan Agent cannot spell.
fn head(it: &h::Item) -> h::Item {
    let mut it = it.clone();
    if let h::ItemKind::Func(f) | h::ItemKind::Lemma(f) | h::ItemKind::Sub(f) = &mut it.kind
        && let Some(b) = &mut f.body
    {
        b.stmts.clear();
    }
    it
}

/// A class or trait without its docs: the header, then each field and each method's `def` line.
fn members(printed: &str) -> String {
    let mut out = Vec::new();
    let mut in_doc = false;
    for l in printed.lines() {
        let t = l.trim_start();
        let indent = l.len() - t.len();
        if in_doc || t.starts_with("\"\"\"") || t.starts_with("#:") {
            let opens = t.starts_with("\"\"\"") && !in_doc;
            let closes = t.ends_with("\"\"\"") && (!opens || t.len() >= 6);
            in_doc = (in_doc || opens) && !closes;
        } else if indent == 0 && !t.is_empty() {
            out.push(l.to_owned());
        } else if indent == 4 {
            out.push(match l.strip_suffix(':') {
                Some(def) if t.starts_with("def ") => format!("{def}: ..."),
                _ => l.to_owned(),
            });
        }
    }
    out.join("\n")
}

/// The first line of an agent view that marks its `ex` lines (RFC 0163).
pub const MARKED: &str = "# An ex line passed yan test unless marked fail, budget or unchecked.";

/// The agent view (R312): each `pub` item's signature, summary and `ex` lines as Yan Agent text.
/// With the verdicts read, an `ex` line that did not pass ends in a comment naming its verdict,
/// and the view opens with `MARKED` (RFC 0163).
pub fn agent_view(modules: &[ModuleDocs]) -> String {
    let mut out = Vec::new();
    let mut marked = false;
    for m in modules {
        let items: Vec<&ItemDocs> = m.items.iter().filter(|i| i.public).collect();
        if items.is_empty() {
            continue;
        }
        let mut block = vec![format!("# module {}", m.module)];
        if let Some(d) = &m.doc {
            block.push(format!("# {}", d.summary));
        }
        for i in items {
            let mut lines: Vec<String> = i.signature.lines().map(str::to_owned).collect();
            let head = lines.iter().position(|l| !l.starts_with('@')).unwrap_or(0);
            let opens_block = lines[head].ends_with(':');
            if let Some(d) = i.doc.as_ref().filter(|d| !d.summary.is_empty()) {
                if opens_block {
                    let quoted = d.summary.replace("\"\"\"", "\\\"\\\"\\\"");
                    lines.insert(head + 1, format!("    \"\"\"{quoted}\"\"\""));
                } else {
                    lines.insert(0, format!("# {}", d.summary));
                }
            }
            for (k, c) in (1..).zip(i.contracts.iter().filter(|c| c.starts_with("ex "))) {
                lines.extend(c.lines().map(|l| format!("    {l}")));
                if let Some(checks) = &m.examples {
                    marked = true;
                    let id = format!("{}.{}#ex{k}", m.module, i.name);
                    let v = checks.get(&id).map_or(Verdict::Unchecked, |c| c.verdict);
                    if v != Verdict::Pass
                        && let Some(last) = lines.last_mut()
                    {
                        last.push_str(&format!("  # {}", v.name()));
                    }
                }
            }
            if opens_block && i.signature.lines().count() == head + 1 {
                lines.push("    ...".to_owned());
            }
            block.push(lines.join("\n"));
        }
        out.push(block.join("\n\n"));
    }
    let view = out.join("\n\n\n") + "\n";
    if marked {
        format!("{MARKED}\n\n{view}")
    } else {
        view
    }
}

/// `pub` items without a doc, as `module.name` in source order (R317).
pub fn undocumented(modules: &[ModuleDocs]) -> Vec<String> {
    modules
        .iter()
        .flat_map(|m| {
            m.items
                .iter()
                .filter(|i| i.public && i.kind != "impl")
                .filter(|i| i.doc.as_ref().is_none_or(|d| d.summary.is_empty()))
                .map(move |i| format!("{}.{}", m.module, i.name))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::Database;

    const SRC: &str = "\"\"\"Points.\"\"\"\n\npub def shift(p: int, d: int) -> int:\n    \"\"\"Moves a point. More.\n\n    Args:\n        p: the point\n    \"\"\"\n    ex shift(1, 2) == 3\n    return p + d\n\npub def bare() -> int:\n    return 1\n\ndef hidden() -> int:\n    return 2\n";

    fn docs() -> ModuleDocs {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("pts.yag"), SRC);
        index(&db, file, "pts").unwrap()
    }

    #[test]
    fn index_holds_signature_contracts_and_parsed_doc() {
        let m = docs();
        assert_eq!(m.doc.as_ref().unwrap().summary, "Points.");
        let f = &m.items[0];
        assert_eq!(f.signature, "pub def shift(p: int, d: int) -> int:");
        assert_eq!(f.contracts, ["ex shift(1, 2) == 3"]);
        let d = f.doc.as_ref().unwrap();
        assert_eq!(d.summary, "Moves a point.");
        assert_eq!(d.sections[0].entries[0].name, "p");
        assert!(!m.items[2].public);
    }

    #[test]
    fn agent_view_and_coverage() {
        let m = [docs()];
        assert_eq!(
            agent_view(&m),
            "# module pts\n\n# Points.\n\npub def shift(p: int, d: int) -> int:\n    \"\"\"Moves a point.\"\"\"\n    ex shift(1, 2) == 3\n    ...\n\npub def bare() -> int:\n    ...\n"
        );
        assert_eq!(undocumented(&m), ["pts.bare"]);
    }

    #[test]
    fn agent_view_marks_ex_lines_that_did_not_pass() {
        let mut m = docs();
        let check = |verdict, panic: Option<&str>| Check {
            verdict,
            panic: panic.map(str::to_owned),
        };
        let mut checks = BTreeMap::new();
        checks.insert("pts.shift#ex1".to_owned(), check(Verdict::Pass, None));
        m.examples = Some(checks.clone());
        let view = agent_view(std::slice::from_ref(&m));
        assert_eq!(
            view,
            format!("{MARKED}\n\n{}", agent_view(&[docs()])),
            "a passing line carries no mark"
        );
        checks.insert(
            "pts.shift#ex1".to_owned(),
            check(Verdict::Fail, Some("`shift(1, 2) == 3` does not hold")),
        );
        m.examples = Some(checks.clone());
        assert!(agent_view(std::slice::from_ref(&m)).contains("    ex shift(1, 2) == 3  # fail\n"));
        checks.insert("pts.shift#ex1".to_owned(), check(Verdict::Budget, None));
        m.examples = Some(checks);
        assert!(
            agent_view(std::slice::from_ref(&m)).contains("    ex shift(1, 2) == 3  # budget\n")
        );
        m.examples = Some(BTreeMap::new());
        assert!(
            agent_view(std::slice::from_ref(&m)).contains("    ex shift(1, 2) == 3  # unchecked\n")
        );
        let json = serde_json::to_value(&m).unwrap();
        assert_eq!(json["examples"], serde_json::json!({}));
        let json = serde_json::to_value(docs()).unwrap();
        assert!(json.get("examples").is_none());
        let fail = serde_json::to_value(check(Verdict::Fail, Some("boom"))).unwrap();
        assert_eq!(
            fail,
            serde_json::json!({"verdict": "fail", "panic": "boom"})
        );
    }

    #[test]
    fn agent_view_lists_fields_and_wrapped_examples() {
        let src = "pub class P:\n    \"\"\"A point.\"\"\"\n    x: int\n\npub type T = A() | B()\n\npub def f(p: P, q: P, r: P, s: P, t: P, u: P) -> int:\n    ex f(\n        P(x=1111111111), P(x=1111111111), P(x=1111111111), P(x=1111111111), P(x=1111111111), P(x=1111111111),\n    ) == 1\n    return p.x\n";
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("p.yag"), src);
        let m = index(&db, file, "p").unwrap();
        assert_eq!(m.items[0].signature, "pub class P:\n    x: int");
        let view = agent_view(&[m]);
        assert!(
            view.contains("pub class P:\n    \"\"\"A point.\"\"\"\n    x: int\n\npub type T"),
            "{view}"
        );
        assert!(
            view.contains("    ex f(\n        P(x=1111111111),\n"),
            "{view}"
        );
        assert!(view.contains("    ) == 1\n    ...\n"), "{view}");
    }
}
