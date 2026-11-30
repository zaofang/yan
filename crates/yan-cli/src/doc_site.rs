//! The static HTML site of `yan doc` (R312, R314): a package page, one page per module, an offline
//! search index and `llms.txt`, all from the doc index.

use std::collections::HashMap;
use std::path::Path;

use pulldown_cmark::{BrokenLink, CowStr, Event, Options, Parser};
use yan_ide::docs::{self, Doc, ItemDocs, ModuleDocs};

const STYLE: &str = include_str!("doc_site.css");
const SEARCH: &str = include_str!("doc_site.js");

/// Writes the site into `out`, which is created if missing.
pub fn write(modules: &[ModuleDocs], out: &Path) -> Result<(), String> {
    let shown: Vec<&ModuleDocs> = modules
        .iter()
        .filter(|m| m.doc.is_some() || m.items.iter().any(|i| i.public))
        .collect();
    let targets = targets(&shown);
    let mut files: Vec<(String, String)> = vec![
        ("style.css".into(), STYLE.into()),
        ("search.js".into(), search_index(&shown) + SEARCH),
        ("llms.txt".into(), docs::agent_view(modules)),
        ("index.html".into(), package_page(&shown)),
    ];
    for m in &shown {
        files.push((page(&m.module), module_page(m, &targets)));
    }
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    for (name, text) in files {
        let path = out.join(name);
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn page(module: &str) -> String {
    format!("{module}.html")
}

fn public(m: &ModuleDocs) -> impl Iterator<Item = &ItemDocs> {
    m.items.iter().filter(|i| i.public)
}

/// Link targets of item links (R310): `name` within its module, `module.name` from anywhere.
fn targets(modules: &[&ModuleDocs]) -> HashMap<String, String> {
    let mut out = HashMap::new();
    for m in modules {
        for i in public(m) {
            out.insert(
                format!("{}.{}", m.module, i.name),
                format!("{}#{}", page(&m.module), i.name),
            );
        }
        out.insert(m.module.clone(), page(&m.module));
    }
    out
}

fn shell(title: &str, body: &str) -> String {
    format!(
        "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
         <title>{}</title>\n<link rel=\"stylesheet\" href=\"style.css\">\n</head>\n<body>\n\
         <nav><a href=\"index.html\">Package</a><input id=\"q\" type=\"search\" \
         placeholder=\"Search\" aria-label=\"Search\"><ul id=\"hits\"></ul></nav>\n\
         <main>\n{body}</main>\n<script src=\"search.js\"></script>\n</body>\n</html>\n",
        escape(title)
    )
}

/// The package page (R314): its modules with their summaries, and the union of the capabilities
/// of its `pub` items.
fn package_page(modules: &[&ModuleDocs]) -> String {
    let mut caps: Vec<&str> = modules
        .iter()
        .flat_map(|m| public(m))
        .flat_map(|i| i.uses.iter().flatten())
        .map(String::as_str)
        .collect();
    caps.sort_unstable();
    caps.dedup();
    let mut body = String::from("<h1>Package</h1>\n");
    if !caps.is_empty() {
        body += &format!("<p class=\"badges\">{}</p>\n", badges(&caps, "uses"));
    }
    body += "<table class=\"modules\">\n";
    for m in modules {
        let summary = m.doc.as_ref().map_or("", |d| d.summary.as_str());
        body += &format!(
            "<tr><td><a href=\"{}\">{}</a></td><td>{}</td></tr>\n",
            page(&m.module),
            escape(&m.module),
            escape(summary)
        );
    }
    body += "</table>\n";
    shell("Package", &body)
}

fn module_page(m: &ModuleDocs, targets: &HashMap<String, String>) -> String {
    let mut body = format!("<h1>module {}</h1>\n", escape(&m.module));
    if let Some(d) = &m.doc {
        body += &markdown(&d.body, &m.module, targets);
    }
    for i in public(m) {
        body += &item(m, i, targets);
    }
    shell(&format!("module {}", m.module), &body)
}

/// One item in the order of R314: signature, badges, doc, `pre` and `post`, examples, tagged
/// sections, facts.
fn item(m: &ModuleDocs, i: &ItemDocs, targets: &HashMap<String, String>) -> String {
    let id = escape(&i.name);
    let mut out = format!(
        "<section class=\"item\" id=\"{id}\">\n<h2><a href=\"#{id}\">{id}</a> <span class=\"kind\">{}</span></h2>\n<pre class=\"sig\"><code>{}</code></pre>\n",
        i.kind,
        escape(&i.signature)
    );
    let mut b = String::new();
    match i.uses.as_deref() {
        Some([]) => b += "<span class=\"badge\">pure</span>",
        Some(caps) => b += &badges(caps, "uses"),
        None => {}
    }
    b += &badges(&i.fails, "fail");
    if !b.is_empty() {
        out += &format!("<p class=\"badges\">{b}</p>\n");
    }
    let doc: Option<&Doc> = i.doc.as_ref();
    if let Some(d) = doc {
        out += &markdown(&d.body, &m.module, targets);
    }
    let contracts = |words: &[&str]| -> Vec<&str> {
        i.contracts
            .iter()
            .filter(|c| words.iter().any(|w| c.starts_with(w)))
            .map(String::as_str)
            .collect()
    };
    let conditions = contracts(&["pre ", "post "]);
    if !conditions.is_empty() {
        out += &format!(
            "<pre class=\"contracts\"><code>{}</code></pre>\n",
            escape(&conditions.join("\n"))
        );
    }
    let examples = contracts(&["ex "]);
    if !examples.is_empty() {
        let lines: Vec<&str> = examples.iter().map(|e| &e[3..]).collect();
        out += &format!(
            "<h3>Examples</h3>\n<pre class=\"examples\"><code>{}</code></pre>\n",
            escape(&lines.join("\n"))
        );
    }
    for s in doc.iter().flat_map(|d| &d.sections) {
        out += &format!("<h3>{}</h3>\n", s.tag);
        if s.entries.is_empty() {
            out += &markdown(&s.text, &m.module, targets);
        } else {
            out += "<table class=\"entries\">\n";
            for e in &s.entries {
                out += &format!(
                    "<tr><td><code>{}</code></td><td>{}</td></tr>\n",
                    escape(&e.name),
                    inline(&markdown(&e.text, &m.module, targets))
                );
            }
            out += "</table>\n";
        }
    }
    out += &format!(
        "<p class=\"facts\">{}:{}</p>\n</section>\n",
        escape(&m.file),
        i.line
    );
    out
}

fn badges(names: &[impl AsRef<str>], word: &str) -> String {
    names
        .iter()
        .map(|n| {
            format!(
                "<span class=\"badge {word}\">{word} {}</span>",
                escape(n.as_ref())
            )
        })
        .collect()
}

/// CommonMark with GFM tables (R310). Item links resolve against `targets`, first in the
/// module's own scope; raw HTML is shown as text, since a doc is not trusted markup.
fn markdown(text: &str, module: &str, targets: &HashMap<String, String>) -> String {
    let mut resolve = |link: BrokenLink| {
        let name = link.reference.trim_matches('`');
        targets
            .get(&format!("{module}.{name}"))
            .or_else(|| targets.get(name))
            .map(|url| (CowStr::from(url.clone()), CowStr::from(String::new())))
    };
    let parser =
        Parser::new_with_broken_link_callback(text, Options::ENABLE_TABLES, Some(&mut resolve))
            .map(|e| match e {
                Event::Html(h) | Event::InlineHtml(h) => Event::Text(h),
                e => e,
            });
    let mut out = String::new();
    pulldown_cmark::html::push_html(&mut out, parser);
    out
}

/// A one-paragraph rendering without its `<p>` wrapper, for a table cell.
fn inline(html: &str) -> &str {
    let t = html.trim();
    t.strip_prefix("<p>")
        .and_then(|t| t.strip_suffix("</p>"))
        .filter(|t| !t.contains("<p>"))
        .unwrap_or(t)
}

/// The search index as a script, so the site searches offline from `file://` (R312).
fn search_index(modules: &[&ModuleDocs]) -> String {
    let entries: Vec<serde_json::Value> = modules
        .iter()
        .flat_map(|m| {
            let module = serde_json::json!({
                "name": m.module,
                "kind": "module",
                "summary": m.doc.as_ref().map_or("", |d| d.summary.as_str()),
                "url": page(&m.module),
            });
            std::iter::once(module).chain(public(m).map(|i| {
                serde_json::json!({
                    "name": format!("{}.{}", m.module, i.name),
                    "kind": i.kind,
                    "summary": i.doc.as_ref().map_or("", |d| d.summary.as_str()),
                    "url": format!("{}#{}", page(&m.module), i.name),
                })
            }))
        })
        .collect();
    format!(
        "const YAN_INDEX = {};\n",
        serde_json::to_string(&entries).unwrap_or_else(|_| "[]".into())
    )
}

fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for c in s.chars() {
        match c {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            _ => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn site_has_pages_search_and_llms_txt() {
        let dir = std::env::temp_dir().join(format!("yan-site-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("pts.yag"),
            "\"\"\"Points.\"\"\"\n\npub def shift(p: int, d: int) -> int uses none:\n    \"\"\"Moves a point. See [unshift] and <b>x</b>.\n\n    Args:\n        p: the point\n    \"\"\"\n    ex shift(1, 2) == 3\n    return p + d\n\npub def unshift(p: int) -> int uses none:\n    \"\"\"Moves back.\"\"\"\n    return p\n\ndef hidden() -> int:\n    return 2\n",
        )
        .unwrap();
        let modules = crate::doc::index(&dir).unwrap();
        let out = dir.join("site");
        write(&modules, &out).unwrap();
        let page = std::fs::read_to_string(out.join("pts.html")).unwrap();
        assert!(page.contains("<section class=\"item\" id=\"shift\">"));
        assert!(page.contains("<span class=\"badge\">pure</span>"));
        assert!(
            page.contains("<a href=\"pts.html#unshift\">unshift</a>"),
            "{page}"
        );
        assert!(page.contains("&lt;b&gt;x&lt;/b&gt;"), "{page}");
        assert!(
            page.contains("<td><code>p</code></td><td>the point</td>"),
            "{page}"
        );
        assert!(page.contains("shift(1, 2) == 3"));
        assert!(!page.contains("hidden"));
        let search = std::fs::read_to_string(out.join("search.js")).unwrap();
        assert!(search.contains("\"pts.shift\""));
        assert!(
            std::fs::read_to_string(out.join("llms.txt"))
                .unwrap()
                .starts_with("# module pts")
        );
        assert!(
            std::fs::read_to_string(out.join("index.html"))
                .unwrap()
                .contains("<a href=\"pts.html\">pts</a>")
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
