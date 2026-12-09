//! The static HTML site of `yan doc` (R312, R314, R316): a package page, one page per module, the
//! guide pages, an offline search index and `llms.txt`, all from the doc index.

use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::path::Path;

use pulldown_cmark::{
    BrokenLink, CodeBlockKind, CowStr, Event, HeadingLevel, Options, Parser, Tag, TagEnd,
};
use yan_ide::docs::{self, Doc, ImplOf, ItemDocs, ModuleDocs};

const STYLE: &str = include_str!("doc_site.css");
const SEARCH: &str = include_str!("doc_site.js");

/// What `yan test` checked (R314, R315): the tests whose current code has a passing verdict in
/// the cache, by id, with what each printed; and the numbered fences of each item doc
/// (`module.item`) and guide page (`docs.page`).
#[derive(Default)]
pub struct Checks {
    pub verdicts: BTreeMap<String, String>,
    pub fences: HashMap<String, Vec<(usize, String)>>,
}

/// The fences of one doc or guide page as `markdown` meets them.
struct Marks<'a> {
    key: String,
    checks: &'a Checks,
    /// A guide page's fence runs the fences before it too (R316), so its own output follows
    /// theirs.
    cumulative: bool,
    used: Vec<usize>,
}

impl Marks<'_> {
    /// The mark under the fence whose body is `body`, and the output its run printed.
    fn after(&mut self, body: &str) -> Option<String> {
        let list = self.checks.fences.get(&self.key)?;
        let i = (0..list.len())
            .find(|&i| !self.used.contains(&i) && list[i].1.trim_end() == body.trim_end())?;
        self.used.push(i);
        let verdict = |k: usize| self.checks.verdicts.get(&format!("{}#fence{k}", self.key));
        let Some(out) = verdict(list[i].0) else {
            return Some(UNCHECKED.into());
        };
        let own = match (self.cumulative, i) {
            (false, _) | (true, 0) => Some(out.as_str()),
            (true, _) => verdict(list[i - 1].0).and_then(|p| out.strip_prefix(p.as_str())),
        };
        let mut html = String::from(CHECKED);
        if let Some(o) = own.filter(|o| !o.is_empty()) {
            html += &format!("<pre class=\"output\"><code>{}</code></pre>\n", escape(o));
        }
        Some(html)
    }
}

const CHECKED: &str = "<p class=\"check\" title=\"yan test passed on this code\">checked</p>\n";
const UNCHECKED: &str = "<p class=\"check unchecked\" title=\"yan test has no verdict for this code\">not checked</p>\n";

/// A guide page (R316): `docs/<stem>.md`.
pub struct Guide {
    pub stem: String,
    pub title: String,
    pub text: String,
}

impl Guide {
    /// The page without its front matter.
    pub fn body(&self) -> &str {
        front_matter(&self.text).map_or(&self.text, |(_, rest)| rest)
    }
}

/// The guide pages in `dir`: `index` first, then the pages in the order `index.md` links them,
/// then the rest by name.
pub fn guides(dir: &Path) -> Result<Vec<Guide>, String> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut pages = Vec::new();
    for e in std::fs::read_dir(dir).map_err(|e| format!("{}: {e}", dir.display()))? {
        let path = e.map_err(|e| e.to_string())?.path();
        if path.extension().and_then(|x| x.to_str()) != Some("md") {
            continue;
        }
        let text =
            std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let stem = path
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        let mut page = Guide {
            stem,
            title: String::new(),
            text,
        };
        page.title = title(page.body()).unwrap_or_else(|| page.stem.clone());
        pages.push(page);
    }
    pages.sort_by(|a, b| a.stem.cmp(&b.stem));
    let order: Vec<String> = pages
        .iter()
        .find(|p| p.stem == "index")
        .map(|p| linked(p.body()))
        .unwrap_or_default();
    pages.sort_by_key(|p| {
        let at = order.iter().position(|s| *s == p.stem);
        (p.stem != "index", at.unwrap_or(usize::MAX))
    });
    Ok(pages)
}

/// The front matter of a guide page (R316): the lines between a first line `---` and the next
/// `---` line, and the page after it.
pub fn front_matter(page: &str) -> Option<(&str, &str)> {
    let rest = page.strip_prefix("---\n")?;
    let end = rest
        .find("\n---\n")
        .map(|e| (e, e + 5))
        .or_else(|| rest.strip_suffix("\n---").map(|r| (r.len(), rest.len())))?;
    Some((&rest[..end.0], &rest[end.1..]))
}

/// The text of the first level-1 heading.
fn title(text: &str) -> Option<String> {
    let mut inside = false;
    let mut out = String::new();
    for e in Parser::new(text) {
        match e {
            Event::Start(Tag::Heading {
                level: HeadingLevel::H1,
                ..
            }) => inside = true,
            Event::End(TagEnd::Heading(HeadingLevel::H1)) if inside => return Some(out),
            Event::Text(t) | Event::Code(t) if inside => out += &t,
            _ => {}
        }
    }
    None
}

/// The stems of the guide pages a page links to, in order of first link.
fn linked(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for e in Parser::new(text) {
        if let Event::Start(Tag::Link { dest_url, .. }) = e
            && let Some(stem) = guide_stem(&dest_url)
            && !out.contains(&stem)
        {
            out.push(stem);
        }
    }
    out
}

/// `page.md` or `page.md#frag`, relative and in the same directory, names guide page `page`.
fn guide_stem(dest: &str) -> Option<String> {
    let path = dest.split('#').next()?;
    let stem = path.strip_suffix(".md")?;
    if stem.is_empty() || stem.contains(['/', ':', '\\', '?']) {
        return None;
    }
    // Markdown destinations may already encode filename characters. Decode them
    // before changing the filename, so page_url encodes them exactly once.
    let mut decoded = Vec::with_capacity(stem.len());
    let mut rest = stem.as_bytes();
    while let [byte, tail @ ..] = rest {
        if let [b'%', a, b, next @ ..] = rest
            && a.is_ascii_hexdigit()
            && b.is_ascii_hexdigit()
        {
            let digit = |c: u8| char::from(c).to_digit(16).unwrap() as u8;
            decoded.push(digit(*a) * 16 + digit(*b));
            rest = next;
        } else {
            decoded.push(*byte);
            rest = tail;
        }
    }
    let stem = String::from_utf8(decoded).ok()?;
    (!stem.contains(['/', '\0'])).then_some(stem)
}

fn guide_filename(stem: &str) -> String {
    if stem == "index" {
        "index.html".into()
    } else {
        format!("guide-{stem}.html")
    }
}

/// Writes the site into `out`, which is created if missing.
pub fn write(
    modules: &[ModuleDocs],
    guides: &[Guide],
    checks: &Checks,
    out: &Path,
) -> Result<(), String> {
    let shown: Vec<&ModuleDocs> = modules
        .iter()
        .filter(|m| m.doc.is_some() || m.items.iter().any(|i| i.public))
        .collect();
    let targets = targets(&shown);
    let impls: Vec<(&str, &ImplOf)> = modules
        .iter()
        .flat_map(|m| {
            m.items
                .iter()
                .filter_map(|i| Some((m.module.as_str(), i.impl_of.as_ref()?)))
        })
        .collect();
    let mut files: Vec<(String, String)> = vec![
        ("style.css".into(), STYLE.into()),
        ("search.js".into(), search_index(&shown, guides) + SEARCH),
        ("llms.txt".into(), docs::agent_view(modules)),
        (
            "index.html".into(),
            package_page(&shown, guides, &targets, checks),
        ),
    ];
    for g in guides.iter().filter(|g| g.stem != "index") {
        let body = markdown(g.body(), "", &targets, Some(&mut guide_marks(g, checks)));
        files.push((guide_filename(&g.stem), shell(&g.title, &body)));
    }
    for m in &shown {
        files.push((
            module_filename(&m.module),
            module_page(m, &targets, &impls, checks),
        ));
    }
    std::fs::create_dir_all(out).map_err(|e| format!("{}: {e}", out.display()))?;
    for (name, text) in files {
        let path = out.join(name);
        std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

fn module_filename(module: &str) -> String {
    format!("{module}.html")
}

/// Encode each filename component as a URL path segment. The prefix makes even
/// a filename containing a colon relative, including when opened from file://.
fn page_url(filename: &str) -> String {
    let mut url = String::from("./");
    for byte in filename.bytes() {
        match byte {
            b'/' | b'-' | b'.' | b'_' | b'~' | b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' => {
                url.push(char::from(byte));
            }
            _ => write!(url, "%{byte:02X}").unwrap(),
        }
    }
    url
}

fn public(m: &ModuleDocs) -> impl Iterator<Item = &ItemDocs> {
    m.items.iter().filter(|i| i.public)
}

/// Link targets of item links (R310): `name` within its module, `module.name` from anywhere.
fn targets(modules: &[&ModuleDocs]) -> HashMap<String, String> {
    let mut out = HashMap::new();
    for m in modules {
        let url = page_url(&module_filename(&m.module));
        for i in public(m) {
            out.insert(
                format!("{}.{}", m.module, i.name),
                format!("{url}#{}", i.name),
            );
        }
        out.insert(m.module.clone(), url);
    }
    out
}

fn shell(title: &str, body: &str) -> String {
    format!(
        "<!doctype html>\n<html lang=\"en\">\n<head>\n<meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n\
         <title>{}</title>\n<link rel=\"stylesheet\" href=\"style.css\">\n</head>\n<body>\n\
         <nav><a href=\"{}\">Package</a><input id=\"q\" type=\"search\" \
         placeholder=\"Search\" aria-label=\"Search\"><ul id=\"hits\"></ul></nav>\n\
         <main>\n{body}</main>\n<script src=\"search.js\"></script>\n</body>\n</html>\n",
        escape(title),
        escape(&page_url("index.html"))
    )
}

/// The package page (R314): its modules with their summaries, and the union of the capabilities
/// of its `pub` items.
fn package_page(
    modules: &[&ModuleDocs],
    guides: &[Guide],
    targets: &HashMap<String, String>,
    checks: &Checks,
) -> String {
    let mut caps: Vec<&str> = modules
        .iter()
        .flat_map(|m| public(m))
        .flat_map(|i| i.uses.iter().flatten())
        .map(String::as_str)
        .collect();
    caps.sort_unstable();
    caps.dedup();
    let mut body = match guides.iter().find(|g| g.stem == "index") {
        Some(g) => markdown(g.body(), "", targets, Some(&mut guide_marks(g, checks))),
        None => String::from("<h1>Package</h1>\n"),
    };
    let rest: Vec<&Guide> = guides.iter().filter(|g| g.stem != "index").collect();
    if !rest.is_empty() {
        body += "<h2>Guide</h2>\n<ul class=\"guides\">\n";
        for g in rest {
            body += &format!(
                "<li><a href=\"{}\">{}</a></li>\n",
                escape(&page_url(&guide_filename(&g.stem))),
                escape(&g.title)
            );
        }
        body += "</ul>\n";
    }
    body += "<h2>Modules</h2>\n";
    if !caps.is_empty() {
        body += &format!("<p class=\"badges\">{}</p>\n", badges(&caps, "uses"));
    }
    body += "<table class=\"modules\">\n";
    for m in modules {
        let summary = m.doc.as_ref().map_or("", |d| d.summary.as_str());
        body += &format!(
            "<tr><td><a href=\"{}\">{}</a></td><td>{}</td></tr>\n",
            escape(&page_url(&module_filename(&m.module))),
            escape(&m.module),
            escape(summary)
        );
    }
    body += "</table>\n";
    shell("Package", &body)
}

fn module_page(
    m: &ModuleDocs,
    targets: &HashMap<String, String>,
    impls: &[(&str, &ImplOf)],
    checks: &Checks,
) -> String {
    let mut body = format!("<h1>module {}</h1>\n", escape(&m.module));
    if let Some(d) = &m.doc {
        let mut marks = Marks {
            key: m.module.clone(),
            checks,
            cumulative: false,
            used: Vec::new(),
        };
        body += &markdown(&d.body, &m.module, targets, Some(&mut marks));
    }
    for i in public(m) {
        body += &item(m, i, targets, impls, checks);
    }
    shell(&format!("module {}", m.module), &body)
}

/// One item in the order of R314: signature, badges, doc, `pre` and `post`, examples, tagged
/// sections, facts, relations.
fn item(
    m: &ModuleDocs,
    i: &ItemDocs,
    targets: &HashMap<String, String>,
    impls: &[(&str, &ImplOf)],
    checks: &Checks,
) -> String {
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
    let mut marks = Marks {
        key: format!("{}.{}", m.module, i.name),
        checks,
        cumulative: false,
        used: Vec::new(),
    };
    if let Some(d) = doc {
        out += &markdown(&d.body, &m.module, targets, Some(&mut marks));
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
        let lines: Vec<String> = examples
            .iter()
            .zip(1..)
            .map(|(e, k)| {
                let id = format!("{}#ex{k}", marks.key);
                let mark = if checks.verdicts.contains_key(&id) {
                    CHECKED
                } else {
                    UNCHECKED
                };
                format!(
                    "<li><code>{}</code>{}</li>",
                    escape(&e[3..]),
                    mark.trim_end()
                )
            })
            .collect();
        out += &format!(
            "<h3>Examples</h3>\n<ul class=\"examples\">\n{}\n</ul>\n",
            lines.join("\n")
        );
    }
    for s in doc.iter().flat_map(|d| &d.sections) {
        out += &format!("<h3>{}</h3>\n", s.tag);
        if s.entries.is_empty() {
            out += &markdown(&s.text, &m.module, targets, Some(&mut marks));
        } else {
            out += "<table class=\"entries\">\n";
            for e in &s.entries {
                out += &format!(
                    "<tr><td><code>{}</code></td><td>{}</td></tr>\n",
                    escape(&e.name),
                    inline(&markdown(&e.text, &m.module, targets, None))
                );
            }
            out += "</table>\n";
        }
    }
    for f in &i.facts {
        out += &format!("<p class=\"facts\"><code>{}</code></p>\n", escape(f));
    }
    out += &format!("<p class=\"facts\">{}:{}</p>\n", escape(&m.file), i.line);
    out += &relations(m, i, targets, impls);
    out + "</section>\n"
}

/// Whether `path`, written in module `at`, names item `name` of module `module`.
fn names(path: &str, at: &str, module: &str, name: &str) -> bool {
    let base = path.split('[').next().unwrap_or(path);
    (base == name && at == module) || base == format!("{module}.{name}")
}

/// The traits a type implements and the types that implement a trait, across the package (R314).
fn relations(
    m: &ModuleDocs,
    i: &ItemDocs,
    targets: &HashMap<String, String>,
    impls: &[(&str, &ImplOf)],
) -> String {
    let link = |path: &str, at: &str| {
        let base = path.split('[').next().unwrap_or(path);
        let url = targets
            .get(&format!("{at}.{base}"))
            .or_else(|| targets.get(base));
        match url {
            Some(u) => format!(
                "<a href=\"{}\"><code>{}</code></a>",
                escape(u),
                escape(path)
            ),
            None => format!("<code>{}</code>", escape(path)),
        }
    };
    let (title, found): (&str, Vec<String>) = match i.kind {
        "record" | "type" => (
            "Implements",
            impls
                .iter()
                .filter(|(at, o)| names(&o.for_ty, at, &m.module, &i.name))
                .map(|(at, o)| link(&o.trait_, at))
                .collect(),
        ),
        "trait" => (
            "Implementors",
            impls
                .iter()
                .filter(|(at, o)| names(&o.trait_, at, &m.module, &i.name))
                .map(|(at, o)| link(&o.for_ty, at))
                .collect(),
        ),
        _ => return String::new(),
    };
    if found.is_empty() {
        return String::new();
    }
    format!(
        "<h3>{title}</h3>\n<p class=\"relations\">{}</p>\n",
        found.join(", ")
    )
}

fn badges(names: &[impl AsRef<str>], word: &str) -> String {
    let word = escape(word);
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

fn guide_marks<'a>(g: &Guide, checks: &'a Checks) -> Marks<'a> {
    Marks {
        key: crate::examples::guide_key(&g.stem),
        checks,
        cumulative: true,
        used: Vec::new(),
    }
}

/// Check the destination after the whitespace normalization browsers apply to URLs.
fn allowed_markdown_link(dest: &str) -> bool {
    let dest = dest.replace(['\t', '\n', '\r'], "");
    let dest = dest.trim_start_matches(|c| c <= ' ');
    if matches!(dest.as_bytes(), [b'/' | b'\\', b'/' | b'\\', ..]) {
        return false;
    }
    let first = dest.split(['/', '\\', '?', '#']).next().unwrap_or("");
    first.split_once(':').is_none_or(|(scheme, _)| {
        ["http", "https", "mailto"]
            .iter()
            .any(|allowed| scheme.eq_ignore_ascii_case(allowed))
    })
}

/// `text` as HTML, with item links resolved and, given `marks`, each fence that `yan test` runs
/// marked checked or not, followed by what it printed (R315).
fn markdown(
    text: &str,
    module: &str,
    targets: &HashMap<String, String>,
    mut marks: Option<&mut Marks>,
) -> String {
    let mut resolve = |link: BrokenLink| {
        let name = link.reference.trim_matches('`');
        targets
            .get(&format!("{module}.{name}"))
            .or_else(|| targets.get(name))
            .map(|url| (CowStr::from(url.clone()), CowStr::from(String::new())))
    };
    let parser =
        Parser::new_with_broken_link_callback(text, Options::ENABLE_TABLES, Some(&mut resolve));
    let mut events = Vec::new();
    let mut links = Vec::new();
    let mut code: Option<String> = None;
    for e in parser {
        let e = match e {
            Event::Html(h) | Event::InlineHtml(h) => Event::Text(h),
            Event::Start(Tag::Link {
                link_type,
                dest_url,
                title,
                id,
            }) => {
                let allowed = allowed_markdown_link(&dest_url);
                links.push(allowed);
                if !allowed {
                    continue;
                }
                let dest_url = match guide_stem(&dest_url) {
                    Some(stem) => {
                        let page = page_url(&guide_filename(&stem));
                        if let Some((_, fragment)) = dest_url.split_once('#') {
                            format!("{page}#{fragment}").into()
                        } else {
                            page.into()
                        }
                    }
                    None => dest_url,
                };
                Event::Start(Tag::Link {
                    link_type,
                    dest_url,
                    title,
                    id,
                })
            }
            Event::End(TagEnd::Link) if links.pop() == Some(false) => continue,
            e => e,
        };
        match &e {
            Event::Start(Tag::CodeBlock(CodeBlockKind::Fenced(_))) => code = Some(String::new()),
            Event::Text(t) => {
                if let Some(c) = code.as_mut() {
                    c.push_str(t);
                }
            }
            Event::End(TagEnd::CodeBlock) => {
                let body = code.take();
                events.push(e);
                if let (Some(b), Some(m)) = (body, marks.as_mut()) {
                    events.extend(m.after(&b).map(|h| Event::Html(h.into())));
                }
                continue;
            }
            _ => {}
        }
        events.push(e);
    }
    let mut out = String::new();
    pulldown_cmark::html::push_html(&mut out, events.into_iter());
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
fn search_index(modules: &[&ModuleDocs], guides: &[Guide]) -> String {
    let pages = guides.iter().map(|g| {
        serde_json::json!({
            "name": g.title,
            "kind": "guide",
            "summary": "",
            "url": page_url(&guide_filename(&g.stem)),
        })
    });
    let entries: Vec<serde_json::Value> = modules
        .iter()
        .flat_map(|m| {
            let url = page_url(&module_filename(&m.module));
            let module = serde_json::json!({
                "name": m.module,
                "kind": "module",
                "summary": m.doc.as_ref().map_or("", |d| d.summary.as_str()),
                "url": url,
            });
            std::iter::once(module).chain(public(m).map(move |i| {
                serde_json::json!({
                    "name": format!("{}.{}", m.module, i.name),
                    "kind": i.kind,
                    "summary": i.doc.as_ref().map_or("", |d| d.summary.as_str()),
                    "url": format!("{url}#{}", i.name),
                })
            }))
        })
        .chain(pages)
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
    #[test]
    fn front_matter_is_read_and_left_out_of_the_page() {
        let (fm, rest) = super::front_matter("---\nuses: io\n---\n# T\n").unwrap();
        assert_eq!((fm, rest), ("uses: io", "# T\n"));
        assert!(super::front_matter("# T\n---\n").is_none());
    }

    use super::*;

    #[test]
    fn search_uses_encoded_relative_page_urls() {
        let module = ModuleDocs {
            module: "custom:résumé #?%".into(),
            file: String::new(),
            doc: None,
            items: Vec::new(),
            examples: None,
        };
        let script = search_index(&[&module], &[]);
        let json = script
            .strip_prefix("const YAN_INDEX = ")
            .unwrap()
            .strip_suffix(";\n")
            .unwrap();
        let entries: serde_json::Value = serde_json::from_str(json).unwrap();
        let url = "./custom%3Ar%C3%A9sum%C3%A9%20%23%3F%25.html";
        assert_eq!(entries[0]["url"], url);
        let html = package_page(&[&module], &[], &HashMap::new(), &Checks::default());
        assert!(html.contains(&format!(r#"href="{url}""#)), "{html}");
        assert_eq!(
            page_url("nested/has space.html"),
            "./nested/has%20space.html"
        );
    }

    #[test]
    fn guide_links_encode_filenames_and_escape_attributes() {
        let guides = [
            Guide {
                stem: "index".into(),
                title: "Index".into(),
                text: r#"[Read](a%3A%20%22%26.md#x&y "A&B")"#.into(),
            },
            Guide {
                stem: "a: \"&".into(),
                title: "A \"&".into(),
                text: String::new(),
            },
        ];
        let html = package_page(&[], &guides, &HashMap::new(), &Checks::default());
        assert!(
            html.contains(r#"<a href="./guide-a%3A%20%22%26.html">A &quot;&amp;</a>"#),
            "{html}"
        );
        assert!(
            html.contains(r#"href="./guide-a%3A%20%22%26.html#x&amp;y" title="A&amp;B""#),
            "{html}"
        );
    }

    #[test]
    fn markdown_links_keep_only_allowed_destinations() {
        let html = markdown(
            "[**label**](custom:target) [local](file:///example) \
             [obscured](<custom&#9;:target>) [reference][ref] \
             [remote](//example.test/) [http](http://example.test/) \
             <HTTPS://example.test/> [mail](mailto:user@example.test) \
             [relative](../notes?q=a:b#part) [root](/notes) [fragment](#part)\n\n\
             [ref]: data:,example",
            "",
            &HashMap::new(),
            None,
        );
        assert!(
            html.contains("<strong>label</strong> local obscured reference remote "),
            "{html}"
        );
        assert_eq!(html.matches("<a ").count(), 6, "{html}");
        for url in [
            "http://example.test/",
            "HTTPS://example.test/",
            "mailto:user@example.test",
            "../notes?q=a:b#part",
            "/notes",
            "#part",
        ] {
            assert!(html.contains(&format!(r#"href="{url}""#)), "{html}");
        }
    }

    #[test]
    fn site_has_pages_search_and_llms_txt() {
        let dir = std::env::temp_dir().join(format!("yan-site-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(
            dir.join("pts.yag"),
            "\"\"\"Points.\"\"\"\n\npub def shift(p: int, d: int) -> int uses none:\n    \"\"\"Moves a point. See [unshift] and <b>x</b>.\n\n    Args:\n        p: the point\n    \"\"\"\n    ex shift(1, 2) == 3\n    return p + d\n\n@deprecated(since=\"0.1\", note=\"use shift\")\npub def unshift(p: int) -> int uses none:\n    \"\"\"Moves back.\"\"\"\n    return p\n\ndef hidden() -> int:\n    return 2\n\npub trait Describe:\n    def describe(self: Self) -> str: ...\n\npub class Point:\n    x: int\n\nimpl Describe for Point:\n    def describe(self: Point) -> str:\n        return \"point\"\n",
        )
        .unwrap();
        let modules = crate::doc::index(&dir).unwrap();
        let out = dir.join("site");
        let docs = dir.join("docs");
        std::fs::create_dir_all(&docs).unwrap();
        std::fs::write(
            docs.join("index.md"),
            "# Points\n\nStart with [moving](moving.md#back), then [shift].\n",
        )
        .unwrap();
        std::fs::write(
            docs.join("moving.md"),
            "# Moving points\n\nSee [pts.unshift].\n",
        )
        .unwrap();
        std::fs::write(docs.join("about.md"), "No heading.\n").unwrap();
        let guides = guides(&docs).unwrap();
        let stems: Vec<&str> = guides.iter().map(|g| g.stem.as_str()).collect();
        assert_eq!(stems, ["index", "moving", "about"]);
        assert_eq!(guides[2].title, "about");
        write(&modules, &guides, &Checks::default(), &out).unwrap();
        let index = std::fs::read_to_string(out.join("index.html")).unwrap();
        assert!(index.contains("<h1>Points</h1>"), "{index}");
        assert!(
            index.contains("href=\"./guide-moving.html#back\""),
            "{index}"
        );
        assert!(index.contains("<a href=\"./guide-moving.html\">Moving points</a>"));
        let moving = std::fs::read_to_string(out.join("guide-moving.html")).unwrap();
        assert!(moving.contains("href=\"./pts.html#unshift\""), "{moving}");
        let page = std::fs::read_to_string(out.join("pts.html")).unwrap();
        assert!(page.contains("<section class=\"item\" id=\"shift\">"));
        assert!(page.contains("<span class=\"badge\">pure</span>"));
        assert!(
            page.contains("<a href=\"./pts.html#unshift\">unshift</a>"),
            "{page}"
        );
        assert!(page.contains("&lt;b&gt;x&lt;/b&gt;"), "{page}");
        assert!(
            page.contains("<td><code>p</code></td><td>the point</td>"),
            "{page}"
        );
        assert!(page.contains("shift(1, 2) == 3"));
        assert!(
            page.contains(
                "<code>@deprecated(since=&quot;0.1&quot;, note=&quot;use shift&quot;)</code>"
            ),
            "{page}"
        );
        assert!(
            page.contains("<h3>Implements</h3>\n<p class=\"relations\"><a href=\"./pts.html#Describe\"><code>Describe</code></a></p>"),
            "{page}"
        );
        assert!(
            page.contains("<h3>Implementors</h3>\n<p class=\"relations\"><a href=\"./pts.html#Point\"><code>Point</code></a></p>"),
            "{page}"
        );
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
                .contains("<a href=\"./pts.html\">pts</a>")
        );
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
