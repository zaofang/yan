//! Hover (RFC 0120 D7, R313, R314): what is at a position, as Markdown, read from the module's
//! doc index (D6) and never from doc text in the source.

use serde::Serialize;
use yan_db::docs::{DocIndex, DocRecord, Position};
use yan_db::{Db, Front, Loaded, SourceFile};
use yan_diag::Span;
use yan_hir as h;
use yan_hir::doc::Doc;
use yan_names::Surface;

use crate::{
    contains, fenced, for_each_let, header, innermost_call, is_contract, show_type, single,
    source_line, span_text, split_header,
};

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Hover {
    pub span: Span,
    pub text: String,
    /// `text` is Markdown (a doc or contract lines to show); otherwise it is one plain line.
    pub markdown: bool,
}

/// What is at 1-based `line` and `col`, as Markdown, per the hover contract of D7: a local
/// binding's type; an item's signature, doc, contract lines and tagged sections at its name or at
/// a call of it; a parameter's, field's or variant's type and doc; a decorator's attribute
/// function; the target of an item link inside a doc.
pub fn hover(db: &dyn Db, file: SourceFile, line: u32, col: u32) -> Option<Hover> {
    let s = yan_db::surface(file.path(db))?;
    let mut called = None;
    if let Ok(Loaded::Ready(m, _, _)) = yan_db::load(db, file) {
        let mut found = None;
        for_each_let(m, &mut |name, at, ty| {
            if contains(at, line, col) {
                found = Some(Hover {
                    span: at,
                    text: format!("{name}: {}", show_type(ty, s)),
                    markdown: false,
                });
            }
        });
        if found.is_some() {
            return found;
        }
        called = innermost_call(m, line, col);
    }
    let src = file.text(db);
    let empty = DocIndex::default();
    let index = yan_db::doc_index(db, file).as_ref().unwrap_or(&empty);
    match yan_db::front(db, file).as_ref().ok()? {
        Front::Hir(m, _) => {
            let cx = Cx {
                m,
                index,
                s,
                src,
                line,
                col,
            };
            cx.link()
                .or_else(|| cx.item())
                .or_else(|| cx.method())
                .or_else(|| cx.param())
                .or_else(|| cx.field())
                .or_else(|| cx.variant())
                .or_else(|| cx.decorator())
                .or_else(|| cx.call(called.as_ref()?))
        }
        Front::Yir(m) => m.items.iter().find_map(|it| match &it.kind {
            yan_core::ast::ItemKind::Fn(f) | yan_core::ast::ItemKind::Gen(f)
                if contains(f.name_span, line, col) =>
            {
                Some(Hover {
                    span: f.name_span,
                    text: source_line(src, it.span.line)
                        .trim_end()
                        .trim_end_matches('{')
                        .trim()
                        .to_owned(),
                    markdown: false,
                })
            }
            _ => None,
        }),
        _ => None,
    }
}

struct Cx<'a> {
    m: &'a h::Module,
    index: &'a DocIndex,
    s: Surface,
    src: &'a str,
    line: u32,
    col: u32,
}

impl Cx<'_> {
    fn at(&self, span: Span) -> bool {
        contains(span, self.line, self.col)
    }

    fn lang(&self) -> &'static str {
        if self.s == Surface::Yag { "yag" } else { "yn" }
    }

    /// A signature and, when there is one, the doc of a sub-item.
    fn sub(&self, span: Span, sig: String, doc: Option<&Doc>) -> Hover {
        match doc.filter(|d| !d.text.trim().is_empty()) {
            Some(d) => Hover {
                span,
                text: format!("{}\n\n{}", fenced(self.lang(), &sig), d.text.trim()),
                markdown: true,
            },
            None => Hover {
                span,
                text: sig,
                markdown: false,
            },
        }
    }

    /// An item link `[Name]` inside a doc: the target's summary.
    fn link(&self) -> Option<Hover> {
        let docs = self
            .index
            .records
            .iter()
            .map(|r| &r.doc)
            .chain(&self.index.module);
        for d in docs {
            for (k, text) in d.text.lines().enumerate() {
                for (c, name) in yan_db::docs::links(text) {
                    let Some((l, at)) = d.at(k, c) else {
                        continue;
                    };
                    let span = Span {
                        line: l,
                        col: at,
                        end_line: l,
                        end_col: at + name.len() as u32,
                    };
                    if !self.at(span) {
                        continue;
                    }
                    let target = self.index.item(name)?;
                    let summary = &target.doc.summary;
                    return Some(Hover {
                        span,
                        text: format!("`{name}`: {summary}"),
                        markdown: true,
                    });
                }
            }
        }
        None
    }

    fn item(&self) -> Option<Hover> {
        let it = self.m.items.iter().find(|it| self.at(it.name_span))?;
        Some(item_hover(
            it,
            it.name_span,
            self.s,
            self.src,
            self.index.of(it),
        ))
    }

    /// A trait or impl method at its name.
    fn method(&self) -> Option<Hover> {
        for (_, decs, f) in self.methods() {
            if self.at(f.name_span) {
                let it = h::Item {
                    decorators: decs.to_vec(),
                    vis: h::Vis::Private,
                    kind: h::ItemKind::Func(f.clone()),
                    span: f.name_span,
                    name_span: f.name_span,
                };
                let rec = self
                    .index
                    .at(f.name_span)
                    .filter(|r| r.position == Position::Item);
                return Some(item_hover(&it, f.name_span, self.s, self.src, rec));
            }
        }
        None
    }

    /// Every function with its index path: top-level, trait and impl methods.
    fn methods(&self) -> Vec<(String, &[h::Decorator], &h::FuncDef)> {
        let mut out = Vec::new();
        for it in &self.m.items {
            match &it.kind {
                h::ItemKind::Trait(t) => {
                    for (decs, f) in &t.sigs {
                        out.push((format!("{}.{}", t.name, f.name), &decs[..], f));
                    }
                }
                h::ItemKind::Impl(i) => {
                    let owner = yan_yag::print_type(&i.for_ty);
                    for (decs, f) in &i.fns {
                        out.push((format!("{owner}.{}", f.name), &decs[..], f));
                    }
                }
                _ => {}
            }
        }
        out
    }

    /// A parameter at its declaration: its spelling, default and doc (R846).
    fn param(&self) -> Option<Hover> {
        let top = self.m.items.iter().filter_map(|it| match &it.kind {
            h::ItemKind::Func(f) | h::ItemKind::Lemma(f) | h::ItemKind::Sub(f) => {
                Some((f.name.clone(), f))
            }
            _ => None,
        });
        let all: Vec<(String, &h::FuncDef)> = top
            .chain(self.methods().into_iter().map(|(p, _, f)| (p, f)))
            .collect();
        for (path, f) in all {
            for p in &f.params {
                let h::Param::Value {
                    name,
                    span,
                    ty,
                    default,
                    ..
                } = p
                else {
                    continue;
                };
                if !self.at(*span) {
                    continue;
                }
                let sig = match self.s {
                    Surface::Yag => {
                        let mut sig = format!("{name}: {}", yan_yag::print_type(ty));
                        if let Some(d) = default {
                            sig.push_str(&format!(" = {}", yan_yag::print_expr(d, 0)));
                        }
                        sig
                    }
                    _ => span_text(self.src, *span).to_owned(),
                };
                let doc = self.index.sub(&path, Position::Param, name).map(|r| &r.doc);
                return Some(self.sub(*span, sig, doc));
            }
        }
        None
    }

    /// A record field at its declaration: its spelling and doc (R845, R849).
    fn field(&self) -> Option<Hover> {
        for it in &self.m.items {
            let h::ItemKind::Record(r) = &it.kind else {
                continue;
            };
            for f in r.fields.iter().filter(|f| f.ty_span.line == self.line) {
                let text = source_line(self.src, self.line);
                let before = text.get(..(f.ty_span.col.saturating_sub(1) as usize))?;
                let at = before.rfind(f.name.as_str())?;
                let name_span = Span {
                    line: self.line,
                    col: at as u32 + 1,
                    end_line: self.line,
                    end_col: (at + f.name.len()) as u32 + 1,
                };
                if !self.at(name_span) {
                    continue;
                }
                let sig = match self.s {
                    Surface::Yag => format!("{}: {}", f.name, yan_yag::print_type(&f.ty)),
                    _ => format!("{}: {}", f.name, span_text(self.src, f.ty_span)),
                };
                let doc = self
                    .index
                    .sub(&r.name, Position::Field, &f.name)
                    .map(|r| &r.doc);
                return Some(self.sub(name_span, sig, doc));
            }
        }
        None
    }

    /// A variant at its declaration, or at a constructor call or a `case` pattern (its name
    /// followed by `(`): its fields and doc.
    fn variant(&self) -> Option<Hover> {
        let declared = self
            .index
            .records
            .iter()
            .find(|r| r.position == Position::Variant && self.at(r.at));
        if let Some(r) = declared {
            return self.variant_named(&r.name, r.at);
        }
        let (name, span) = word_at(self.src, self.line, self.col)?;
        let after = source_line(self.src, self.line).get(span.end_col as usize - 1..);
        if !after.is_some_and(|a| a.starts_with('(')) {
            return None;
        }
        self.variant_named(&name, span)
    }

    fn variant_named(&self, name: &str, span: Span) -> Option<Hover> {
        for it in &self.m.items {
            let h::ItemKind::Type(t) = &it.kind else {
                continue;
            };
            let h::TypeRhs::Sum(vs) = &t.rhs else {
                continue;
            };
            let Some(v) = vs.iter().find(|v| v.name == name) else {
                continue;
            };
            let fields: Vec<String> = v
                .fields
                .iter()
                .map(|f| format!("{}: {}", f.name, yan_yag::print_type(&f.ty)))
                .collect();
            let sig = format!("{}.{}({})", t.name, v.name, fields.join(", "));
            let doc = self
                .index
                .sub(&t.name, Position::Variant, &v.name)
                .map(|r| &r.doc);
            return Some(self.sub(span, sig, doc));
        }
        None
    }

    /// A decorator `@x(...)`: the attribute function's summary and its parameters' docs.
    fn decorator(&self) -> Option<Hover> {
        let mut decs: Vec<&h::Decorator> = Vec::new();
        for it in &self.m.items {
            decs.extend(&it.decorators);
            match &it.kind {
                h::ItemKind::Record(r) => r.fields.iter().for_each(|f| decs.extend(&f.decorators)),
                h::ItemKind::Type(t) => {
                    if let h::TypeRhs::Sum(vs) = &t.rhs {
                        vs.iter().for_each(|v| decs.extend(&v.decorators));
                    }
                }
                _ => {}
            }
        }
        for (_, ds, _) in self.methods() {
            decs.extend(ds);
        }
        let d = decs
            .into_iter()
            .find(|d| d.span.line == self.line && self.at(d.span))?;
        let name = d.path.last()?;
        let rec = self.index.item(name)?;
        let mut out = vec![format!("`@{}`: {}", d.path.join("."), rec.doc.summary)];
        let params: Vec<String> = self
            .index
            .under(name)
            .filter(|r| r.position == Position::Param && !r.doc.summary.is_empty())
            .map(|r| format!("- `{}`: {}", r.name, r.doc.summary))
            .collect();
        if !params.is_empty() {
            out.push(params.join("\n"));
        }
        Some(Hover {
            span: d.span,
            text: out.join("\n\n"),
            markdown: true,
        })
    }

    /// A call of a function of this module.
    fn call(&self, (path, span): &(Vec<String>, Span)) -> Option<Hover> {
        let name = path.last()?;
        if let Some(found) = self.variant_named(name, *span) {
            return Some(found);
        }
        let it = self.m.items.iter().find(|it| {
            matches!(it.kind, h::ItemKind::Func(_)) && it.kind.name() == name.as_str()
        })?;
        Some(item_hover(it, *span, self.s, self.src, self.index.of(it)))
    }
}

/// The name under 1-based `line` and `col`, and its span.
fn word_at(src: &str, line: u32, col: u32) -> Option<(String, Span)> {
    let text = source_line(src, line);
    let at = (col as usize).checked_sub(1)?;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    if !text.get(at..)?.starts_with(word) {
        return None;
    }
    let lo = text[..at].rfind(|c: char| !word(c)).map_or(0, |k| k + 1);
    let hi = text[at..]
        .find(|c: char| !word(c))
        .map_or(text.len(), |k| at + k);
    let span = Span {
        line,
        col: lo as u32 + 1,
        end_line: line,
        end_col: hi as u32 + 1,
    };
    Some((text[lo..hi].to_owned(), span))
}

/// Signature, doc, contract lines and tagged sections, in the order of an item page (R314), and
/// where the doc is inherited from (R1316); the signature alone, as plain text, when the item
/// has none of the rest.
fn item_hover(it: &h::Item, span: Span, s: Surface, src: &str, rec: Option<&DocRecord>) -> Hover {
    let (lang, sig, contracts) = match s {
        Surface::Yag => {
            let (sig, contracts) = split_header(&header(&yan_yag::print(&single(it))));
            ("yag", sig, contracts)
        }
        _ => {
            let lines: Vec<&str> = src.lines().collect();
            let at = it.span.line as usize;
            let contracts = lines
                .iter()
                .skip(at)
                .map(|l| l.trim())
                .take_while(|t| is_contract(t))
                .map(str::to_owned)
                .collect();
            let sig = source_line(src, it.span.line).trim().to_owned();
            ("yn", sig, contracts)
        }
    };
    let doc = rec.map(|r| &r.doc);
    if contracts.is_empty() && doc.is_none_or(|d| d.body.is_empty() && d.sections.is_empty()) {
        return Hover {
            span,
            text: sig,
            markdown: false,
        };
    }
    let mut out = vec![fenced(lang, &sig)];
    if let Some(d) = doc
        && !d.body.is_empty()
    {
        out.push(d.body.clone());
    }
    if !contracts.is_empty() {
        out.push(fenced(lang, &contracts.join("\n")));
    }
    for sec in doc.iter().flat_map(|d| &d.sections) {
        let text = if sec.entries.is_empty() {
            sec.text.clone()
        } else {
            sec.entries
                .iter()
                .map(|e| format!("- `{}`: {}", e.name, e.text))
                .collect::<Vec<_>>()
                .join("\n")
        };
        out.push(format!("**{}**\n\n{text}", sec.tag));
    }
    if let Some(from) = rec.and_then(|r| r.inherited_from.as_ref()) {
        out.push(format!("*Inherited from `{from}`.*"));
    }
    Hover {
        span,
        text: out.join("\n\n"),
        markdown: true,
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::Database;

    fn at(src: &str, line: u32, col: u32) -> Option<String> {
        let mut db = Database::new(false, false);
        let file = db.file(Path::new("m.yag"), src);
        hover(&db, file, line, col).map(|h| h.text)
    }

    const SHAPES: &str = "#: A shape.\ntype Shape =\n    #: A circle of radius `r`, see [area].\n    | Circle(r: float)\n    | Dot()\n\ndef area(s: Shape) -> float:\n    \"\"\"The area of `s`.\"\"\"\n    match s:\n        case Circle(r):\n            return 3.0 * r * r\n        case Dot():\n            return 0.0\n\ndef unit() -> Shape:\n    return Circle(r=1.0)\n";

    #[test]
    fn a_variant_shows_its_fields_and_doc() {
        let circle = "```yag\nShape.Circle(r: float)\n```\n\nA circle of radius `r`, see [area].";
        assert_eq!(at(SHAPES, 4, 7).as_deref(), Some(circle));
        assert_eq!(at(SHAPES, 10, 14).as_deref(), Some(circle));
        assert_eq!(at(SHAPES, 16, 12).as_deref(), Some(circle));
        assert_eq!(at(SHAPES, 12, 14).as_deref(), Some("Shape.Dot()"));
    }

    #[test]
    fn an_item_link_shows_its_target_summary() {
        assert_eq!(
            at(SHAPES, 3, 38).as_deref(),
            Some("`area`: The area of `s`.")
        );
    }

    #[test]
    fn an_impl_method_shows_the_trait_doc_it_inherits() {
        let src = "trait Sized:\n    \"\"\"Sizes.\"\"\"\n\n    #: The size.\n    def size(self: Self) -> int: ...\n\nclass Bag:\n    n: int\n\nimpl Sized for Bag:\n    def size(self: Self) -> int:\n        return self.n\n";
        let h = at(src, 11, 9).unwrap();
        assert!(h.contains("The size."), "{h}");
        assert!(h.ends_with("*Inherited from `Sized.size`.*"), "{h}");
    }

    #[test]
    fn a_decorator_shows_its_attribute_function() {
        let src = "def tag(name: str) -> int:\n    \"\"\"Tags an item.\n\n    Args:\n        name: the tag\n    \"\"\"\n    return 1\n\n@tag(name=\"x\")\ndef f() -> int:\n    return 1\n";
        assert_eq!(
            at(src, 9, 2).as_deref(),
            Some("`@tag`: Tags an item.\n\n- `name`: the tag")
        );
    }

    #[test]
    fn a_parameter_shows_its_default() {
        let src = "def f(\n    #: how many\n    n: int = 3,\n) -> int:\n    \"\"\"Counts.\"\"\"\n    return n\n";
        assert_eq!(
            at(src, 3, 5).as_deref(),
            Some("```yag\nn: int = 3\n```\n\nhow many")
        );
    }
}
