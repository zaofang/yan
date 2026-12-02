//! The doc index of a module (RFC 0120 D6; R310, R844 to R849, R1313 to R1317) and the doc lints
//! that read it (R317, R848). Each doc position holds one record, parsed once: an item's docstring
//! or ` --- ` doc as the front end read it into the HIR, and every `#:` or ` --- ` run of the
//! syntax tree, attached to the declaration it stands above. Hover, `yan doc` and the lints read
//! the records; none of them reads source text for a doc.

use std::collections::{HashMap, HashSet};

use yan_cst::Kind as Tk;
use yan_diag::{Applicability, Diagnostic, Severity, Span};
use yan_hir as j;
use yan_hir::doc::Doc;
use yan_names::Surface;

/// What a doc documents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Position {
    /// A top-level item, or a method of a trait or an impl.
    Item,
    Param,
    TypeParam,
    Field,
    Variant,
    /// A field of an inline variant, written `Variant.field` in a `Variants:` entry.
    VariantField,
}

/// How the author wrote a doc (16.5): the spelling a printer keeps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Spelling {
    /// A docstring, or for an item of Yan the ` --- ` run above it.
    Docstring,
    /// A `#:` or ` --- ` run above the declaration (the `DocAbove` mark for a parameter).
    Above,
    /// An entry of the owner's `Args:`, `Attributes:` or `Variants:` section.
    Entry,
}

/// The doc of one position.
#[derive(Clone, Debug, PartialEq)]
pub struct DocRecord {
    /// The item the position belongs to: its name, `Trait.method` for a trait method and
    /// `Type.method` for an impl method.
    pub item: String,
    /// The node under the item (16.5): empty for the item, `[0, k]` for its parameter, field or
    /// variant `k`, `[0, k, j]` for field `j` of variant `k`. A type parameter has no walker
    /// path; it is told apart by its position and name.
    pub path: Vec<u32>,
    pub position: Position,
    /// The declaration's own name.
    pub name: String,
    /// The declaration's name in the source, where the front end kept it (the default span
    /// otherwise).
    pub at: Span,
    pub doc: Doc,
    pub spelling: Spelling,
    /// The declaration whose doc this is when the position has none of its own (R1316).
    pub inherited_from: Option<String>,
}

/// One module's docs.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct DocIndex {
    pub module: Option<Doc>,
    /// Every documented position, in source order of its declaration.
    pub records: Vec<DocRecord>,
    /// Doc runs that attach to no declaration (R1317).
    pub stray: Vec<Run>,
    /// An item documented by a run above it and by a docstring (R1313): the item and its
    /// docstring's first line, as the front end kept it.
    pub doubled: Vec<(String, Doc)>,
    /// A `#:` run read as the docstring of a `def`, `class` or `trait` that has none (N58).
    pub moved: Vec<(String, Run)>,
}

/// A run of doc lines (`#:` or ` --- `) as written.
#[derive(Clone, Debug, PartialEq)]
pub struct Run {
    /// Line and column of each marker.
    pub markers: Vec<(u32, u32)>,
    /// The marker as written: `#:` or `---`.
    pub marker: &'static str,
    pub doc: Doc,
    /// Line and column of the first code token after the run; none at the end of the file.
    next: Option<(u32, u32)>,
    /// A blank line separates the run from that token.
    blank_after: bool,
    /// Open brackets around the run: a parameter, an entry of a literal.
    depth: u32,
}

impl DocIndex {
    /// The record of the item `name` (`Trait.method` for a method).
    pub fn item(&self, name: &str) -> Option<&DocRecord> {
        self.records
            .iter()
            .find(|r| r.position == Position::Item && r.item == name)
    }

    /// The records under the item `name`, the item's own first.
    pub fn under<'a>(&'a self, name: &'a str) -> impl Iterator<Item = &'a DocRecord> {
        self.records.iter().filter(move |r| r.item == name)
    }

    /// The record of the sub-item `name` at `position` under `item`.
    pub fn sub(&self, item: &str, position: Position, name: &str) -> Option<&DocRecord> {
        self.records
            .iter()
            .find(|r| r.item == item && r.position == position && r.name == name)
    }

    /// The record of the top-level item `it` itself, by its name and where it is named.
    pub fn of(&self, it: &j::Item) -> Option<&DocRecord> {
        let name = it.kind.name();
        self.records.iter().find(|r| {
            r.position == Position::Item
                && r.path.is_empty()
                && r.item == name
                && r.at == it.name_span
        })
    }

    /// The record whose declaration is named at `span`.
    pub fn at(&self, span: Span) -> Option<&DocRecord> {
        self.records.iter().find(|r| r.at == span)
    }
}

/// Builds the index of `m` from its HIR and its syntax tree.
pub fn index(m: &j::Module, cst: &yan_cst::Cst, surface: Surface) -> DocIndex {
    let scan = scan(cst, surface);
    let mut b = Builder {
        out: DocIndex {
            module: m.doc.clone(),
            ..DocIndex::default()
        },
        above: HashMap::new(),
        names: HashMap::new(),
        surface,
    };
    let targets = targets(m, &scan.bars);
    b.names = targets.names.clone();
    let module_line = m.doc.as_ref().and_then(|d| d.origin.first()).map(|o| o.0);
    for run in scan.runs {
        let first = run.markers[0].0;
        if Some(first) == module_line {
            continue;
        }
        let col = run.markers[0].1;
        let next = run.next;
        let target = next.and_then(|(line, _)| targets.at.get(&line));
        let dedent = next.is_none_or(|(_, c)| c < col);
        match target {
            Some(t) if run.depth > 0 => {
                if matches!(t, Target::Param(..)) {
                    b.above.insert(t.clone(), run);
                }
            }
            _ if run.depth > 0 => {}
            _ if run.blank_after || dedent => b.out.stray.push(run),
            Some(t) => {
                b.above.insert(t.clone(), run);
            }
            None if next.is_some_and(|(l, _)| targets.stmts.contains(&l)) => b.out.stray.push(run),
            None => {}
        }
    }
    for (k, it) in m.items.iter().enumerate() {
        b.item(k, it);
    }
    b.inherit(m);
    b.out
}

/// What a run above a line documents.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Target {
    Item(usize),
    /// Item, method (none for the item's own signature), parameter.
    Param(usize, Option<usize>, usize),
    Field(usize, usize),
    Variant(usize, usize),
    /// A trait signature or an impl method.
    Method(usize, usize),
}

struct Targets {
    at: HashMap<u32, Target>,
    /// First lines of statements in bodies: a run above one documents nothing (R1317).
    stmts: HashSet<u32>,
    /// Where a declaration the HIR keeps no span for is named: a variant in block layout.
    names: HashMap<Target, Span>,
}

fn start(decorators: &[j::Decorator], line: u32) -> u32 {
    decorators
        .iter()
        .map(|d| d.span.line)
        .filter(|l| *l > 0)
        .chain([line])
        .min()
        .unwrap_or(line)
}

fn targets(m: &j::Module, bars: &[(u32, Span)]) -> Targets {
    let mut at = HashMap::new();
    let mut names = HashMap::new();
    let mut stmts = HashSet::new();
    let starts: Vec<u32> = m
        .items
        .iter()
        .map(|it| start(&it.decorators, it.span.line))
        .collect();
    let params = |at: &mut HashMap<u32, Target>, f: &j::FuncDef, k: usize, meth: Option<usize>| {
        let values = f.params.iter().filter_map(|p| match p {
            j::Param::Value { span, .. } => Some(*span),
            _ => None,
        });
        for (n, span) in values.enumerate() {
            if span.line > 0 {
                at.entry(span.line).or_insert(Target::Param(k, meth, n));
            }
        }
    };
    for (k, it) in m.items.iter().enumerate() {
        if it.span.line > 0 {
            at.insert(starts[k], Target::Item(k));
        }
        let end = starts.get(k + 1).copied().unwrap_or(u32::MAX);
        match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => {
                params(&mut at, f, k, None);
                body_lines(f, &mut stmts);
            }
            j::ItemKind::Record(r) => {
                for (n, fd) in r.fields.iter().enumerate() {
                    if fd.ty_span.line > 0 {
                        at.entry(start(&fd.decorators, fd.ty_span.line))
                            .or_insert(Target::Field(k, n));
                    }
                }
            }
            j::ItemKind::Type(t) => {
                if let j::TypeRhs::Sum(vs) = &t.rhs {
                    let own: Vec<(u32, Span)> = bars
                        .iter()
                        .copied()
                        .filter(|(l, _)| *l > it.span.line && *l < end)
                        .collect();
                    if own.len() == vs.len() {
                        for (n, (v, (line, name))) in vs.iter().zip(own).enumerate() {
                            at.entry(start(&v.decorators, line))
                                .or_insert(Target::Variant(k, n));
                            names.insert(Target::Variant(k, n), name);
                        }
                    }
                }
            }
            j::ItemKind::Trait(t) => {
                for (n, (decs, f)) in t.sigs.iter().enumerate() {
                    if f.name_span.line > 0 {
                        at.entry(start(decs, f.name_span.line))
                            .or_insert(Target::Method(k, n));
                    }
                    params(&mut at, f, k, Some(n));
                    body_lines(f, &mut stmts);
                }
            }
            j::ItemKind::Impl(i) => {
                for (n, (decs, f)) in i.fns.iter().enumerate() {
                    if f.name_span.line > 0 {
                        at.entry(start(decs, f.name_span.line))
                            .or_insert(Target::Method(k, n));
                    }
                    params(&mut at, f, k, Some(n));
                    body_lines(f, &mut stmts);
                }
            }
            _ => {}
        }
    }
    Targets { at, stmts, names }
}

fn body_lines(f: &j::FuncDef, out: &mut HashSet<u32>) {
    if let Some(b) = &f.body {
        stmt_lines(&b.stmts, out);
    }
}

fn stmt_lines(stmts: &[j::Stmt], out: &mut HashSet<u32>) {
    use j::StmtKind as S;
    for s in stmts {
        out.insert(s.span.line);
        match &s.kind {
            S::If { arms, els } => {
                arms.iter().for_each(|(_, b)| stmt_lines(&b.stmts, out));
                els.iter().for_each(|b| stmt_lines(&b.stmts, out));
            }
            S::While { body, .. }
            | S::For { body, .. }
            | S::Unsafe(body)
            | S::StageFor { body, .. } => stmt_lines(body, out),
            S::StageIf { then, els, .. } => {
                stmt_lines(then, out);
                els.iter().for_each(|b| stmt_lines(b, out));
            }
            S::Match { cases, .. } => cases.iter().for_each(|c| stmt_lines(&c.body.stmts, out)),
            S::With { body, .. } => stmt_lines(&body.stmts, out),
            S::Par { body, .. } => match body {
                j::ParBody::Block(b) | j::ParBody::For { body: b, .. } => stmt_lines(b, out),
            },
            S::Select(arms) => arms.iter().for_each(|a| stmt_lines(&a.body.stmts, out)),
            _ => {}
        }
    }
}

struct Scan {
    runs: Vec<Run>,
    /// Lines whose first code token is `|`, with the span of the name after it: variants of a
    /// sum in block layout (R1314).
    bars: Vec<(u32, Span)>,
}

/// The doc runs and variant lines of a syntax tree.
fn scan(cst: &yan_cst::Cst, surface: Surface) -> Scan {
    let marker = if surface == Surface::Yn { "---" } else { "#:" };
    let mut runs: Vec<Run> = Vec::new();
    let mut open: Vec<(u32, u32, u32, String)> = Vec::new();
    let mut open_depth = 0;
    let mut comment_lines: HashSet<u32> = HashSet::new();
    let mut bars: Vec<(u32, Span)> = Vec::new();
    let mut bar: Option<u32> = None;
    let mut last_code_line = 0;
    let mut depth: u32 = 0;
    let close = |open: &mut Vec<(u32, u32, u32, String)>,
                 depth: u32,
                 next: Option<(u32, u32)>,
                 comment_lines: &HashSet<u32>,
                 runs: &mut Vec<Run>| {
        if open.is_empty() {
            return;
        }
        let lines = std::mem::take(open);
        let last = lines.last().map_or(0, |l| l.0);
        let blank_after = match next {
            Some((n, _)) => (last + 1..n).any(|l| !comment_lines.contains(&l)),
            None => true,
        };
        let text: Vec<&str> = lines.iter().map(|l| l.3.as_str()).collect();
        let origin = lines.iter().map(|l| (l.0, l.2)).collect();
        runs.push(Run {
            markers: lines.iter().map(|l| (l.0, l.1)).collect(),
            marker,
            doc: Doc::written(text.join("\n"), origin),
            next,
            blank_after,
            depth,
        });
    };
    for (line, col, t) in yan_cst::positioned(&cst.syntax()) {
        match t.kind() {
            Tk::Comment | Tk::DocComment => {
                comment_lines.insert(line);
                let text = t.text();
                let is_doc = match surface {
                    Surface::Yn => t.kind() == Tk::DocComment,
                    _ => text.starts_with("#:"),
                };
                let own_line = last_code_line < line;
                if !is_doc || !own_line {
                    continue;
                }
                let joins = open.last().is_some_and(|l| l.0 + 1 == line && l.1 == col);
                if !joins {
                    close(
                        &mut open,
                        open_depth,
                        Some((line, col)),
                        &comment_lines,
                        &mut runs,
                    );
                }
                let rest = &text[marker.len()..];
                let body = rest.strip_prefix(' ').unwrap_or(rest);
                let at = col + (text.len() - body.len()) as u32;
                open_depth = depth;
                open.push((line, col, at, body.trim_end().to_owned()));
            }
            Tk::Token => {
                close(
                    &mut open,
                    open_depth,
                    Some((line, col)),
                    &comment_lines,
                    &mut runs,
                );
                if let Some(l) = bar.take() {
                    let end_col = col + t.text().len() as u32;
                    bars.push((
                        l,
                        Span {
                            line,
                            col,
                            end_line: line,
                            end_col,
                        },
                    ));
                }
                if last_code_line < line && t.text() == "|" {
                    bar = Some(line);
                }
                last_code_line = line;
                match t.text() {
                    "(" | "[" | "{" => depth += 1,
                    ")" | "]" | "}" => depth = depth.saturating_sub(1),
                    _ => {}
                }
            }
            _ => {}
        }
    }
    close(&mut open, open_depth, None, &comment_lines, &mut runs);
    Scan { runs, bars }
}

struct Builder {
    out: DocIndex,
    above: HashMap<Target, Run>,
    names: HashMap<Target, Span>,
    surface: Surface,
}

impl Builder {
    #[allow(clippy::too_many_arguments)]
    fn push(
        &mut self,
        item: &str,
        path: Vec<u32>,
        position: Position,
        name: &str,
        at: Span,
        doc: Doc,
        spelling: Spelling,
    ) {
        self.out.records.push(DocRecord {
            item: item.to_owned(),
            path,
            position,
            name: name.to_owned(),
            at,
            doc,
            spelling,
            inherited_from: None,
        });
    }

    /// The doc of a declaration that takes a docstring: the docstring, else the run above it,
    /// which is N58 in Yan Agent (and E145 beside a docstring, R1313).
    fn own(
        &mut self,
        item: &str,
        written: Option<&Doc>,
        run: Option<Run>,
    ) -> Option<(Doc, Spelling)> {
        match (written, run) {
            (Some(d), Some(r)) => {
                let same = d.origin.first().map(|o| o.0) == r.doc.origin.first().map(|o| o.0);
                if !same {
                    self.out.doubled.push((item.to_owned(), d.clone()));
                }
                Some((d.clone(), Spelling::Docstring))
            }
            (Some(d), None) => Some((d.clone(), Spelling::Docstring)),
            (None, Some(r)) => {
                let doc = r.doc.clone();
                if self.surface == Surface::Yag {
                    self.out.moved.push((item.to_owned(), r));
                }
                Some((doc, Spelling::Above))
            }
            (None, None) => None,
        }
    }

    fn item(&mut self, k: usize, it: &j::Item) {
        use j::ItemKind as K;
        let name = it.kind.name().to_owned();
        let run = self.above.remove(&Target::Item(k));
        match &it.kind {
            K::Func(f) | K::Lemma(f) | K::Sub(f) => {
                let written = f.body.as_ref().and_then(|b| b.doc.as_ref());
                let own = self.own(&name, written, run);
                self.func(k, None, &name, it.name_span, f, own);
            }
            K::Record(r) => {
                let own = self.own(&name, r.doc.as_ref(), run);
                let attrs = own
                    .as_ref()
                    .and_then(|(d, _)| d.section("Attributes").cloned());
                if let Some((d, s)) = own {
                    self.push(&name, Vec::new(), Position::Item, &name, it.name_span, d, s);
                }
                let args = own_args(&self.out, &name);
                self.tparams(&name, &r.tparams, args.as_ref());
                for (n, f) in r.fields.iter().enumerate() {
                    let run = self.above.remove(&Target::Field(k, n));
                    self.sub(
                        &name,
                        n,
                        Position::Field,
                        &f.name,
                        Span::default(),
                        attrs.as_ref(),
                        run,
                    );
                }
            }
            K::Trait(t) => {
                let own = self.own(&name, t.doc.as_ref(), run);
                if let Some((d, s)) = own {
                    self.push(&name, Vec::new(), Position::Item, &name, it.name_span, d, s);
                }
                for (n, (_, f)) in t.sigs.iter().enumerate() {
                    let path = format!("{name}.{}", f.name);
                    let run = self.above.remove(&Target::Method(k, n));
                    let written = f.body.as_ref().and_then(|b| b.doc.as_ref());
                    // A signature written with `...` takes a `#:` run above it (R1313).
                    let own = match (written, run, &f.body) {
                        (None, Some(r), None) => Some((r.doc, Spelling::Above)),
                        (w, r, _) => self.own(&path, w, r),
                    };
                    self.func(k, Some(n), &path, f.name_span, f, own);
                }
            }
            K::Impl(i) => {
                if let Some(r) = run {
                    self.push(
                        &name,
                        Vec::new(),
                        Position::Item,
                        &name,
                        it.name_span,
                        r.doc,
                        Spelling::Above,
                    );
                }
                let owner = yan_yag::print_type(&i.for_ty);
                for (n, (_, f)) in i.fns.iter().enumerate() {
                    let path = format!("{owner}.{}", f.name);
                    let run = self.above.remove(&Target::Method(k, n));
                    let written = f.body.as_ref().and_then(|b| b.doc.as_ref());
                    let own = self.own(&path, written, run);
                    self.func(k, Some(n), &path, f.name_span, f, own);
                }
            }
            K::Type(t) => {
                let doc = run.map(|r| r.doc);
                let variants = doc.as_ref().and_then(|d| d.section("Variants").cloned());
                if let Some(d) = doc {
                    self.push(
                        &name,
                        Vec::new(),
                        Position::Item,
                        &name,
                        it.name_span,
                        d,
                        Spelling::Above,
                    );
                }
                let args = own_args(&self.out, &name);
                self.tparams(&name, &t.tparams, args.as_ref());
                if let j::TypeRhs::Sum(vs) = &t.rhs {
                    for (n, v) in vs.iter().enumerate() {
                        let run = self.above.remove(&Target::Variant(k, n));
                        let at = self
                            .names
                            .get(&Target::Variant(k, n))
                            .copied()
                            .unwrap_or_default();
                        self.sub(
                            &name,
                            n,
                            Position::Variant,
                            &v.name,
                            at,
                            variants.as_ref(),
                            run,
                        );
                        for (f_k, f) in v.fields.iter().enumerate() {
                            let entry = variants.as_ref().and_then(|s| {
                                let full = format!("{}.{}", v.name, f.name);
                                s.entries.iter().find(|e| e.name == full)
                            });
                            if let Some(e) = entry {
                                let at = Span::default();
                                let path = vec![0, n as u32, f_k as u32];
                                self.push(
                                    &name,
                                    path,
                                    Position::VariantField,
                                    &f.name,
                                    at,
                                    entry_doc(e),
                                    Spelling::Entry,
                                );
                            }
                        }
                    }
                }
            }
            K::Const { .. } | K::Extern(_) => {
                if let Some(r) = run {
                    self.push(
                        &name,
                        Vec::new(),
                        Position::Item,
                        &name,
                        it.name_span,
                        r.doc,
                        Spelling::Above,
                    );
                }
            }
            K::Verbatim(_) => {}
        }
    }

    /// A field or variant: a run above it, else its entry in the owner's section.
    #[allow(clippy::too_many_arguments)]
    fn sub(
        &mut self,
        item: &str,
        n: usize,
        position: Position,
        name: &str,
        at: Span,
        section: Option<&j::doc::Section>,
        run: Option<Run>,
    ) {
        let path = vec![0, n as u32];
        if let Some(r) = run {
            self.push(item, path, position, name, at, r.doc, Spelling::Above);
        } else if let Some(e) = section.and_then(|s| s.entries.iter().find(|e| e.name == name)) {
            self.push(
                item,
                path,
                position,
                name,
                at,
                entry_doc(e),
                Spelling::Entry,
            );
        }
    }

    fn tparams(&mut self, item: &str, tparams: &[j::TParam], args: Option<&j::doc::Section>) {
        let Some(args) = args else {
            return;
        };
        for tp in tparams {
            let (j::TParam::Type { name, .. } | j::TParam::Value { name, .. }) = tp;
            if let Some(e) = args.entries.iter().find(|e| e.name == *name) {
                self.push(
                    item,
                    Vec::new(),
                    Position::TypeParam,
                    name,
                    Span::default(),
                    entry_doc(e),
                    Spelling::Entry,
                );
            }
        }
    }

    fn func(
        &mut self,
        k: usize,
        meth: Option<usize>,
        path: &str,
        at: Span,
        f: &j::FuncDef,
        own: Option<(Doc, Spelling)>,
    ) {
        let args = own.as_ref().and_then(|(d, _)| d.section("Args").cloned());
        if let Some((d, s)) = own {
            self.push(path, Vec::new(), Position::Item, &f.name, at, d, s);
        }
        let values = f.params.iter().filter_map(|p| match p {
            j::Param::Value { name, span, .. } => Some((name, *span)),
            j::Param::Pack { name, .. } => Some((name, Span::default())),
            j::Param::Slash => None,
        });
        for (n, (name, span)) in values.enumerate() {
            let run = self.above.remove(&Target::Param(k, meth, n));
            let node = vec![0, n as u32];
            if let Some(r) = run {
                self.push(
                    path,
                    node,
                    Position::Param,
                    name,
                    span,
                    r.doc,
                    Spelling::Above,
                );
            } else if let Some(e) = args
                .as_ref()
                .and_then(|s| s.entries.iter().find(|e| e.name == *name))
            {
                self.push(
                    path,
                    node,
                    Position::Param,
                    name,
                    span,
                    entry_doc(e),
                    Spelling::Entry,
                );
            }
        }
        self.tparams(path, &f.tparams, args.as_ref());
    }

    /// D4 (R1316): an impl method with no doc takes its trait method's.
    fn inherit(&mut self, m: &j::Module) {
        for it in &m.items {
            let j::ItemKind::Impl(i) = &it.kind else {
                continue;
            };
            let Some(tr) = i.trait_.last() else {
                continue;
            };
            let owner = yan_yag::print_type(&i.for_ty);
            for (_, f) in &i.fns {
                let path = format!("{owner}.{}", f.name);
                if self.out.item(&path).is_some() {
                    continue;
                }
                let from = format!("{tr}.{}", f.name);
                let Some(source) = self.out.item(&from).cloned() else {
                    continue;
                };
                self.out.records.push(DocRecord {
                    item: path,
                    name: f.name.clone(),
                    at: f.name_span,
                    inherited_from: Some(from),
                    ..source
                });
            }
        }
    }
}

/// The `Args:` section of the item `name`'s own doc.
fn own_args(index: &DocIndex, name: &str) -> Option<j::doc::Section> {
    index.item(name)?.doc.section("Args").cloned()
}

/// An entry's doc.
fn entry_doc(e: &j::doc::Entry) -> Doc {
    Doc::new(e.text.clone())
}

/// `sub_items` enables W861, the opt-in missing sub-item doc lint (`yan.toml`, R848).
pub(crate) fn lint(
    file: &str,
    index: &DocIndex,
    m: &j::Module,
    surface: Surface,
    sub_items: bool,
) -> Vec<Diagnostic> {
    let names = item_names(m);
    let mut out = Vec::new();
    for run in &index.stray {
        out.push(stray(file, run, surface));
    }
    for (item, d) in &index.doubled {
        if let Some(&(line, col)) = d.origin.first() {
            let span = Span {
                line,
                col: col.saturating_sub(3).max(1),
                end_line: line,
                end_col: col.max(4),
            };
            out.push(
                Diagnostic::error(
                    "E145",
                    file,
                    span,
                    "\"\"\"",
                    yan_diag::message("E145", &[("name", item)]),
                )
                .with_item(item),
            );
        }
    }
    for (item, r) in &index.moved {
        let (line, col) = r.markers[0];
        let span = Span {
            line,
            col,
            end_line: line,
            end_col: col + 2,
        };
        let mut d = Diagnostic::error("N58", file, span, "#:", yan_diag::message("N58", &[]))
            .with_item(item);
        d.severity = Severity::Note;
        out.push(d);
    }
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => {
                let gen_ = matches!(it.kind, j::ItemKind::Sub(_));
                out.extend(func(
                    file,
                    index,
                    &names,
                    surface,
                    &f.name,
                    f,
                    it.vis.is_pub(),
                    sub_items,
                    gen_,
                ));
            }
            j::ItemKind::Trait(t) => {
                for (_, f) in &t.sigs {
                    let path = format!("{}.{}", t.name, f.name);
                    out.extend(func(
                        file, index, &names, surface, &path, f, false, false, false,
                    ));
                }
            }
            j::ItemKind::Impl(i) => {
                let owner = yan_yag::print_type(&i.for_ty);
                for (_, f) in &i.fns {
                    let path = format!("{owner}.{}", f.name);
                    out.extend(func(
                        file, index, &names, surface, &path, f, false, false, false,
                    ));
                }
            }
            j::ItemKind::Record(r) => {
                if let Some(rec) = index.item(&r.name).filter(|r| r.inherited_from.is_none()) {
                    if surface == Surface::Yag {
                        out.extend(foreign(file, &rec.doc, &r.name, true));
                    }
                    let fields: Vec<&str> = r.fields.iter().map(|f| f.name.as_str()).collect();
                    out.extend(unknown_entries(
                        file,
                        &rec.doc,
                        "Attributes",
                        &r.name,
                        &fields,
                    ));
                }
            }
            j::ItemKind::Type(t) => {
                if let (Some(rec), j::TypeRhs::Sum(vs)) = (index.item(&t.name), &t.rhs) {
                    let mut known: Vec<String> = Vec::new();
                    for v in vs {
                        known.push(v.name.clone());
                        known.extend(v.fields.iter().map(|f| format!("{}.{}", v.name, f.name)));
                    }
                    let known: Vec<&str> = known.iter().map(String::as_str).collect();
                    out.extend(unknown_entries(file, &rec.doc, "Variants", &t.name, &known));
                }
            }
            _ => {}
        }
    }
    out
}

/// W866 at a run's first marker, with the fix that makes each marker a plain comment.
fn stray(file: &str, run: &Run, surface: Surface) -> Diagnostic {
    let (line, col) = run.markers[0];
    let len = run.marker.len() as u32;
    let at = |&(line, col): &(u32, u32)| Span {
        line,
        col,
        end_line: line,
        end_col: col + len,
    };
    let plain = if surface == Surface::Yn { "--" } else { "#" };
    let spans: Vec<Span> = run.markers.iter().map(at).collect();
    let mut d = Diagnostic::error(
        "W866",
        file,
        at(&(line, col)),
        run.marker,
        yan_diag::message("W866", &[]),
    )
    .with_edits(
        Applicability::Auto,
        yan_diag::message("W866.fix", &[]),
        &spans,
        run.marker,
        plain,
    );
    d.severity = Severity::Warning;
    d
}

/// A diagnostic at bytes `col..col + len` of line `k` of `doc`, quoting them; none when the doc
/// was not written in this source.
fn at_doc(doc: &Doc, k: usize, col: usize, len: usize) -> Option<(Span, String)> {
    let text = doc.line(k)?.get(col..col + len)?.to_owned();
    let (line, c) = doc.at(k, col)?;
    Some((
        Span {
            line,
            col: c,
            end_line: line,
            end_col: c + len as u32,
        },
        text,
    ))
}

fn warn(file: &str, code: &str, at: (Span, String), item: &str, msg: String) -> Diagnostic {
    let mut d = Diagnostic::error(code, file, at.0, &at.1, msg).with_item(item);
    d.severity = if code.starts_with('W') {
        Severity::Warning
    } else if code.starts_with('N') {
        Severity::Note
    } else {
        Severity::Error
    };
    d
}

/// W860 for entries of `tag` in `doc` that name none of `known`.
fn unknown_entries(
    file: &str,
    doc: &Doc,
    tag: &str,
    item: &str,
    known: &[&str],
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let Some(sec) = doc.section(tag) else {
        return out;
    };
    for e in sec
        .entries
        .iter()
        .filter(|e| !known.contains(&e.name.as_str()))
    {
        let col = doc
            .line(e.line)
            .and_then(|l| l.find(e.name.as_str()))
            .unwrap_or(0);
        if let Some(at) = at_doc(doc, e.line, col, e.name.len()) {
            let text = match tag {
                "Attributes" => yan_diag::message("W860.attributes", &[("name", &e.name)]),
                "Variants" => yan_diag::message("W860.variants", &[("name", &e.name)]),
                _ => yan_diag::message("W860", &[("name", &e.name)]),
            };
            out.push(warn(file, "W860", at, item, text));
        }
    }
    out
}

/// The lints of one function's docs: W831 to W833, W860, E280, E281, W861 and N41 to N43, N60.
#[allow(clippy::too_many_arguments)]
fn func(
    file: &str,
    index: &DocIndex,
    names: &HashSet<String>,
    surface: Surface,
    path: &str,
    f: &j::FuncDef,
    is_pub: bool,
    sub_items: bool,
    generator: bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let own = index.item(path).filter(|r| r.inherited_from.is_none());
    let doc = own.map(|r| &r.doc);
    if let Some(d) = doc {
        if surface == Surface::Yag {
            out.extend(foreign(file, d, path, false));
        }
        out.extend(prose(file, d, names, surface, path));
        let unit = f.ret.as_ref().and_then(|r| r.ty.as_ref()).is_none();
        let yields = generator || f.body.as_ref().is_some_and(|b| has_yield(&b.stmts));
        for sec in &d.sections {
            let wrong = match sec.tag {
                "Returns" if unit => Some("W860.returns_on_unit"),
                "Yields" if !yields => Some("W860.yields_without_yield"),
                _ => None,
            };
            if let Some(key) = wrong {
                let line = d.line(sec.line).unwrap_or("");
                let col = line.len() - line.trim_start().len();
                if let Some(at) = at_doc(d, sec.line, col, sec.tag.len() + 1) {
                    out.push(warn(
                        file,
                        "W860",
                        at,
                        path,
                        yan_diag::message(key, &[("name", &f.name)]),
                    ));
                }
            }
        }
        for sec in d
            .sections
            .iter()
            .filter(|s| matches!(s.tag, "Uses" | "Fails"))
        {
            let written = if sec.tag == "Uses" { uses(f) } else { fails(f) };
            let said: HashSet<&str> = sec
                .text
                .split([',', '\n'])
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .collect();
            let sig: HashSet<&str> = written.iter().map(String::as_str).collect();
            if said != sig {
                let mut sig: Vec<&str> = sig.into_iter().collect();
                sig.sort_unstable();
                let section = format!("{}:", sec.tag);
                let line = d.line(sec.line).unwrap_or("");
                let col = line.len() - line.trim_start().len();
                if let Some(at) = at_doc(d, sec.line, col, section.len()) {
                    let msg = yan_diag::message(
                        "W832",
                        &[("section", &section), ("signature", &sig.join(", "))],
                    );
                    out.push(warn(file, "W832", at, path, msg));
                }
            }
        }
    }
    if surface == Surface::Yag {
        out.extend(params(file, index, path, f, doc, is_pub && sub_items));
    }
    out
}

fn has_yield(stmts: &[j::Stmt]) -> bool {
    use j::StmtKind as S;
    stmts.iter().any(|s| match &s.kind {
        S::Yield(_) => true,
        S::If { arms, els } => {
            arms.iter().any(|(_, b)| has_yield(&b.stmts))
                || els.as_ref().is_some_and(|b| has_yield(&b.stmts))
        }
        S::While { body, .. } | S::For { body, .. } | S::Unsafe(body) => has_yield(body),
        S::Match { cases, .. } => cases.iter().any(|c| has_yield(&c.body.stmts)),
        S::With { body, .. } => has_yield(&body.stmts),
        _ => false,
    })
}

/// W831 links to nothing and W833 `text` fences that parse as code, in a doc's prose lines.
fn prose(
    file: &str,
    d: &Doc,
    names: &HashSet<String>,
    surface: Surface,
    item: &str,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let lines: Vec<&str> = d.text.lines().collect();
    let fences = j::doc::fences(lines.iter().copied());
    for (k, line) in lines.iter().enumerate() {
        if let Some(fe) = fences
            .iter()
            .find(|fe| fe.close == Some(k) && fe.tag == "text")
        {
            let body: Vec<&str> = fe.body.iter().map(|l| l.trim_start()).collect();
            if is_code(&body.join("\n"), surface)
                && let Some(at) = at_doc(d, fe.open, fe.indent + 3, 4)
            {
                out.push(warn(file, "W833", at, item, yan_diag::message("W833", &[])));
            }
        }
        if fences
            .iter()
            .any(|fe| fe.open <= k && fe.close.is_none_or(|c| k <= c))
        {
            continue;
        }
        for (col, name) in links(line) {
            if !names.contains(name)
                && let Some(at) = at_doc(d, k, col, name.len())
            {
                out.push(warn(
                    file,
                    "W831",
                    at,
                    item,
                    yan_diag::message("W831", &[("name", name)]),
                ));
            }
        }
    }
    out
}

/// N41 to N43 and N60: parameter, attribute, member and result docs written in the Python
/// conventions.
fn foreign(file: &str, d: &Doc, item: &str, is_class: bool) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let lines: Vec<&str> = d.text.lines().collect();
    for (k, l) in lines.iter().enumerate() {
        let t = l.trim();
        let numpy = |head: &str| {
            t == head
                && lines.get(k + 1).is_some_and(|n| {
                    let n = n.trim();
                    !n.is_empty() && n.chars().all(|c| c == '-')
                })
        };
        let code = if !is_class
            && (t.starts_with(":param ")
                || t.starts_with(":type ")
                || t == "Arguments:"
                || numpy("Parameters"))
        {
            Some("N42")
        } else if is_class && (t == "Attributes:" || numpy("Attributes")) {
            Some("N41")
        } else if is_class && (t == "Members:" || numpy("Members")) {
            Some("N43")
        } else if !is_class
            && (t.starts_with(":returns:")
                || t.starts_with(":return:")
                || t.starts_with(":rtype:")
                || numpy("Returns")
                || numpy("Yields"))
        {
            Some("N60")
        } else {
            None
        };
        let col = l.len() - l.trim_start().len();
        if let Some(code) = code
            && let Some(at) = at_doc(d, k, col, t.len().max(1))
        {
            out.push(warn(file, code, at, item, yan_diag::message(code, &[])));
        }
    }
    out
}

/// E280, E281, W860 and W861 for the parameter docs of a function (R846 to R849, R1315).
fn params(
    file: &str,
    index: &DocIndex,
    path: &str,
    f: &j::FuncDef,
    doc: Option<&Doc>,
    want_all: bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let values: Vec<(&str, &j::Type, Span)> = f
        .params
        .iter()
        .filter_map(|p| match p {
            j::Param::Value { name, ty, span, .. } => Some((name.as_str(), ty, *span)),
            j::Param::Pack { name, ty } => Some((name.as_str(), ty, Span::default())),
            j::Param::Slash => None,
        })
        .collect();
    let tparams: Vec<&str> = f
        .tparams
        .iter()
        .map(|tp| match tp {
            j::TParam::Type { name, .. } | j::TParam::Value { name, .. } => name.as_str(),
        })
        .collect();
    let above: HashSet<&str> = index
        .under(path)
        .filter(|r| r.position == Position::Param && r.spelling == Spelling::Above)
        .map(|r| r.name.as_str())
        .collect();
    let entries = doc
        .and_then(|d| d.section("Args"))
        .map_or(&[][..], |s| &s.entries[..]);
    for e in entries {
        let Some(d) = doc else { break };
        let col = d
            .line(e.line)
            .and_then(|l| l.find(e.name.as_str()))
            .unwrap_or(0);
        let Some(at) = at_doc(d, e.line, col, e.name.len()) else {
            continue;
        };
        let Some((_, ty, _)) = values.iter().find(|(n, _, _)| *n == e.name) else {
            if !tparams.contains(&e.name.as_str()) {
                out.push(warn(
                    file,
                    "W860",
                    at,
                    path,
                    yan_diag::message("W860", &[("name", &e.name)]),
                ));
            }
            continue;
        };
        if above.contains(e.name.as_str()) {
            out.push(warn(
                file,
                "E280",
                at.clone(),
                path,
                yan_diag::message("E280", &[("name", &e.name)]),
            ));
        }
        if let Some(written) = &e.ty {
            let sig = yan_yag::print_type(ty);
            let squash = |s: &str| s.split_whitespace().collect::<String>();
            if squash(written) != squash(&sig) {
                let msg = yan_diag::message(
                    "E281",
                    &[("name", &e.name), ("written", written), ("signature", &sig)],
                );
                out.push(warn(file, "E281", at, path, msg));
            }
        }
    }
    if want_all {
        for (name, _, span) in values.iter().filter(|(n, _, _)| *n != "self") {
            let documented = index
                .sub(path, Position::Param, name)
                .is_some_and(|r| !r.doc.is_missing());
            if documented || span.line == 0 {
                continue;
            }
            let at = Span {
                end_line: span.line,
                end_col: span.col + name.len() as u32,
                ..*span
            };
            out.push(warn(
                file,
                "W861",
                (at, (*name).to_owned()),
                path,
                yan_diag::message("W861", &[("name", name)]),
            ));
        }
    }
    out
}

/// `[Name]` links in a doc line, by byte column of the name.
pub fn links(line: &str) -> Vec<(usize, &str)> {
    let mut out = Vec::new();
    let b = line.as_bytes();
    for (i, _) in line.match_indices('[') {
        let word_before = i > 0 && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_');
        let Some(len) = line[i + 1..].find(']') else {
            continue;
        };
        let name = &line[i + 1..i + 1 + len];
        let ident = name.split('.').all(|p| {
            p.chars()
                .next()
                .is_some_and(|c| c.is_alphabetic() || c == '_')
                && p.chars().all(|c| c.is_alphanumeric() || c == '_')
        });
        if !word_before && ident && line.as_bytes().get(i + 2 + len) != Some(&b'(') {
            out.push((i + 1, name));
        }
    }
    out
}

fn item_names(m: &j::Module) -> HashSet<String> {
    let mut out = HashSet::new();
    for it in &m.items {
        match &it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => {
                out.insert(f.name.clone());
            }
            j::ItemKind::Record(r) => {
                out.insert(r.name.clone());
            }
            j::ItemKind::Type(t) => {
                out.insert(t.name.clone());
                if let j::TypeRhs::Sum(vs) = &t.rhs {
                    out.extend(vs.iter().map(|v| v.name.clone()));
                }
            }
            j::ItemKind::Trait(t) => {
                out.insert(t.name.clone());
                out.extend(t.sigs.iter().map(|(_, f)| format!("{}.{}", t.name, f.name)));
            }
            j::ItemKind::Const { name, .. } => {
                out.insert(name.clone());
            }
            j::ItemKind::Impl(_) | j::ItemKind::Extern(_) | j::ItemKind::Verbatim(_) => {}
        }
    }
    out
}

/// The capabilities a function's `uses` clause names, by alias where it gives one.
pub fn uses(f: &j::FuncDef) -> Vec<String> {
    match &f.uses {
        Some(j::Uses::Caps(cs)) => cs
            .iter()
            .map(|c| c.alias.clone().unwrap_or_else(|| c.path.join(".")))
            .collect(),
        _ => Vec::new(),
    }
}

/// The types a function's `fail` clause names, as Yan Agent text.
pub fn fails(f: &j::FuncDef) -> Vec<String> {
    f.ret
        .iter()
        .flat_map(|r| r.fail.iter().map(yan_yag::print_type))
        .collect()
}

/// Whether a `text` fence's body parses as statements of the file's surface.
fn is_code(body: &str, surface: Surface) -> bool {
    if body.trim().is_empty() {
        return false;
    }
    let indented: String = body.lines().map(|l| format!("    {l}\n")).collect();
    match surface {
        Surface::Yag => {
            let src = format!("def doc_probe():\n{indented}");
            let (m, d) = yan_yag::parse("doc", &src, true);
            m.is_some() && d.iter().all(|d| d.severity != Severity::Error)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn yag(src: &str) -> DocIndex {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.iter().all(|d| d.severity != Severity::Error), "{d:?}");
        index(&m.unwrap(), &yan_yag::syntax(src), Surface::Yag)
    }

    fn summaries(i: &DocIndex) -> Vec<(String, Position, String, String)> {
        i.records
            .iter()
            .map(|r| {
                (
                    r.item.clone(),
                    r.position,
                    r.name.clone(),
                    r.doc.summary.clone(),
                )
            })
            .collect()
    }

    #[test]
    fn every_position_has_one_record() {
        let src = "\"\"\"Mod.\"\"\"\n\n#: A shape.\ntype Shape =\n    #: Round.\n    | Circle(r: float)\n    | Dot()\n\n#: The limit.\nmax_items: int = 10\n\nclass P:\n    \"\"\"A point.\n\n    Attributes:\n        y: down\n    \"\"\"\n    #: across\n    x: int\n    y: int\n\ndef f(\n    #: the a\n    a: int,\n    b: int,\n) -> int:\n    \"\"\"Adds.\n\n    Args:\n        b: the b\n    \"\"\"\n    return a + b\n";
        let i = yag(src);
        assert_eq!(i.module.as_ref().unwrap().summary, "Mod.");
        let r = |item: &str, p: Position, n: &str, s: &str| {
            (item.to_owned(), p, n.to_owned(), s.to_owned())
        };
        assert_eq!(
            summaries(&i),
            [
                r("Shape", Position::Item, "Shape", "A shape."),
                r("Shape", Position::Variant, "Circle", "Round."),
                r("max_items", Position::Item, "max_items", "The limit."),
                r("P", Position::Item, "P", "A point."),
                r("P", Position::Field, "x", "across"),
                r("P", Position::Field, "y", "down"),
                r("f", Position::Item, "f", "Adds."),
                r("f", Position::Param, "a", "the a"),
                r("f", Position::Param, "b", "the b"),
            ]
        );
        assert_eq!(
            i.sub("f", Position::Param, "a").unwrap().spelling,
            Spelling::Above
        );
        assert_eq!(
            i.sub("f", Position::Param, "b").unwrap().spelling,
            Spelling::Entry
        );
        assert_eq!(
            i.sub("Shape", Position::Variant, "Circle").unwrap().path,
            [0, 0]
        );
        assert!(i.stray.is_empty() && i.doubled.is_empty());
    }

    #[test]
    fn stray_runs_doubled_docs_and_moved_runs() {
        let src = "#: Nothing.\n\nx: int = 1\n\n#: Adds.\ndef f(a: int) -> int:\n    \"\"\"Adds one.\"\"\"\n    #: a statement\n    b = a\n    return b + 1\n\n#: Twice.\ndef g() -> int:\n    return 2\n";
        let i = yag(src);
        let stray: Vec<u32> = i.stray.iter().map(|r| r.markers[0].0).collect();
        assert_eq!(stray, [1, 8]);
        assert_eq!(i.doubled.len(), 1);
        assert_eq!(i.doubled[0].0, "f");
        assert_eq!(i.item("f").unwrap().doc.summary, "Adds one.");
        assert_eq!(i.moved.len(), 1);
        assert_eq!(i.item("g").unwrap().doc.summary, "Twice.");
    }

    #[test]
    fn impl_methods_inherit_trait_docs() {
        let src = "trait Sized:\n    \"\"\"Sizes.\"\"\"\n\n    #: The size.\n    def size(self: Self) -> int: ...\n\nclass Bag:\n    n: int\n\nimpl Sized for Bag:\n    def size(self: Self) -> int:\n        return self.n\n";
        let i = yag(src);
        let r = i.item("Bag.size").unwrap();
        assert_eq!(r.doc.summary, "The size.");
        assert_eq!(r.inherited_from.as_deref(), Some("Sized.size"));
    }

    #[test]
    fn yan_runs_attach_like_yan_agent_ones() {
        let src = "--- Shapes.\n\n--- A point.\ntype P = { x: int }\n\n--- Nothing.\n\nf() -> int =\n  1\n";
        let (ast, d) = yan_yn::parse("t.yn", src);
        assert!(d.is_empty(), "{d:?}");
        let (m, _) = yan_yn::lower("t.yn", src, &ast).unwrap();
        let i = index(&m, &ast.cst, Surface::Yn);
        assert_eq!(i.module.as_ref().unwrap().summary, "Shapes.");
        assert_eq!(i.item("P").unwrap().doc.summary, "A point.");
        let stray: Vec<u32> = i.stray.iter().map(|r| r.markers[0].0).collect();
        assert_eq!(stray, [6]);
    }
}
