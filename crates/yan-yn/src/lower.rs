//! Yan to the shared high-level IR (15.3): the surface-specific parts of elaboration. Clause
//! form becomes a match on the parameters, a block's last expression its result, the implicit
//! subject a lambda, and non-`pub` functions get the capabilities their bodies use.

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use yan_diag::{Diagnostic, Span};
use yan_hir as h;

use crate::ast::*;

/// A construct the shared IR has no node for yet, at the innermost statement or expression
/// that was being lowered (E017, R649).
#[derive(Debug)]
pub struct Unsupported {
    pub what: String,
    pub at: Option<Span>,
}

impl Unsupported {
    /// Keeps the innermost span: the first one set wins as the error propagates outward.
    fn at(mut self, span: Span) -> Self {
        self.at.get_or_insert(span);
        self
    }
}

type R<T> = Result<T, Unsupported>;

fn unsupported<T>(what: impl Into<String>) -> R<T> {
    Err(Unsupported {
        what: what.into(),
        at: None,
    })
}

/// Capabilities whose handler must resolve to a concrete type at compile time (7.3, E307).
const COMPILE_TIME_CAPS: [&str; 5] = ["alloc", "rand", "time", "sched", "fault"];

/// The std capabilities a body can name without declaring them (7.1).
const CAPS: [&str; 11] = [
    "io", "net", "fs", "time", "rand", "log", "metrics", "nondet", "shield", "env", "proc",
];

/// Where a file sits in its package, for `use` (15.2): its directory's module path, for `use .m`,
/// and every module path of the package, which `use` may name.
pub struct PackageCtx<'a> {
    pub dir: &'a [String],
    pub modules: &'a [String],
}

pub fn lower(file: &str, src: &str, m: &Module) -> R<(h::Module, Vec<Diagnostic>)> {
    lower_in(file, src, m, None)
}

pub fn lower_in(
    file: &str,
    src: &str,
    m: &Module,
    pkg: Option<&PackageCtx>,
) -> R<(h::Module, Vec<Diagnostic>)> {
    let inferred = infer_caps(m);
    let mut l = Lower {
        file,
        src,
        diags: Vec::new(),
        inferred,
        docs: m.docs().into_iter().map(|(l, c, t)| (l, (c, t))).collect(),
        doc: None,
        self_ty: named(&["Self"], Vec::new()),
        fresh: 0,
        expansion_left: MAX_MATCH_EXPANSION,
        work: 0,
        aliases: HashMap::new(),
        modules: HashMap::new(),
        ctors: ctor_fields(m),
    };
    let mut items = Vec::new();
    let mut reexports = Vec::new();
    for it in &m.items {
        if let ItemKind::Use(u) = &it.kind {
            if it.vis == Vis::Pub {
                match l.reexport(u, pkg, it.span) {
                    Ok(Some(r)) => reexports.push(r),
                    Ok(None) => {}
                    Err(e) => l.err(
                        "E017",
                        it.span,
                        &yan_diag::message("E017.unsupported", &[("what", &e.what)]),
                    ),
                }
                continue;
            }
            match l.use_alias(u, pkg, it.span) {
                Ok(()) => {}
                Err(e) => l.err(
                    "E017",
                    it.span,
                    &yan_diag::message("E017.unsupported", &[("what", &e.what)]),
                ),
            }
            continue;
        }
        l.expansion_left = MAX_MATCH_EXPANSION;
        l.work = 0;
        match l.item(it) {
            Ok(Some(i)) => items.push(i),
            Ok(None) => {}
            // R649: report the construct and go on lowering the other items.
            Err(u) => {
                let msg = yan_diag::message("E017.unsupported", &[("what", &u.what)]);
                l.err("E017", u.at.unwrap_or(it.span), &msg);
            }
        }
    }
    let module = h::Module {
        header: Vec::new(),
        attrs: m.attrs.iter().map(|a| l.attr(a)).collect::<R<_>>()?,
        doc: m
            .doc
            .clone()
            .map(h::doc::Doc::new)
            .or_else(|| l.module_doc(m)),
        items,
        reexports,
    };
    Ok((module, l.diags))
}

const MAX_MATCH_EXPANSION: usize = 8_192;

struct Lower<'a> {
    file: &'a str,
    src: &'a str,
    diags: Vec<Diagnostic>,
    inferred: HashMap<String, Vec<String>>,
    /// `---` lines by line number, with the column their text starts at.
    docs: HashMap<u32, (u32, String)>,
    /// The doc comment above the item being lowered.
    doc: Option<h::doc::Doc>,
    /// What an unannotated `self` is: the impl's type, else `Self`.
    self_ty: h::Type,
    /// Names made up by desugaring, numbered.
    fresh: usize,
    expansion_left: usize,
    work: usize,
    /// `use std.m as a`: `a` to the std module `m` (15.2, aliases only).
    aliases: HashMap<String, String>,
    /// `use billing.invoice as inv`: `inv` to the package module's path.
    modules: HashMap<String, Vec<String>>,
    /// Constructor name to its declared field names, for `..` in patterns.
    ctors: HashMap<String, Vec<String>>,
}

fn ctor_fields(m: &Module) -> HashMap<String, Vec<String>> {
    let names = |fs: &[Field]| fs.iter().map(|f| f.name.clone()).collect();
    let mut out = HashMap::new();
    for it in &m.items {
        let ItemKind::Type(t) = &it.kind else {
            continue;
        };
        match &t.rhs {
            TypeRhs::Record { fields, .. } => {
                out.insert(t.name.clone(), names(fields));
            }
            TypeRhs::Sum(vs) => {
                for v in vs {
                    out.insert(v.name.clone(), names(&v.fields));
                }
            }
            _ => {}
        }
    }
    out
}

fn mk(kind: h::ExprKind, span: Span) -> h::Expr {
    h::Expr {
        kind,
        span,
        paren: false,
    }
}

/// E540 for a date or time that does not exist or a zone the bundled tzdb lacks (R600), E541
/// for a zoned time in a gap or an unresolved fold of it (14.2). `None` when the literal is well formed.
fn invalid_temporal(text: &str) -> Option<(&'static str, String)> {
    use jiff::tz::AmbiguousOffset;
    let num = |r: std::ops::Range<usize>| text.get(r)?.parse::<i16>().ok();
    let date = jiff::civil::Date::new(num(0..4)?, num(5..7)? as i8, num(8..10)? as i8);
    let Ok(date) = date else {
        return Some(("E540", yan_diag::message("E540.date", &[("text", text)])));
    };
    let rest = text.get(11..)?;
    let clock = rest.split(['Z', '+', '[', '-']).next()?;
    let (hm, sec) = match clock
        .split_once(':')
        .and_then(|(h, r)| Some((h, r.split_once(':')?)))
    {
        Some((h, (m, s))) => ((h, m), s),
        None => {
            let (h, m) = clock.split_once(':')?;
            ((h, m), "0")
        }
    };
    let (sec, frac) = sec.split_once('.').unwrap_or((sec, ""));
    let nanos = format!("{frac:0<9}");
    let time = jiff::civil::Time::new(
        hm.0.parse().ok()?,
        hm.1.parse().ok()?,
        sec.parse().ok()?,
        nanos.get(..9)?.parse().ok()?,
    );
    let Ok(time) = time else {
        return Some(("E540", yan_diag::message("E540.time", &[("text", text)])));
    };
    let zone = rest.split_once('[')?.1.strip_suffix(']')?;
    let tz = jiff::tz::TimeZone::get(zone);
    if tz.is_err() && zone != "UTC" && !zone.starts_with(['+', '-']) {
        return Some(("E540", yan_diag::message("E540.zone", &[("id", zone)])));
    }
    let has_offset = rest.split('[').next()?.contains(['Z', '+', '-']);
    if has_offset {
        return None;
    }
    let tz = tz.ok()?;
    let dt = date.to_datetime(time);
    let why = match tz.to_ambiguous_zoned(dt).offset() {
        AmbiguousOffset::Unambiguous { .. } => return None,
        AmbiguousOffset::Gap { .. } => yan_diag::message("E541.gap", &[]),
        AmbiguousOffset::Fold { .. } => yan_diag::message("E541.fold", &[]),
    };
    Some((
        "E541",
        yan_diag::message("E541", &[("text", text), ("why", &why), ("zone", zone)]),
    ))
}

/// R1132: `S[if c then a else d]` with a diverging `d` is `if not c: d` and then `S[a]`; the
/// condition is evaluated once and the surviving branch after it, as the conditional does.
/// Returns the guard and rewrites `s` to the surviving value; None when `s` has no such form.
fn hoist_diverge(s: &mut Stmt) -> Option<Stmt> {
    let value = match &mut s.kind {
        StmtKind::Expr(e) | StmtKind::Let { value: e, .. } | StmtKind::Assign { value: e, .. } => e,
        StmtKind::Return(Some(e)) => e,
        _ => return None,
    };
    let ExprKind::If {
        cond,
        then,
        otherwise,
    } = &value.kind
    else {
        return None;
    };
    if has_is(cond) {
        return None;
    }
    let (test, div, keep) = match (&then.kind, &otherwise.kind) {
        (ExprKind::Diverge(_), ExprKind::Diverge(_)) => return None,
        (ExprKind::Diverge(d), _) => ((**cond).clone(), d, (**otherwise).clone()),
        (_, ExprKind::Diverge(d)) => (
            Expr {
                span: cond.span,
                kind: ExprKind::Unary(UnOp::Not, cond.clone()),
            },
            d,
            (**then).clone(),
        ),
        _ => return None,
    };
    let guard = Stmt {
        span: div.span,
        kind: StmtKind::If {
            branches: vec![(test, vec![(**div).clone()])],
            otherwise: None,
        },
    };
    *value = keep;
    Some(guard)
}

fn has_is(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Is { .. } => true,
        ExprKind::Paren(x) | ExprKind::Unary(_, x) => has_is(x),
        ExprKind::Binary(_, l, r) => has_is(l) || has_is(r),
        _ => false,
    }
}

fn stmt(kind: h::StmtKind, span: Span) -> h::Stmt {
    h::Stmt { kind, span }
}

fn named(path: &[&str], args: Vec<h::TArg>) -> h::Type {
    h::Type::Named {
        path: path.iter().map(|s| (*s).to_owned()).collect(),
        args,
    }
}

/// Whether a declared return type carries a value.
fn returns_value(sig: &Sig) -> bool {
    sig.ret
        .as_ref()
        .is_some_and(|t| !matches!(t.kind, TypeKind::Unit))
}

impl Lower<'_> {
    /// `use` binds a module alias and nothing else (15.2). A std module is reached by its last
    /// segment, so its alias is a rename of that root; a package module keeps its whole path.
    fn use_alias(&mut self, u: &UseDecl, pkg: Option<&PackageCtx>, at: Span) -> R<()> {
        if !u.relative && u.path.first().is_some_and(|r| r == "std") {
            let [_, module] = u.path.as_slice() else {
                return unsupported(yan_diag::message("E017.use_path_std", &[]));
            };
            if let Some(alias) = &u.alias {
                self.aliases.insert(alias.clone(), module.clone());
            }
            return Ok(());
        }
        let Some(pkg) = pkg else {
            return unsupported(yan_diag::message("E017.use_path_std", &[]));
        };
        let mut path: Vec<String> = if u.relative {
            pkg.dir.to_vec()
        } else {
            Vec::new()
        };
        path.extend(u.path.iter().cloned());
        let own_root = pkg
            .modules
            .iter()
            .any(|m| m.split('.').next() == Some(&path[0]));
        if !own_root {
            return unsupported(yan_diag::message("E017.use_path_std_2", &[]));
        }
        if !pkg.modules.contains(&path.join(".")) {
            let msg = yan_diag::message("E200.use", &[("path", &path.join("."))]);
            self.err("E200", at, &msg);
            return Ok(());
        }
        let alias = u
            .alias
            .clone()
            .unwrap_or_else(|| path[path.len() - 1].clone());
        self.modules.insert(alias, path);
        Ok(())
    }

    /// `pub use path.item as name` (RFC 0084 D5): one alias in the module's name table. The path
    /// names a module of this package or an item of one; the item itself is checked where it is
    /// resolved. The alias is not bound locally.
    fn reexport(
        &mut self,
        u: &UseDecl,
        pkg: Option<&PackageCtx>,
        at: Span,
    ) -> R<Option<h::Reexport>> {
        let Some(pkg) = pkg else {
            return unsupported(yan_diag::message("E017.pub_use_outside", &[]));
        };
        let mut path: Vec<String> = if u.relative {
            pkg.dir.to_vec()
        } else {
            Vec::new()
        };
        path.extend(u.path.iter().cloned());
        let is_module = |p: &[String]| pkg.modules.contains(&p.join("."));
        let module_part = if is_module(&path) {
            &path[..]
        } else {
            &path[..path.len() - 1]
        };
        if module_part.is_empty() || !is_module(module_part) {
            let msg = yan_diag::message("E200.reexport", &[("path", &path.join("."))]);
            self.err("E200", at, &msg);
            return Ok(None);
        }
        let name = u
            .alias
            .clone()
            .unwrap_or_else(|| path[path.len() - 1].clone());
        Ok(Some(h::Reexport {
            name,
            path,
            span: at,
        }))
    }

    /// A path whose first name is a `use` alias, with the alias replaced by the module path.
    fn expand(&self, path: &[String]) -> Vec<String> {
        match self.modules.get(&path[0]) {
            Some(m) => m.iter().chain(&path[1..]).cloned().collect(),
            None => path.to_vec(),
        }
    }

    fn err(&mut self, code: &str, span: Span, msg: &str) {
        let line = self.src.lines().nth(span.line as usize - 1).unwrap_or("");
        let lo = (span.col as usize - 1).min(line.len());
        let hi = if span.end_line == span.line {
            (span.end_col as usize - 1).clamp(lo, line.len())
        } else {
            line.len()
        };
        let quote = line.get(lo..hi).unwrap_or("");
        self.diags
            .push(Diagnostic::error(code, self.file, span, quote, msg));
    }

    /// The module's doc (13.1): the first run of `---` lines before the module's attributes and
    /// items, unless it ends directly above the first item, whose doc it then is.
    fn module_doc(&self, m: &Module) -> Option<h::doc::Doc> {
        let first = m.items.first().map(|i| i.span.line);
        let bound = m.attrs.iter().map(|a| a.span.line).chain(first).min();
        let start = *self
            .docs
            .keys()
            .filter(|&&l| bound.is_none_or(|b| l < b))
            .min()?;
        let mut end = start;
        while self.docs.contains_key(&(end + 1)) {
            end += 1;
        }
        if first == Some(end + 1) {
            return None;
        }
        self.doc_above(end + 1)
    }

    /// The consecutive `---` lines that end on the line before `line`.
    fn doc_above(&self, line: u32) -> Option<h::doc::Doc> {
        let mut lines = Vec::new();
        let mut l = line.checked_sub(1)?;
        while let Some((col, t)) = self.docs.get(&l) {
            lines.push((l, *col, t.as_str()));
            l = l.checked_sub(1)?;
        }
        if lines.is_empty() {
            return None;
        }
        lines.reverse();
        let text: Vec<&str> = lines.iter().map(|(_, _, t)| *t).collect();
        let origin = lines.iter().map(|&(l, c, _)| (l, c)).collect();
        Some(h::doc::Doc::written(text.join("\n"), origin))
    }

    fn attr(&mut self, a: &Attr) -> R<h::Decorator> {
        Ok(h::Decorator {
            span: a.span,
            path: a.name.split('.').map(str::to_owned).collect(),
            args: if a.args.is_empty() {
                None
            } else {
                Some(self.args(&a.args)?)
            },
        })
    }

    fn item(&mut self, it: &Item) -> R<Option<h::Item>> {
        let decorators = it.attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?;
        self.doc = self.doc_above(it.span.line);
        // The item's span starts at its first attribute; these kinds have no name span of
        // their own, so theirs starts at the declaration.
        let decl = Span {
            line: it
                .attrs
                .last()
                .map_or(it.span.line, |a| a.span.end_line + 1),
            ..it.span
        };
        let (kind, name_span) = match &it.kind {
            ItemKind::Fn(f) => {
                let mut def = self.fn_def(&f.sig, Some(&f.body), !it.vis.is_pub())?;
                def.unsafe_at = f.unsafe_;
                let span = f.sig.name_span;
                match f.kind {
                    FnKind::Plain => (h::ItemKind::Func(def), span),
                    FnKind::Lemma => (h::ItemKind::Lemma(def), span),
                    FnKind::Gen => return unsupported("generators"),
                    FnKind::Sub => (h::ItemKind::Sub(def), span),
                }
            }
            ItemKind::Type(t) => (self.type_def(t)?, t.name_span),
            ItemKind::Const(c) => (
                h::ItemKind::Const {
                    name: c.name.clone(),
                    ty: self.ty(&c.ty)?,
                    value: self.expr(&c.value)?,
                },
                decl,
            ),
            ItemKind::Trait(t) => (h::ItemKind::Trait(self.trait_def(t)?), decl),
            ItemKind::Impl(i) => (h::ItemKind::Impl(self.impl_def(i)?), decl),
            ItemKind::Extern(x) => (h::ItemKind::Extern(self.extern_def(x)?), decl),
            ItemKind::Use(_) => return Ok(None),
        };
        Ok(Some(h::Item {
            decorators,
            vis: it.vis,
            kind,
            span: it.span,
            name_span,
        }))
    }

    fn extern_def(&mut self, x: &ExternDef) -> R<h::Extern> {
        let mut items = Vec::new();
        for xi in &x.items {
            items.push(match xi {
                XItem::Fn {
                    attrs,
                    safe,
                    name,
                    params,
                    ret,
                    from,
                    uses_none,
                    nonblocking,
                    span,
                } => {
                    if !from.is_empty()
                        || attrs.iter().any(|a| {
                            !matches!(
                                a.name.as_str(),
                                "access" | "stack" | "errno" | "last_error" | "thread_affine"
                            )
                        })
                    {
                        return unsupported(yan_diag::message("E017.attributes_other_than_2", &[]));
                    }
                    let mut ps = Vec::new();
                    let mut variadic = false;
                    for p in params {
                        match p {
                            XParam::Variadic => variadic = true,
                            XParam::Typed {
                                name,
                                callback,
                                ty,
                                default,
                            } => ps.push(h::XParam {
                                name: name.clone(),
                                callback: callback.map(|c| match c {
                                    Callback::Scoped => h::Callback::Scoped,
                                    Callback::Escaping => h::Callback::Escaping,
                                }),
                                ty: self.ty(ty)?,
                                ty_span: ty.span,
                                default: default.as_ref().map(|d| self.expr(d)).transpose()?,
                            }),
                        }
                    }
                    h::XItem::Fn {
                        attrs: attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?,
                        safe: *safe,
                        name: name.clone(),
                        name_span: self.find(*span, name),
                        params: ps,
                        variadic,
                        ret: match ret {
                            Some(t) => Some((self.ty(t)?, t.span)),
                            None => None,
                        },
                        uses_none: *uses_none,
                        nonblocking: *nonblocking,
                    }
                }
                XItem::Static {
                    attrs,
                    safe,
                    name,
                    ty,
                    ..
                } => {
                    if !attrs.is_empty() {
                        return unsupported(yan_diag::message("E017.attributes_extern_items", &[]));
                    }
                    h::XItem::Static {
                        safe: *safe,
                        name: name.clone(),
                        ty: self.ty(ty)?,
                        ty_span: ty.span,
                    }
                }
                XItem::Type { name, drop, .. } => h::XItem::Type {
                    name: name.clone(),
                    drop: drop.clone(),
                },
            });
        }
        Ok(h::Extern {
            abi: x.abi.clone(),
            lib: x.lib.clone(),
            link: x.link.clone(),
            items,
        })
    }

    fn asm_arg(&mut self, a: &AsmArg, at: Span) -> R<h::AsmArg> {
        let reg = |r: &AsmReg| match r {
            AsmReg::Class(n) => h::AsmReg::Class(n.clone()),
            AsmReg::Explicit(n) => {
                h::AsmReg::Explicit(n.clone(), self.find(at, &format!("\"{n}\"")))
            }
        };
        Ok(match a {
            AsmArg::Operand { dir, reg: r, value } => h::AsmArg::Operand {
                dir: dir.clone(),
                reg: reg(r),
                value: self.expr(value)?,
            },
            AsmArg::Typed {
                dir,
                reg: r,
                name,
                ty,
            } => h::AsmArg::Typed {
                dir: dir.clone(),
                reg: reg(r),
                name: name.clone(),
                ty: self.ty(ty)?,
            },
            AsmArg::ClobberAbi(s) => h::AsmArg::ClobberAbi(s.clone()),
            AsmArg::Option(n) => h::AsmArg::Option(n.clone()),
        })
    }

    /// The span of the first `text` at or after `from`, on its line or the lines below.
    fn find(&self, from: Span, text: &str) -> Span {
        for (k, line) in self.src.lines().enumerate().skip(from.line as usize - 1) {
            let start = if k + 1 == from.line as usize {
                (from.col as usize - 1).min(line.len())
            } else {
                0
            };
            if let Some(i) = line[start..].find(text) {
                let col = (start + i + 1) as u32;
                let line = k as u32 + 1;
                return Span {
                    line,
                    col,
                    end_line: line,
                    end_col: col + text.chars().count() as u32,
                };
            }
        }
        from
    }

    fn trait_def(&mut self, t: &TraitDef) -> R<h::Trait> {
        let doc = self.doc.take();
        let mut sigs = Vec::new();
        for m in &t.methods {
            let decs = m.attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?;
            self.doc = self.doc_above(m.sig.span.line);
            let mut def = self.fn_def(&m.sig, m.default.as_ref(), false)?;
            if !m.contracts.is_empty() {
                // As Yan Agent has it, whose `...` states no body (21.2).
                let hole = h::Expr {
                    kind: h::ExprKind::Hole,
                    span: m.sig.span,
                    paren: false,
                };
                def.body = Some(h::Body {
                    doc: None,
                    contracts: self.contracts(&m.contracts)?,
                    stmts: vec![h::Stmt {
                        kind: h::StmtKind::Expr(hole),
                        span: m.sig.span,
                    }],
                });
            }
            def.unsafe_at = m.unsafe_;
            sigs.push((decs, def));
        }
        Ok(h::Trait {
            unsafe_: t.unsafe_,
            name: t.name.clone(),
            tparams: self.tparams(&t.tparams)?,
            supers: t.supers.iter().map(|b| self.bound(b)).collect::<R<_>>()?,
            doc,
            assoc: t.assoc.clone(),
            sigs,
            derived: match &t.derived {
                Some(items) => {
                    if items
                        .iter()
                        .any(|i| !matches!(&i.kind, ItemKind::Fn(f) if f.kind == FnKind::Plain))
                    {
                        return unsupported(yan_diag::message("E017.derived_item_plain", &[]));
                    }
                    Some(self.impl_fns(items, FnKind::Plain)?)
                }
                None => None,
            },
        })
    }

    fn impl_def(&mut self, i: &ImplDef) -> R<h::Impl> {
        let tparams = self.tparams(&i.tparams)?;
        let for_ty = self.ty(&i.for_type)?;
        let outer = std::mem::replace(&mut self.self_ty, for_ty.clone());
        let fns = self.impl_fns(&i.items, FnKind::Plain);
        let subs = self.impl_fns(&i.items, FnKind::Sub);
        self.self_ty = outer;
        Ok(h::Impl {
            unsafe_: i.unsafe_,
            tparams,
            trait_: i.trait_path.clone(),
            args: i.trait_args.iter().map(|t| self.ty(t)).collect::<R<_>>()?,
            for_ty,
            assoc: i
                .assoc
                .iter()
                .map(|(n, t)| Ok((n.clone(), self.ty(t)?)))
                .collect::<R<_>>()?,
            fns: fns?,
            subs: subs?,
        })
    }

    fn impl_fns(
        &mut self,
        items: &[Item],
        want: FnKind,
    ) -> R<Vec<(Vec<h::Decorator>, h::FuncDef)>> {
        let mut fns = Vec::new();
        for it in items {
            let ItemKind::Fn(f) = &it.kind else {
                return unsupported(yan_diag::message("E017.impl_item", &[]));
            };
            if !matches!(f.kind, FnKind::Plain | FnKind::Sub) {
                return unsupported(yan_diag::message("E017.generators_impl", &[]));
            }
            if f.kind != want {
                continue;
            }
            self.doc = self.doc_above(it.span.line);
            let decs = it.attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?;
            let mut def = self.fn_def(&f.sig, Some(&f.body), false)?;
            def.unsafe_at = f.unsafe_;
            fns.push((decs, def));
        }
        Ok(fns)
    }

    fn type_def(&mut self, t: &TypeDef) -> R<h::ItemKind> {
        let tparams = self.tparams(&t.tparams)?;
        if let (Some(e), false) = (&t.refine, matches!(t.rhs, TypeRhs::Newtype(_))) {
            self.err("E147", e.span, &yan_diag::message("E147", &[]));
        }
        let rhs = match &t.rhs {
            TypeRhs::Record { fields, positional } => {
                return Ok(h::ItemKind::Record(h::Record {
                    name: t.name.clone(),
                    tparams,
                    doc: self.doc.clone(),
                    fields: fields.iter().map(|f| self.field(f)).collect::<R<_>>()?,
                    positional: positional.unwrap_or(0),
                }));
            }
            TypeRhs::Sum(vs) => h::TypeRhs::Sum(
                vs.iter()
                    .map(|v| {
                        Ok(h::Variant {
                            decorators: v.attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?,
                            name: v.name.clone(),
                            name_span: v.name_span,
                            fields: v.fields.iter().map(|f| self.field(f)).collect::<R<_>>()?,
                        })
                    })
                    .collect::<R<_>>()?,
            ),
            TypeRhs::Alias(ty) => h::TypeRhs::Alias(match &ty.kind {
                TypeKind::Union(ts) => ts.iter().map(|t| self.ty(t)).collect::<R<_>>()?,
                _ => vec![self.ty(ty)?],
            }),
            TypeRhs::Newtype(ty) => h::TypeRhs::Newtype(self.ty(ty)?),
            TypeRhs::CapSet(caps) => h::TypeRhs::Caps(self.caps(caps)),
        };
        Ok(h::ItemKind::Type(h::TypeDef {
            name: t.name.clone(),
            tparams,
            rhs,
            where_: t.refine.as_ref().map(|e| self.expr(e)).transpose()?,
        }))
    }

    fn field(&mut self, f: &Field) -> R<h::Field> {
        Ok(h::Field {
            decorators: f.attrs.iter().map(|a| self.attr(a)).collect::<R<_>>()?,
            vis: f.vis,
            name: f.name.clone(),
            ty: self.ty(&f.ty)?,
            ty_span: f.ty.span,
            default: f.default.as_ref().map(|e| self.expr(e)).transpose()?,
        })
    }

    fn bound(&mut self, b: &Bound) -> R<h::Bound> {
        Ok(match b {
            Bound::Nat => h::Bound::Nat,
            Bound::Trait { path, args } => h::Bound::Path {
                path: path.clone(),
                args: args.iter().map(|t| self.ty(t)).collect::<R<_>>()?,
            },
        })
    }

    fn tparams(&mut self, ts: &[TParam]) -> R<Vec<h::TParam>> {
        ts.iter()
            .map(|t| {
                Ok(match t {
                    TParam::Type { name, bounds } => h::TParam::Type {
                        name: name.clone(),
                        bounds: bounds.iter().map(|b| self.bound(b)).collect::<R<_>>()?,
                    },
                    TParam::Value { name, ty } => h::TParam::Value {
                        name: name.clone(),
                        ty: self.ty(ty)?,
                    },
                })
            })
            .collect()
    }

    fn caps(&self, caps: &[CapItem]) -> Vec<h::CapRef> {
        caps.iter()
            .filter_map(|c| match c {
                CapItem::Named { name, ty: None } => Some(h::CapRef {
                    path: vec![name.clone()],
                    alias: None,
                }),
                CapItem::Named { name, ty: Some(t) } => Some(h::CapRef {
                    path: vec![t.clone()],
                    alias: Some(name.clone()),
                }),
                CapItem::Set(s) => Some(h::CapRef {
                    path: vec![s.clone()],
                    alias: None,
                }),
                CapItem::None => None,
            })
            .collect()
    }

    fn fail_types(&mut self, t: &Type) -> R<Vec<h::Type>> {
        match &t.kind {
            TypeKind::Path { .. } => Ok(vec![self.ty(t)?]),
            TypeKind::Union(ts) => {
                let mut out = Vec::new();
                for t in ts {
                    out.extend(self.fail_types(t)?);
                }
                Ok(out)
            }
            _ => unsupported(yan_diag::message("E017.failure_type", &[])),
        }
    }

    fn ty(&mut self, t: &Type) -> R<h::Type> {
        Ok(match &t.kind {
            TypeKind::Path { path, args } => {
                let mut a = Vec::new();
                for arg in args {
                    a.push(match arg {
                        TArg::Type(t) => h::TArg::Type(self.ty(t)?),
                        TArg::Nat(n) => h::TArg::Int(n.clone()),
                    });
                }
                let p: Vec<&str> = path.iter().map(String::as_str).collect();
                match (p.as_slice(), a.len()) {
                    ([n], k) if yan_type(n, k).is_some() => {
                        named(&[yan_type(n, k).expect("checked")], a)
                    }
                    _ => h::Type::Named {
                        path: self.expand(path),
                        args: a,
                    },
                }
            }
            TypeKind::Unit => h::Type::None,
            TypeKind::Tuple(ts) => named(
                &["tuple"],
                ts.iter()
                    .map(|t| Ok(h::TArg::Type(self.ty(t)?)))
                    .collect::<R<_>>()?,
            ),
            TypeKind::Option(t) => named(&["Option"], vec![h::TArg::Type(self.ty(t)?)]),
            TypeKind::Fn {
                par,
                once,
                params,
                ret,
                fail,
                uses,
            } => h::Type::Callable {
                par: *par,
                once: *once,
                params: params.iter().map(|t| self.ty(t)).collect::<R<_>>()?,
                ret: Box::new(self.ty(ret)?),
                fail: match fail {
                    Some(f) => self.fail_types(f)?,
                    None => Vec::new(),
                },
                // `uses none` is the one name `none`, as Yan Agent writes `uses(none)` (7.2).
                uses: match uses {
                    Some(cs) if cs.iter().any(|c| matches!(c, CapItem::None)) => {
                        vec!["none".to_owned()]
                    }
                    cs => cs
                        .iter()
                        .flatten()
                        .filter_map(|c| match c {
                            CapItem::Named { name, .. } => Some(name.clone()),
                            CapItem::Set(s) => Some(s.clone()),
                            CapItem::None => None,
                        })
                        .collect(),
                },
            },
            TypeKind::Union(_) => {
                return unsupported(yan_diag::message("E017.union_types_outside", &[]));
            }
            TypeKind::Dyn { name, args } => h::Type::Dyn {
                path: vec![name.clone()],
                args: args
                    .iter()
                    .map(|t| Ok(h::TArg::Type(self.ty(t)?)))
                    .collect::<R<_>>()?,
            },
            TypeKind::Ptr(t) => named(&["Ptr"], vec![h::TArg::Type(self.ty(t)?)]),
            TypeKind::Ref(t) => named(&["Ref"], vec![h::TArg::Type(self.ty(t)?)]),
            TypeKind::Vec { lanes, elem } => {
                let elem = named(&[yan_type(elem, 0).unwrap_or(elem.as_str())], Vec::new());
                named(
                    &["Vec"],
                    vec![h::TArg::Int(lanes.clone()), h::TArg::Type(elem)],
                )
            }
            TypeKind::Record(_) => {
                return unsupported(yan_diag::message("E017.anonymous_record_types", &[]));
            }
            TypeKind::Call { path, args } => h::Type::Call {
                path: path.clone(),
                args: self.args(args)?,
            },
        })
    }

    /// `infer` is false for pub functions and for trait and impl methods, whose names are not
    /// module-level.
    fn fn_def(&mut self, s: &Sig, body: Option<&Body>, infer: bool) -> R<h::FuncDef> {
        let mut params = Vec::new();
        for p in &s.params {
            params.push(match p {
                Param::PosOnly(_) => h::Param::Slash,
                Param::Rest { name, ty, .. } => h::Param::Pack {
                    name: name.clone(),
                    ty: self.ty(ty)?,
                },
                Param::Value {
                    mode,
                    name,
                    ty,
                    default,
                    span,
                } => {
                    let ty = match ty {
                        Some(t) => self.ty(t)?,
                        None if name == "self" => self.self_ty.clone(),
                        None => {
                            self.err("E240", *span, &yan_diag::message("E240", &[]));
                            named(&["_"], Vec::new())
                        }
                    };
                    h::Param::Value {
                        conv: match mode {
                            ParamMode::Let => None,
                            ParamMode::Var => Some(h::Conv::Var),
                            ParamMode::Take => Some(h::Conv::Take),
                            ParamMode::Ghost => Some(h::Conv::Ghost),
                        },
                        name: name.clone(),
                        span: *span,
                        ty,
                        default: default.as_ref().map(|e| self.expr(e)).transpose()?,
                    }
                }
            });
        }
        let ret = if s.ret.is_some() || s.fail.is_some() {
            Some(h::RetType {
                ty: match &s.ret {
                    Some(t) if !matches!(t.kind, TypeKind::Unit) => Some(self.ty(t)?),
                    _ => None,
                },
                fail: match &s.fail {
                    Some(t) => self.fail_types(t)?,
                    None => Vec::new(),
                },
                from: s.from.clone(),
            })
        } else {
            None
        };
        let uses = match &s.uses {
            Some(caps) if caps.iter().any(|c| matches!(c, CapItem::None)) => Some(h::Uses::None),
            Some(caps) => Some(h::Uses::Caps(self.caps(caps))),
            None if !infer => None,
            None => self
                .inferred
                .get(&s.name)
                .filter(|c| !c.is_empty())
                .map(|cs| {
                    h::Uses::Caps(
                        cs.iter()
                            .map(|c| h::CapRef {
                                path: vec![c.clone()],
                                alias: None,
                            })
                            .collect(),
                    )
                }),
        };
        let body = body.map(|b| self.body(s, b)).transpose()?;
        Ok(h::FuncDef {
            unsafe_at: None,
            name: s.name.clone(),
            name_span: s.name_span,
            tparams: self.tparams(&s.tparams)?,
            params,
            ret,
            uses,
            body,
            // The elaborator infers the `fail` a non-`pub` function omits, from what its body
            // raises where the failure passes up (15.3, #2699).
            infer_fail: infer && s.fail.is_none(),
        })
    }

    fn body(&mut self, s: &Sig, b: &Body) -> R<h::Body> {
        let value = returns_value(s);
        Ok(match b {
            Body::Expr(e) => {
                let span = e.span;
                let mut stmts = self.tail_expr(e, span)?;
                if value {
                    tail_return(&mut stmts);
                }
                h::Body {
                    doc: self.doc.clone(),
                    contracts: Vec::new(),
                    stmts,
                }
            }
            Body::Block { contracts, stmts } => {
                let mut out = self.stmts(stmts)?;
                if value {
                    tail_return(&mut out);
                }
                h::Body {
                    doc: self.doc.clone(),
                    contracts: self.contracts(contracts)?,
                    stmts: out,
                }
            }
            Body::Clauses { contracts, arms } => {
                let names: Vec<_> = s
                    .params
                    .iter()
                    .filter_map(|p| match p {
                        Param::Value { name, span, .. } => Some((name.clone(), *span)),
                        _ => None,
                    })
                    .collect();
                let span = arms.first().map(|a| a.span).unwrap_or(s.span);
                let scrutinee = match names.as_slice() {
                    [(n, sp)] => mk(h::ExprKind::Name(n.clone()), *sp),
                    many => mk(
                        h::ExprKind::Tuple(
                            many.iter()
                                .map(|(n, sp)| mk(h::ExprKind::Name(n.clone()), *sp))
                                .collect(),
                        ),
                        span,
                    ),
                };
                let cases = self.arms(arms)?;
                let mut out = vec![stmt(h::StmtKind::Match { scrutinee, cases }, span)];
                if value {
                    tail_return(&mut out);
                }
                h::Body {
                    doc: self.doc.clone(),
                    contracts: self.contracts(contracts)?,
                    stmts: out,
                }
            }
        })
    }

    /// A single-expression body or arm: a unit `()` is no statement at all.
    fn tail_expr(&mut self, e: &Expr, span: Span) -> R<Vec<h::Stmt>> {
        if matches!(e.kind, ExprKind::Unit) {
            return Ok(vec![stmt(h::StmtKind::Pass, span)]);
        }
        Ok(vec![stmt(h::StmtKind::Expr(self.expr(e)?), span)])
    }

    fn contracts(&mut self, cs: &[Contract]) -> R<Vec<h::Contract>> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < cs.len() {
            let c = &cs[i];
            i += 1;
            let e = self.expr(&c.expr)?;
            out.push(match c.kind {
                ContractKind::Pre => h::Contract::Pre(e),
                ContractKind::Post => h::Contract::Post(e),
                ContractKind::Ex => h::Contract::Ex {
                    expr: e,
                    with: Vec::new(),
                    panics: c.panics.clone(),
                },
                ContractKind::Decreases => h::Contract::Decreases(e),
                ContractKind::Invariant => {
                    return unsupported(yan_diag::message("E017.invariant_outside_loop", &[]));
                }
                ContractKind::CostSteps => {
                    // The `alloc` bound of the same line joins its `steps` bound.
                    let alloc = match cs.get(i) {
                        Some(n)
                            if n.kind == ContractKind::CostAlloc && n.span.line == c.span.line =>
                        {
                            i += 1;
                            Some(self.expr(&n.expr)?)
                        }
                        _ => None,
                    };
                    h::Contract::Cost {
                        steps: Some(e),
                        alloc,
                    }
                }
                ContractKind::CostAlloc => h::Contract::Cost {
                    steps: None,
                    alloc: Some(e),
                },
            });
        }
        Ok(out)
    }

    fn loop_contracts(&mut self, cs: &[Contract]) -> R<Vec<h::LoopContract>> {
        cs.iter()
            .map(|c| {
                let e = self.expr(&c.expr)?;
                Ok(match c.kind {
                    ContractKind::Invariant => h::LoopContract::Invariant(e),
                    _ => h::LoopContract::Decreases(e),
                })
            })
            .collect()
    }

    fn arms(&mut self, arms: &[Arm]) -> R<Vec<h::Case>> {
        let mut out = Vec::new();
        for a in arms {
            out.extend(self.arm(a)?);
        }
        Ok(out)
    }

    /// Or, range and slice patterns are Yan's alone (R558), so they stay here: an or-pattern
    /// becomes one case per alternative, and a range or slice pattern a fresh name with a guard.
    fn arm(&mut self, a: &Arm) -> R<Vec<h::Case>> {
        let span = a.pattern.span;
        let alts: Vec<&Pattern> = match &a.pattern.kind {
            PatKind::Or(ps) => ps.iter().collect(),
            _ => vec![&a.pattern],
        };
        if alts.is_empty() {
            return unsupported("a match arm with no alternatives").map_err(|u| u.at(span));
        }
        let start = (self.work, self.fresh);
        let base_guard = a.guard.as_ref().map(|g| self.expr(g)).transpose()?;
        let guard_cost = (self.work - start.0, self.fresh - start.1);
        let mut shared: Option<(Arc<h::Block>, usize, usize)> = None;
        let mut out = Vec::new();
        for p in alts {
            self.work = self.work.saturating_add(1);
            if let Some((_, work, _)) = &shared {
                self.charge_match(span, work.saturating_add(guard_cost.0).saturating_add(1))?;
                self.work = self.work.saturating_add(guard_cost.0);
                self.fresh += guard_cost.1;
            }
            let mut guard = base_guard.clone();
            let mut prefix = Vec::new();
            let pat = match &p.kind {
                PatKind::Range { lo, hi, inclusive } => {
                    let t = self.fresh_name("r");
                    let v = mk(h::ExprKind::Name(t.clone()), p.span);
                    let low = mk(
                        h::ExprKind::Compare("<=", Box::new(self.expr(lo)?), Box::new(v.clone())),
                        p.span,
                    );
                    let op = if *inclusive { "<=" } else { "<" };
                    let high = mk(
                        h::ExprKind::Compare(op, Box::new(v), Box::new(self.expr(hi)?)),
                        p.span,
                    );
                    guard = Some(and_all([Some(low), Some(high), guard], p.span));
                    bind_pat(t)
                }
                PatKind::Slice(ps) => {
                    let t = self.fresh_name("s");
                    let start = self.work;
                    let (check, binds) = self.slice(&t, ps, p.span)?;
                    // A reuse also materializes this alternative's generated guard and bindings.
                    self.work = self.work.saturating_add(usize::from(guard.is_some()));
                    let work = self.work - start;
                    if shared.is_some() {
                        self.charge_match(span, work)?;
                    }
                    guard = Some(and_all([Some(check), guard], p.span));
                    prefix = binds;
                    bind_pat(t)
                }
                _ => self.pattern(p)?,
            };
            let mut body = if let Some((body, work, fresh)) = &shared {
                // Preserve the generated-name sequence for the rest of the module.
                self.fresh += fresh;
                self.work = self.work.saturating_add(*work);
                body.clone()
            } else {
                let start = (self.work, self.fresh);
                let body = Arc::new(self.arm_body(&a.body, a.span)?);
                shared = Some((body.clone(), self.work - start.0, self.fresh - start.1));
                body
            };
            if !prefix.is_empty() {
                // The slice's names are bound by a one-case match, like any pattern's names.
                let (names, values): (Vec<_>, Vec<_>) = prefix.into_iter().unzip();
                let (pat, scrutinee) = if names.len() == 1 {
                    (
                        bind_pat(names[0].clone()),
                        values.into_iter().next().expect("one"),
                    )
                } else {
                    (
                        h::Pat::Tuple(names.into_iter().map(bind_pat).collect()),
                        mk(h::ExprKind::Tuple(values), span),
                    )
                };
                let inner = h::Case {
                    pat,
                    span,
                    guard: None,
                    body,
                };
                body = Arc::new(h::Block {
                    inline: false,
                    stmts: vec![stmt(
                        h::StmtKind::Match {
                            scrutinee,
                            cases: vec![inner],
                        },
                        span,
                    )],
                });
            }
            out.push(h::Case {
                pat,
                span,
                guard,
                body,
            });
        }
        Ok(out)
    }

    fn charge_match(&mut self, span: Span, work: usize) -> R<()> {
        if let Some(left) = self.expansion_left.checked_sub(work) {
            self.expansion_left = left;
            Ok(())
        } else {
            unsupported(format!(
                "match expansion exceeds {MAX_MATCH_EXPANSION} lowering steps"
            ))
            .map_err(|u| u.at(span))
        }
    }

    fn fresh_name(&mut self, base: &str) -> Name {
        self.fresh += 1;
        format!("_{base}{}", self.fresh)
    }

    /// `[a, b, ..rest, z]` against the list named `t`: the length test, and each name with
    /// the value it binds. Elements are names or `_`.
    fn slice(&mut self, t: &str, ps: &[SPat], at: Span) -> R<(h::Expr, Vec<(Name, h::Expr)>)> {
        let generated = std::cell::Cell::new(0usize);
        let mk = |kind, span| {
            generated.set(generated.get().saturating_add(1));
            mk(kind, span)
        };
        let name = |n: &str| mk(h::ExprKind::Name(n.to_owned()), at);
        let int = |k: usize| mk(h::ExprKind::Lit(h::Lit::Int(k.to_string())), at);
        let len = || {
            mk(
                h::ExprKind::Call(
                    Box::new(name("len")),
                    vec![h::Arg {
                        name: None,
                        kind: h::ArgKind::Expr(name(t)),
                        span: at,
                    }],
                ),
                at,
            )
        };
        let rest = ps.iter().position(|p| matches!(p, SPat::Rest(_)));
        let fixed = ps.len() - usize::from(rest.is_some());
        let check = mk(
            h::ExprKind::Compare(
                if rest.is_some() { ">=" } else { "==" },
                Box::new(len()),
                Box::new(int(fixed)),
            ),
            at,
        );
        let mut binds = Vec::new();
        let mut assign = |target: &str, value: h::Expr| binds.push((target.to_owned(), value));
        for (k, p) in ps.iter().enumerate() {
            let after = rest.is_some_and(|r| k > r);
            let index = || {
                if after {
                    // Counted from the end: `len(t) - (ps.len() - k)`.
                    mk(
                        h::ExprKind::Binary("-", Box::new(len()), Box::new(int(ps.len() - k))),
                        at,
                    )
                } else {
                    int(k)
                }
            };
            match p {
                SPat::Pat(Pattern {
                    kind: PatKind::Bind(n),
                    ..
                }) => assign(
                    n,
                    mk(h::ExprKind::Index(Box::new(name(t)), Box::new(index())), at),
                ),
                SPat::Pat(Pattern {
                    kind: PatKind::Wild,
                    ..
                })
                | SPat::Rest(None) => {}
                SPat::Rest(Some(n)) => {
                    let hi = mk(
                        h::ExprKind::Binary("-", Box::new(len()), Box::new(int(ps.len() - k - 1))),
                        at,
                    );
                    // `[t[i] for i in range(k, hi)]`: elab has no slices yet.
                    let i = self.fresh_name("i");
                    let range = mk(
                        h::ExprKind::Call(
                            Box::new(name("range")),
                            [int(k), hi]
                                .into_iter()
                                .map(|e| h::Arg {
                                    name: None,
                                    kind: h::ArgKind::Expr(e),
                                    span: at,
                                })
                                .collect(),
                        ),
                        at,
                    );
                    let whole = mk(
                        h::ExprKind::Comp {
                            kind: h::CompKind::List,
                            par: None,
                            elem: Box::new(mk(
                                h::ExprKind::Index(Box::new(name(t)), Box::new(name(&i))),
                                at,
                            )),
                            value: None,
                            target: vec![i],
                            iter: Box::new(range),
                            cond: None,
                        },
                        at,
                    );
                    assign(n, whole);
                }
                SPat::Pat(_) => {
                    return unsupported(yan_diag::message("E017.nested_pattern_inside", &[]));
                }
            }
        }
        // The synthetic match and tuple around the binding values bypass stmt()/expr() as well.
        let wrapper = usize::from(!binds.is_empty()) + usize::from(binds.len() > 1);
        self.work = self
            .work
            .saturating_add(generated.get())
            .saturating_add(wrapper);
        Ok((check, binds))
    }

    fn arm_body(&mut self, b: &ArmBody, span: Span) -> R<h::Block> {
        Ok(h::Block {
            inline: false,
            stmts: match b {
                ArmBody::Expr(e) => self.tail_expr(e, span)?,
                ArmBody::Block(stmts) => self.stmts(stmts)?,
            },
        })
    }

    fn block(&mut self, stmts: &[Stmt]) -> R<h::Block> {
        Ok(h::Block {
            inline: false,
            stmts: self.stmts(stmts)?,
        })
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> R<Vec<h::Stmt>> {
        let mut out = Vec::new();
        for s in stmts {
            let mut s = s.clone();
            while let Some(guard) = hoist_diverge(&mut s) {
                out.push(self.stmt(&guard)?);
            }
            let s = &s;
            match self.is_binding(s) {
                Some(r) => out.extend(r.map_err(|u| u.at(s.span))?),
                None => out.push(self.stmt(s)?),
            }
        }
        Ok(out)
    }

    /// `let ok = e is P` is `var ok = false` and a match that sets it; the pattern's bindings
    /// stay inside the arm, so none escape.
    fn is_binding(&mut self, s: &Stmt) -> Option<R<Vec<h::Stmt>>> {
        let StmtKind::Let {
            ghost: false,
            pattern:
                Pattern {
                    kind: PatKind::Bind(name),
                    span: name_span,
                },
            ty: None,
            value:
                Expr {
                    kind:
                        ExprKind::Is {
                            value,
                            negated,
                            pattern,
                        },
                    ..
                },
            ..
        } = &s.kind
        else {
            return None;
        };
        if is_none(pattern) {
            return None;
        }
        Some((|| {
            let flag = |v: bool, span| {
                let lit = mk(h::ExprKind::Lit(h::Lit::Bool(v)), span);
                let target = mk(h::ExprKind::Name(name.clone()), span);
                stmt(
                    h::StmtKind::Assign {
                        target,
                        ty: None,
                        value: lit,
                    },
                    span,
                )
            };
            let hit = Arm {
                pattern: pattern.clone(),
                guard: None,
                body: ArmBody::Block(Vec::new()),
                span: s.span,
            };
            let mut cases = self.arm(&hit)?;
            for c in &mut cases {
                c.body_mut().stmts.push(flag(!negated, s.span));
            }
            cases.push(h::Case {
                pat: h::Pat::Wild,
                span: s.span,
                guard: None,
                body: h::Block {
                    inline: false,
                    stmts: vec![flag(*negated, s.span)],
                }
                .into(),
            });
            let init = mk(h::ExprKind::Lit(h::Lit::Bool(false)), s.span);
            Ok(vec![
                stmt(
                    h::StmtKind::Bind {
                        mutable: true,
                        target: name.clone(),
                        target_span: *name_span,
                        ty: None,
                        value: init,
                    },
                    s.span,
                ),
                stmt(
                    h::StmtKind::Match {
                        scrutinee: self.expr(value)?,
                        cases,
                    },
                    s.span,
                ),
            ])
        })())
    }

    fn stmt(&mut self, s: &Stmt) -> R<h::Stmt> {
        self.work = self.work.saturating_add(1);
        self.stmt_inner(s).map_err(|u| u.at(s.span))
    }

    fn stmt_inner(&mut self, s: &Stmt) -> R<h::Stmt> {
        use h::StmtKind as K;
        let kind = match &s.kind {
            StmtKind::Expr(e) => match &e.kind {
                // A `par for` statement streams: its body runs for effects (9.3, RFC 0145 D4).
                ExprKind::ParFor {
                    concurrent,
                    limit,
                    pattern,
                    iter,
                    body,
                } => K::Par {
                    concurrent: *concurrent,
                    limit: limit.as_deref().map(|l| self.expr(l)).transpose()?,
                    body: h::ParBody::For {
                        target: self.targets(pattern)?,
                        iter: self.expr(iter)?,
                        contracts: Vec::new(),
                        body: self.stmts(body)?,
                    },
                },
                ExprKind::Asm { template, args } => K::Asm {
                    template: template.clone(),
                    args: args
                        .iter()
                        .map(|a| self.asm_arg(a, e.span))
                        .collect::<R<_>>()?,
                },
                _ => K::Expr(self.expr(e)?),
            },
            StmtKind::Assign { place, op, value } => {
                let target = self.expr(place)?;
                let value = self.expr(value)?;
                if *op == "=" {
                    K::Assign {
                        target,
                        ty: None,
                        value,
                    }
                } else {
                    K::AugAssign { target, op, value }
                }
            }
            StmtKind::Let {
                mutable,
                ghost,
                pattern,
                ty,
                value,
            } => {
                let ty = ty.as_ref().map(|t| self.ty(t)).transpose()?;
                let PatKind::Bind(name) = &pattern.kind else {
                    return Ok(stmt(self.let_pattern(pattern, ty, value)?, s.span));
                };
                let value = match &value.kind {
                    ExprKind::ParFor {
                        concurrent,
                        limit: None,
                        pattern: p,
                        iter,
                        body,
                    } => self.par_comp(*concurrent, p, iter, body, value.span)?,
                    ExprKind::Block(_) | ExprKind::ParFor { .. } => {
                        return unsupported(yan_diag::message("E017.block_par_values", &[]));
                    }
                    _ => self.expr(value)?,
                };
                if *ghost {
                    K::Ghost {
                        name: name.clone(),
                        ty,
                        value,
                    }
                } else {
                    K::Bind {
                        mutable: *mutable,
                        target: name.clone(),
                        target_span: pattern.span,
                        ty,
                        value,
                    }
                }
            }
            StmtKind::Return(e) => K::Return(e.as_ref().map(|e| self.expr(e)).transpose()?),
            StmtKind::Fail(e) => K::Fail(self.expr(e)?),
            StmtKind::Become(e) => K::Become(self.expr(e)?),
            StmtKind::Break(None) => K::Break,
            StmtKind::Continue(None) => K::Continue,
            StmtKind::Break(Some(n)) => K::BreakTo(n.clone()),
            StmtKind::Continue(Some(n)) => K::ContinueTo(n.clone()),
            StmtKind::Assert(e) => K::Assert(self.expr(e)?),
            StmtKind::Unreachable => K::Unreachable,
            StmtKind::Reveal(p) => K::Reveal(p.clone()),
            StmtKind::Yield(e) => K::Yield(self.expr(e)?),
            // `if e is P` with no `elif` is a match on `e` (R558: `is` stays in Yan).
            StmtKind::If {
                branches,
                otherwise,
            } if matches!(branches.as_slice(), [(Expr { kind: ExprKind::Is { negated: false, pattern, .. }, .. }, _)]
                if !is_none(pattern)) =>
            {
                let [(cond, then)] = branches.as_slice() else {
                    unreachable!("matched")
                };
                let ExprKind::Is { value, pattern, .. } = &cond.kind else {
                    unreachable!("matched")
                };
                let arm = Arm {
                    pattern: pattern.clone(),
                    guard: None,
                    body: ArmBody::Block(then.clone()),
                    span: cond.span,
                };
                let mut cases = self.arm(&arm)?;
                // The statement's span marks this `_` as written by the desugar, not the user.
                cases.push(h::Case {
                    pat: h::Pat::Wild,
                    span: s.span,
                    guard: None,
                    body: match otherwise {
                        Some(b) => self.block(b)?,
                        None => h::Block {
                            inline: false,
                            stmts: vec![stmt(K::Pass, cond.span)],
                        },
                    }
                    .into(),
                });
                K::Match {
                    scrutinee: self.expr(value)?,
                    cases,
                }
            }
            StmtKind::If {
                branches,
                otherwise,
            } => K::If {
                arms: branches
                    .iter()
                    .map(|(c, b)| Ok((self.expr(c)?, self.block(b)?)))
                    .collect::<R<_>>()?,
                els: otherwise.as_ref().map(|b| self.block(b)).transpose()?,
            },
            StmtKind::Match { scrutinee, arms } => K::Match {
                scrutinee: self.expr(scrutinee)?,
                cases: self.arms(arms)?,
            },
            StmtKind::For {
                label,
                mutable: false,
                pattern,
                iter,
                invariants,
                body,
            } => K::For {
                label: label.clone(),
                target: self.targets(pattern)?,
                iter: self.expr(iter)?,
                contracts: self.loop_contracts(invariants)?,
                body: self.stmts(body)?,
            },
            StmtKind::For {
                label,
                mutable: true,
                pattern,
                iter,
                invariants,
                body,
            } => self.for_var(label, pattern, iter, invariants, body)?,
            StmtKind::While {
                label,
                cond,
                invariants,
                body,
            } => K::While {
                label: label.clone(),
                cond: self.expr(cond)?,
                contracts: self.loop_contracts(invariants)?,
                body: self.stmts(body)?,
            },
            StmtKind::Loop {
                label,
                invariants,
                body,
            } => K::While {
                label: label.clone(),
                cond: mk(h::ExprKind::Lit(h::Lit::Bool(true)), s.span),
                contracts: self.loop_contracts(invariants)?,
                body: self.stmts(body)?,
            },
            StmtKind::Par { concurrent, body } => K::Par {
                concurrent: *concurrent,
                limit: None,
                body: h::ParBody::Block(self.stmts(body)?),
            },
            StmtKind::With { kind, body } => K::With {
                kind: match kind {
                    WithKind::Bind {
                        name,
                        dynamic: Some(at),
                        value,
                    } => {
                        if !COMPILE_TIME_CAPS.contains(&name.as_str()) {
                            return unsupported(yan_diag::message("E017.name_dyn_e", &[]));
                        }
                        let msg = yan_diag::message("E307", &[("name", name)]);
                        self.err("E307", *at, &msg);
                        h::WithKind::Bind(name.clone(), self.expr(value)?)
                    }
                    WithKind::Bind { name, value, .. } => {
                        h::WithKind::Bind(name.clone(), self.expr(value)?)
                    }
                    WithKind::Deadline(e) => h::WithKind::Deadline(self.expr(e)?),
                    WithKind::Timeout(e) => h::WithKind::Timeout(self.expr(e)?),
                    WithKind::Shield(e) => h::WithKind::Shield(self.expr(e)?),
                    WithKind::Supervisor(e) => h::WithKind::Supervisor(self.expr(e)?),
                },
                body: self.block(body)?,
            },
            StmtKind::Select(arms) => K::Select(
                arms.iter()
                    .map(|a| {
                        Ok(h::SelectArm {
                            op: self.expr(&a.op)?,
                            pat: a.pattern.as_ref().map(|p| self.pattern(p)).transpose()?,
                            body: self.arm_body(&a.body, a.span)?,
                            span: a.span,
                        })
                    })
                    .collect::<R<_>>()?,
            ),
            StmtKind::Unsafe(body) => K::Unsafe(self.stmts(body)?),
            StmtKind::StageIf {
                cond,
                then,
                otherwise,
            } => K::StageIf {
                cond: self.expr(cond)?,
                then: self.stmts(then)?,
                els: otherwise.as_ref().map(|b| self.stmts(b)).transpose()?,
            },
            StmtKind::StageFor {
                pattern:
                    Pattern {
                        kind: PatKind::Bind(target),
                        ..
                    },
                iter,
                body,
            } => K::StageFor {
                target: target.clone(),
                iter: self.expr(iter)?,
                body: self.stmts(body)?,
            },
            StmtKind::StageFor { .. } => {
                return unsupported(yan_diag::message("E017.over_pattern", &[]));
            }
        };
        Ok(stmt(kind, s.span))
    }

    /// `for var x in xs` (R434): an index loop that reads each element into `x` and writes it
    /// back. The list is exclusively borrowed for the loop, so the body may not name it (E402).
    fn for_var(
        &mut self,
        label: &Option<Name>,
        pattern: &Pattern,
        iter: &Expr,
        invariants: &[Contract],
        body: &[Stmt],
    ) -> R<h::StmtKind> {
        let (PatKind::Bind(x), ExprKind::Name(xs)) = (&pattern.kind, &iter.kind) else {
            return unsupported(yan_diag::message("E017.var_over_anything", &[]));
        };
        if continues(body) {
            return unsupported(yan_diag::message("E017.continue_var_body", &[]));
        }
        // The loop's target is the index, so a clause naming the element would read an outer `x`.
        let mut read = Names::new();
        (invariants.iter()).for_each(|c| expr_names(&c.expr, &mut read, &mut HashSet::new()));
        if read.contains_key(x) {
            return unsupported(yan_diag::message("E017.loop_contract_reads_target", &[]));
        }
        let mut used = Names::new();
        body.iter()
            .for_each(|s| stmt_names(s, &mut used, &mut HashSet::new()));
        if let Some(at) = used.get(xs) {
            self.err(
                "E402",
                *at,
                &yan_diag::message("E402.for_var", &[("collection", xs), ("element", x)]),
            );
        }
        self.fresh += 1;
        let i = format!("_i{}", self.fresh);
        let (at, ps) = (iter.span, pattern.span);
        let name = |n: &str, sp| mk(h::ExprKind::Name(n.to_owned()), sp);
        let arg = |e| h::Arg {
            name: None,
            kind: h::ArgKind::Expr(e),
            span: at,
        };
        let len = mk(
            h::ExprKind::Call(Box::new(name("len", at)), vec![arg(name(xs, at))]),
            at,
        );
        let zero = mk(h::ExprKind::Lit(h::Lit::Int("0".into())), at);
        let range = mk(
            h::ExprKind::Call(Box::new(name("range", at)), vec![arg(zero), arg(len)]),
            at,
        );
        let elem = mk(
            h::ExprKind::Index(Box::new(name(xs, at)), Box::new(name(&i, at))),
            at,
        );
        let mut stmts = vec![stmt(
            h::StmtKind::Assign {
                target: name(x, ps),
                ty: None,
                value: elem.clone(),
            },
            ps,
        )];
        stmts.extend(self.stmts(body)?);
        stmts.push(stmt(
            h::StmtKind::Assign {
                target: elem,
                ty: None,
                value: name(x, ps),
            },
            ps,
        ));
        Ok(h::StmtKind::For {
            label: label.clone(),
            target: vec![i],
            iter: range,
            contracts: self.loop_contracts(invariants)?,
            body: stmts,
        })
    }

    /// `let p = e` with a pattern: a tuple of names unpacks, `let p = e else ...` is let-else.
    fn let_pattern(&mut self, p: &Pattern, ty: Option<h::Type>, value: &Expr) -> R<h::StmtKind> {
        if let ExprKind::Fallback(_, fb) = &value.kind {
            // `let Some(x) = e else ...` and `let Ok(x) = ...` are the fallback `x = e else ...`.
            let unwrapped = match &p.kind {
                PatKind::Ctor {
                    path,
                    args: Some(args),
                } if matches!(path.as_slice(), [n] if n == "Some" || n == "Ok") => {
                    match args.as_slice() {
                        [
                            PPat::Pos(Pattern {
                                kind: PatKind::Bind(x),
                                span,
                            }),
                        ] => Some((x, *span)),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((x, at)) = unwrapped else {
                return unsupported(yan_diag::message("E017.let_else_pattern", &[]));
            };
            if !matches!(fb.as_ref(), Fallback::Diverge(_) | Fallback::Block(None, _)) {
                return unsupported(yan_diag::message("E017.let_else", &[]));
            }
            let mut value = self.expr(value)?;
            // `let Ok(x) = try f() else d` matches the reified result `else` already handles.
            if let h::ExprKind::Fallback(lhs, _) = &mut value.kind
                && let h::ExprKind::Reify(inner) = &mut lhs.kind
            {
                let inner = std::mem::replace(&mut **inner, mk(h::ExprKind::Hole, at));
                **lhs = inner;
            }
            return Ok(h::StmtKind::Assign {
                target: mk(h::ExprKind::Name(x.clone()), at),
                ty,
                value,
            });
        }
        Ok(match &p.kind {
            // `let _ = e` discards on purpose, as Yan Agent's `_ = e` does (8.1, R374).
            PatKind::Wild => h::StmtKind::Assign {
                target: mk(h::ExprKind::Wild, p.span),
                ty,
                value: self.expr(value)?,
            },
            // `let (a, _) = e` discards a component as Yan Agent's `a, _ = e` does (#2693).
            PatKind::Tuple(ps)
                if ps
                    .iter()
                    .all(|p| matches!(p.kind, PatKind::Bind(_) | PatKind::Wild)) =>
            {
                let names = ps
                    .iter()
                    .map(|p| match &p.kind {
                        PatKind::Bind(n) => mk(h::ExprKind::Name(n.clone()), p.span),
                        PatKind::Wild => mk(h::ExprKind::Wild, p.span),
                        _ => unreachable!("checked above"),
                    })
                    .collect();
                h::StmtKind::Assign {
                    target: mk(h::ExprKind::Tuple(names), p.span),
                    ty,
                    value: self.expr(value)?,
                }
            }
            _ => return unsupported(yan_diag::message("E017.pattern_binding", &[])),
        })
    }

    fn par_comp(
        &mut self,
        concurrent: bool,
        p: &Pattern,
        iter: &Expr,
        body: &[Stmt],
        span: Span,
    ) -> R<h::Expr> {
        let [
            Stmt {
                kind: StmtKind::Expr(elem),
                ..
            },
        ] = body
        else {
            return unsupported(yan_diag::message("E017.par_body_more", &[]));
        };
        Ok(mk(
            h::ExprKind::Comp {
                kind: h::CompKind::List,
                par: Some(concurrent),
                elem: Box::new(self.expr(elem)?),
                value: None,
                target: self.targets(p)?,
                iter: Box::new(self.expr(iter)?),
                cond: None,
            },
            span,
        ))
    }

    fn targets(&mut self, p: &Pattern) -> R<Vec<Name>> {
        match &p.kind {
            PatKind::Bind(n) => Ok(vec![n.clone()]),
            PatKind::Wild => Ok(vec!["_".to_owned()]),
            PatKind::Tuple(ps) => {
                let mut out = Vec::new();
                for p in ps {
                    match &p.kind {
                        PatKind::Bind(n) => out.push(n.clone()),
                        PatKind::Wild => out.push("_".to_owned()),
                        _ => {
                            return unsupported(yan_diag::message(
                                "E017.nested_loop_patterns",
                                &[],
                            ));
                        }
                    }
                }
                Ok(out)
            }
            _ => unsupported(yan_diag::message("E017.loop_pattern", &[])),
        }
    }

    fn pattern(&mut self, p: &Pattern) -> R<h::Pat> {
        Ok(match &p.kind {
            PatKind::Wild => h::Pat::Wild,
            PatKind::Lit(e) => h::Pat::Lit(self.expr(e)?),
            PatKind::Bind(n) => h::Pat::Path {
                path: vec![n.clone()],
                args: None,
            },
            PatKind::Ctor { path, args } => h::Pat::Path {
                path: self.expand(path),
                args: match args {
                    None => None,
                    Some(args) => {
                        let mut out = Vec::new();
                        for a in args {
                            if matches!(a, PPat::Rest) {
                                // A pattern on another module's record names only what it writes.
                                let Some(fields) = self.ctors.get(&path[path.len() - 1]) else {
                                    continue;
                                };
                                let positional =
                                    args.iter().filter(|a| matches!(a, PPat::Pos(_))).count();
                                let named: Vec<&Name> = args
                                    .iter()
                                    .filter_map(|a| match a {
                                        PPat::Named(n, _) => Some(n),
                                        _ => None,
                                    })
                                    .collect();
                                for f in fields.iter().skip(positional) {
                                    if !named.contains(&f) {
                                        out.push((Some(f.clone()), h::Pat::Wild));
                                    }
                                }
                                continue;
                            }
                            out.push(match a {
                                PPat::Pos(p) => (None, self.pattern(p)?),
                                PPat::Named(n, Some(p)) => (Some(n.clone()), self.pattern(p)?),
                                PPat::Named(n, None) => (
                                    Some(n.clone()),
                                    h::Pat::Path {
                                        path: vec![n.clone()],
                                        args: None,
                                    },
                                ),
                                PPat::Rest => unreachable!("handled above"),
                            });
                        }
                        Some(out)
                    }
                },
            },
            PatKind::Tuple(ps) => {
                h::Pat::Tuple(ps.iter().map(|p| self.pattern(p)).collect::<R<_>>()?)
            }
            PatKind::As(p, n) => h::Pat::As(Box::new(self.pattern(p)?), n.clone()),
            PatKind::Range { .. } | PatKind::Slice(_) | PatKind::Or(_) => {
                return unsupported(yan_diag::message("E017.range_slice_patterns", &[]));
            }
        })
    }

    fn args(&mut self, args: &[Arg]) -> R<Vec<h::Arg>> {
        let mut out = Vec::new();
        for a in args {
            let kind = match &a.kind {
                ArgKind::Value(e) => h::ArgKind::Expr(self.expr(e)?),
                ArgKind::Ref(e) => h::ArgKind::Ref(self.expr(e)?),
                ArgKind::Become(e) => h::ArgKind::Become(self.expr(e)?),
                ArgKind::Pun => {
                    let name = a.label.clone().expect("a pun has a label");
                    h::ArgKind::Expr(mk(h::ExprKind::Name(name), a.span))
                }
            };
            out.push(h::Arg {
                name: a.label.clone(),
                kind,
                span: a.span,
            });
        }
        Ok(out)
    }

    fn lit(&mut self, kind: h::Lit, span: Span) -> h::Expr {
        mk(h::ExprKind::Lit(kind), span)
    }

    fn string(&mut self, s: &StrLit, span: Span) -> R<h::Expr> {
        let interpolated = s.parts.iter().any(|p| matches!(p, StrPart::Interp { .. }));
        if !interpolated && s.kind != StrKind::Template {
            let value = s
                .parts
                .iter()
                .map(|p| match p {
                    StrPart::Text(t) => t.as_str(),
                    StrPart::Interp { .. } => "",
                })
                .collect();
            let prefix = match s.kind {
                StrKind::Raw => "r",
                StrKind::Bytes => "b",
                StrKind::C => "c",
                _ => "",
            };
            return Ok(self.lit(
                h::Lit::Str {
                    prefix: prefix.to_owned(),
                    value,
                },
                span,
            ));
        }
        if matches!(s.kind, StrKind::Bytes | StrKind::C) {
            return unsupported(yan_diag::message("E017.interpolated_byte_c", &[]));
        }
        let mut pieces = Vec::new();
        for p in &s.parts {
            pieces.push(match p {
                StrPart::Text(t) => h::FPiece::Lit(t.clone()),
                StrPart::Interp { expr, spec } => h::FPiece::Expr(self.expr(expr)?, spec.clone()),
            });
        }
        Ok(mk(
            h::ExprKind::FStr {
                template: s.kind == StrKind::Template,
                pieces,
            },
            span,
        ))
    }

    pub fn expr(&mut self, e: &Expr) -> R<h::Expr> {
        self.work = self.work.saturating_add(1);
        self.expr_inner(e).map_err(|u| u.at(e.span))
    }

    fn expr_inner(&mut self, e: &Expr) -> R<h::Expr> {
        use h::ExprKind as K;
        let b = |x: h::Expr| Box::new(x);
        let span = e.span;
        let kind = match &e.kind {
            ExprKind::Int(s) => K::Lit(h::Lit::Int(s.clone())),
            ExprKind::Float(s) => K::Lit(h::Lit::Float(s.clone())),
            ExprKind::Str(s) => return self.string(s, span),
            ExprKind::Char(c) => {
                let mut cs = c.chars();
                match (cs.next(), cs.next()) {
                    (Some(c), None) => K::Lit(h::Lit::Char(c)),
                    _ => return unsupported(yan_diag::message("E017.char_literal_one", &[])),
                }
            }
            ExprKind::Bool(v) => K::Lit(h::Lit::Bool(*v)),
            ExprKind::NoneLit | ExprKind::Unit => K::Lit(h::Lit::None),
            ExprKind::Name(n) | ExprKind::TypeName(n) => K::Name(n.clone()),
            ExprKind::SelfValue => K::Name("self".to_owned()),
            ExprKind::Hole => K::Hole,
            ExprKind::Paren(inner) => {
                let mut x = self.expr(inner)?;
                x.paren = true;
                return Ok(x);
            }
            ExprKind::Tuple(xs) => K::Tuple(self.exprs(xs)?),
            ExprKind::List(xs) => K::List(self.exprs(xs)?),
            ExprKind::Set(xs) => K::Set(self.exprs(xs)?),
            ExprKind::Map(kvs) => K::Dict(
                kvs.iter()
                    .map(|(k, v)| Ok((self.expr(k)?, self.expr(v)?)))
                    .collect::<R<_>>()?,
            ),
            // `T.V` is the sum `T`'s variant `V` (RFC 0093 D3); it lowers like a field of the type.
            // `m.V` is a constructor of the module `m`.
            ExprKind::Field(x, n) | ExprKind::TypeField(x, n) => {
                let at = Span {
                    line: span.end_line,
                    col: span.end_col.saturating_sub(n.len() as u32),
                    ..span
                };
                match &x.kind {
                    ExprKind::Name(a) if self.modules.contains_key(a) => {
                        let mut segs = self.modules[a].iter();
                        let first = segs.next().expect("non-empty").clone();
                        let base = segs.fold(mk(h::ExprKind::Name(first), x.span), |e, seg| {
                            mk(K::Attr(b(e), seg.clone(), at), x.span)
                        });
                        K::Attr(b(base), n.clone(), at)
                    }
                    ExprKind::Name(a) if self.aliases.contains_key(a) => K::Attr(
                        b(mk(h::ExprKind::Name(self.aliases[a].clone()), x.span)),
                        n.clone(),
                        at,
                    ),
                    _ => K::Attr(b(self.expr(x)?), n.clone(), at),
                }
            }
            // A call's span is its callee's, as `.yag` gives it and HIR spans of calls are
            // (#2775 item 3): a diagnostic and its fix on the call cover the name it calls
            // (#3414).
            ExprKind::Call(f, args) => {
                let kind = K::Call(b(self.expr(f)?), self.args(args)?);
                return Ok(mk(kind, f.span));
            }
            ExprKind::Index(x, ix) => match ix.as_slice() {
                [IxArg::Expr(i)] => K::Index(b(self.expr(x)?), b(self.expr(i)?)),
                [
                    IxArg::Slice {
                        lo,
                        hi,
                        inclusive: false,
                    },
                ] => K::Slice(
                    b(self.expr(x)?),
                    [
                        lo.as_ref()
                            .map(|e| self.expr(e).map(Box::new))
                            .transpose()?,
                        hi.as_ref()
                            .map(|e| self.expr(e).map(Box::new))
                            .transpose()?,
                        None,
                    ],
                    false,
                ),
                // `a[i, j]` on an `Array`: the index is a tuple of axes (11.2, RFC 0055).
                axes if axes.len() > 1 && axes.iter().all(|a| matches!(a, IxArg::Expr(_))) => {
                    let mut idx = Vec::new();
                    for a in axes {
                        if let IxArg::Expr(i) = a {
                            idx.push(self.expr(i)?);
                        }
                    }
                    let tuple = mk(K::Tuple(idx), x.span);
                    K::Index(b(self.expr(x)?), b(tuple))
                }
                _ => return unsupported(yan_diag::message("E017.multi_axis_labelled", &[])),
            },
            ExprKind::Question(x) => K::Try(b(self.expr(x)?)),
            ExprKind::Unary(op, x) => {
                let inner = self.expr(x)?;
                match op {
                    UnOp::Neg => K::Unary("-", b(inner)),
                    UnOp::Pos => K::Unary("+", b(inner)),
                    UnOp::BitNot => K::Unary("~", b(inner)),
                    UnOp::Not => K::Not(b(inner)),
                    UnOp::Copy | UnOp::Share => {
                        let m = if *op == UnOp::Copy { "copy" } else { "share" };
                        let callee = mk(K::Attr(b(inner), m.to_owned(), span), span);
                        K::Call(b(callee), Vec::new())
                    }
                    UnOp::Try => K::Reify(b(inner)),
                }
            }
            ExprKind::Binary(op, l, r) => {
                let (l, r) = (b(self.expr(l)?), b(self.expr(r)?));
                let text = binop_text(*op);
                if op.is_comparison() {
                    K::Compare(text, l, r)
                } else {
                    K::Binary(text, l, r)
                }
            }
            ExprKind::Is {
                value,
                negated,
                pattern,
            } if matches!(pattern.kind, PatKind::Lit(ref l) if matches!(l.kind, ExprKind::NoneLit)) =>
            {
                let none = mk(K::Lit(h::Lit::None), pattern.span);
                K::Compare(
                    if *negated { "is not" } else { "is" },
                    b(self.expr(value)?),
                    b(none),
                )
            }
            ExprKind::Is { .. } => {
                return unsupported(yan_diag::message("E017.pattern_outside_if", &[]));
            }
            ExprKind::If {
                cond,
                then,
                otherwise,
            } => K::Cond {
                then: b(self.expr(then)?),
                cond: b(self.expr(cond)?),
                els: b(self.expr(otherwise)?),
            },
            ExprKind::Diverge(_) => {
                return unsupported(yan_diag::message("E017.diverging_branch_outside", &[]));
            }
            ExprKind::Fallback(lhs, fb) => {
                let lhs = b(self.expr(lhs)?);
                let fb = match fb.as_ref() {
                    Fallback::Value(v) => h::Fallback::Value(self.expr(v)?),
                    Fallback::Bind(n, v) => h::Fallback::Bind(n.clone(), self.expr(v)?),
                    Fallback::Diverge(s) => match &s.kind {
                        StmtKind::Return(v) => {
                            h::Fallback::Return(v.as_ref().map(|v| self.expr(v)).transpose()?)
                        }
                        StmtKind::Fail(v) => h::Fallback::Fail(self.expr(v)?),
                        StmtKind::Break(None) => h::Fallback::Break,
                        StmtKind::Continue(None) => h::Fallback::Continue,
                        _ => return unsupported("this fallback"),
                    },
                    Fallback::Block(n, ss) => h::Fallback::Block(n.clone(), self.stmts(ss)?),
                };
                K::Fallback(lhs, Box::new(fb))
            }
            ExprKind::Lambda { params, body } => K::Lambda(params.clone(), b(self.expr(body)?)),
            ExprKind::Subject(_) => return self.subject(e),
            ExprKind::Cast(x, t) => K::Cast(b(self.expr(x)?), self.ty(t)?),
            ExprKind::UnitNum { num, unit } => {
                let n = num.replace('_', "");
                let lit = if n.contains(['.', 'e', 'E']) {
                    h::Lit::Float(n)
                } else {
                    h::Lit::Int(n)
                };
                K::Binary(
                    "*",
                    b(mk(h::ExprKind::Lit(lit), e.span)),
                    b(mk(h::ExprKind::Name(unit.clone()), e.span)),
                )
            }
            ExprKind::Temporal { text, .. } => {
                let Some((code, msg)) = invalid_temporal(text) else {
                    return unsupported(yan_diag::message("E017.date_time_literals", &[]));
                };
                self.err(code, e.span, &msg);
                K::Lit(h::Lit::Int("0".into()))
            }
            // A grid is its rows as nested lists; the expected `Array` type checks the shape (R463).
            ExprKind::Grid(rows) => K::List(
                rows.iter()
                    .map(|r| Ok(mk(K::List(self.exprs(r)?), e.span)))
                    .collect::<R<_>>()?,
            ),
            ExprKind::Stage(x) => K::Stage(b(self.expr(x)?)),
            ExprKind::Asm { .. } => return unsupported("`asm`"),
            ExprKind::Reflect(x, f) => K::Reflect(b(self.expr(x)?), f.clone()),
            ExprKind::Block(_) | ExprKind::ParFor { .. } => {
                return unsupported(yan_diag::message("E017.block_par_values", &[]));
            }
        };
        Ok(mk(kind, span))
    }

    fn exprs(&mut self, xs: &[Expr]) -> R<Vec<h::Expr>> {
        xs.iter().map(|x| self.expr(x)).collect()
    }

    /// `.a.b(c)` in argument position: a closure over a fresh parameter (15.3). Only the
    /// closure reading is lowered; `ColExpr` subjects need the expected type.
    fn subject(&mut self, e: &Expr) -> R<h::Expr> {
        const IT: &str = "it";
        fn reroot(e: &Expr) -> Expr {
            let kind = match &e.kind {
                ExprKind::Subject(n) => ExprKind::Field(
                    Box::new(Expr {
                        kind: ExprKind::Name(IT.to_owned()),
                        span: e.span,
                    }),
                    n.clone(),
                ),
                ExprKind::Field(x, n) => ExprKind::Field(Box::new(reroot(x)), n.clone()),
                ExprKind::Call(f, a) => ExprKind::Call(Box::new(reroot(f)), a.clone()),
                ExprKind::Index(x, i) => ExprKind::Index(Box::new(reroot(x)), i.clone()),
                ExprKind::Question(x) => ExprKind::Question(Box::new(reroot(x))),
                k => k.clone(),
            };
            Expr { kind, span: e.span }
        }
        let body = self.expr(&reroot(e))?;
        Ok(mk(
            h::ExprKind::Lambda(vec![IT.to_owned()], Box::new(body)),
            e.span,
        ))
    }
}

fn is_none(p: &Pattern) -> bool {
    matches!(&p.kind, PatKind::Lit(l) if matches!(l.kind, ExprKind::NoneLit))
}

fn bind_pat(n: Name) -> h::Pat {
    h::Pat::Path {
        path: vec![n],
        args: None,
    }
}

/// The present conditions joined by `and`.
fn and_all<const N: usize>(cs: [Option<h::Expr>; N], at: Span) -> h::Expr {
    cs.into_iter()
        .flatten()
        .reduce(|a, b| mk(h::ExprKind::Binary("and", Box::new(a), Box::new(b)), at))
        .expect("at least one condition")
}

/// Whether a loop body has a `continue` for its own loop.
fn continues(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Continue(_) => true,
        StmtKind::If {
            branches,
            otherwise,
        } => {
            branches.iter().any(|(_, b)| continues(b))
                || otherwise.as_deref().is_some_and(continues)
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|a| match &a.body {
            ArmBody::Block(b) => continues(b),
            ArmBody::Expr(_) => false,
        }),
        StmtKind::With { body, .. } | StmtKind::Unsafe(body) => continues(body),
        _ => false,
    })
}

/// Rewrites a body whose last statement is a value into one that returns it.
fn tail_return(stmts: &mut [h::Stmt]) {
    type Cache = HashMap<*const h::Block, (Arc<h::Block>, Arc<h::Block>)>;

    fn rewrite(stmts: &mut [h::Stmt], seen: &mut Cache) {
        let Some(last) = stmts.last_mut() else {
            return;
        };
        match &mut last.kind {
            h::StmtKind::Expr(e) => {
                let e = e.clone();
                last.kind = h::StmtKind::Return(Some(e));
            }
            h::StmtKind::If { arms, els } => {
                arms.iter_mut()
                    .for_each(|(_, b)| rewrite(&mut b.stmts, seen));
                if let Some(b) = els {
                    rewrite(&mut b.stmts, seen);
                }
            }
            h::StmtKind::Match { cases, .. } => {
                for case in cases {
                    let key = Arc::as_ptr(&case.body);
                    if let Some((_, rewritten)) = seen.get(&key) {
                        case.body = rewritten.clone();
                    } else if Arc::strong_count(&case.body) > 1 {
                        let original = case.body.clone();
                        rewrite(&mut case.body_mut().stmts, seen);
                        seen.insert(key, (original, case.body.clone()));
                    } else {
                        rewrite(&mut case.body_mut().stmts, seen);
                    }
                }
            }
            h::StmtKind::Select(arms) => {
                arms.iter_mut()
                    .for_each(|a| rewrite(&mut a.body.stmts, seen));
            }
            h::StmtKind::With { body, .. } => rewrite(&mut body.stmts, seen),
            h::StmtKind::Unsafe(body) => rewrite(body, seen),
            h::StmtKind::StageIf { then, els, .. } => {
                rewrite(then, seen);
                if let Some(b) = els {
                    rewrite(b, seen);
                }
            }
            _ => {}
        }
    }
    rewrite(stmts, &mut HashMap::new());
}

/// Yan's built-in type `n` with `k` type arguments, as Yan Agent spells it (16.3).
fn yan_type(n: &str, k: usize) -> Option<&'static str> {
    yan_names::type_row(n, yan_names::Surface::Yn)
        .filter(|r| r.arity == k)
        .map(|r| r.yir)
}

fn binop_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Or => "or",
        BinOp::And => "and",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::In => "in",
        BinOp::NotIn => "not in",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::BitAnd => "&",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::FloorDiv => "//",
        BinOp::Mod => "%",
        BinOp::MatMul => "@",
        BinOp::Pow => "**",
    }
}

// ---- capability inference for non-`pub` functions (15.3)

fn infer_caps(m: &Module) -> HashMap<String, Vec<String>> {
    let fns: HashMap<&str, &FnDef> = m
        .items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Fn(f) => Some((f.sig.name.as_str(), f)),
            _ => None,
        })
        .collect();
    let mut caps: HashMap<String, HashSet<String>> = HashMap::new();
    // Each function called, with the capabilities that a handler of the caller serves at every call.
    let mut calls: HashMap<String, Vec<(String, HashSet<String>)>> = HashMap::new();
    for (name, f) in &fns {
        let mut names = Names::new();
        let mut bound = HashSet::new();
        for p in &f.sig.params {
            if let Param::Value { name, .. } = p {
                bound.insert(name.clone());
            }
        }
        body_names(&f.body, &mut names, &mut bound);
        let declared: HashSet<String> = match &f.sig.uses {
            Some(cs) => cs
                .iter()
                .filter_map(|c| match c {
                    CapItem::Named { name, .. } => Some(name.clone()),
                    _ => None,
                })
                .collect(),
            None => names
                .keys()
                .filter(|n| CAPS.contains(&n.as_str()) && !bound.contains(*n))
                .cloned()
                .collect(),
        };
        caps.insert((*name).to_owned(), declared);
        let callees = names
            .keys()
            .filter(|n| fns.contains_key(n.as_str()) && !bound.contains(*n) && n.as_str() != *name)
            .map(|n| (n.clone(), names.served.get(n).cloned().unwrap_or_default()))
            .collect();
        calls.insert((*name).to_owned(), callees);
    }
    loop {
        let mut changed = false;
        for (name, f) in &fns {
            if f.sig.uses.is_some() {
                continue;
            }
            let extra: HashSet<String> = calls[*name]
                .iter()
                .flat_map(|(c, served)| caps[c].difference(served).cloned())
                .collect();
            let own = caps.get_mut(*name).expect("every fn has an entry");
            for c in extra {
                changed |= own.insert(c);
            }
        }
        if !changed {
            break;
        }
    }
    caps.into_iter()
        .map(|(k, v)| {
            let mut v: Vec<_> = v.into_iter().collect();
            v.sort();
            (k, v)
        })
        .collect()
}

/// Each free name a body reads, at its first use.
#[derive(Default)]
struct Names {
    seen: HashMap<String, Span>,
    /// The capabilities that a `with` block around every reading of the name binds.
    served: HashMap<String, HashSet<String>>,
}

impl Names {
    fn new() -> Self {
        Self::default()
    }

    /// `n` is read at `at`, outside every `with` block of what is collected.
    fn read(&mut self, n: &str, at: Span) {
        self.seen.entry(n.to_owned()).or_insert(at);
        self.served.remove(n);
    }

    /// Adds what the body of `with cap = ...` reads. The capability itself is the handler's there.
    fn read_under(&mut self, cap: &str, mut inner: Names) {
        inner.seen.remove(cap);
        for (n, at) in inner.seen {
            let mut served = inner.served.remove(&n).unwrap_or_default();
            served.insert(cap.to_owned());
            if self.seen.contains_key(&n) {
                let before = self.served.remove(&n).unwrap_or_default();
                served.retain(|c| before.contains(c));
            }
            self.seen.entry(n.clone()).or_insert(at);
            if !served.is_empty() {
                self.served.insert(n, served);
            }
        }
    }
}

impl std::ops::Deref for Names {
    type Target = HashMap<String, Span>;
    fn deref(&self) -> &Self::Target {
        &self.seen
    }
}

fn body_names(b: &Body, names: &mut Names, bound: &mut HashSet<String>) {
    match b {
        Body::Expr(e) => expr_names(e, names, bound),
        Body::Block { contracts, stmts } => {
            contracts
                .iter()
                .for_each(|c| expr_names(&c.expr, names, bound));
            stmts.iter().for_each(|s| stmt_names(s, names, bound));
        }
        Body::Clauses { contracts, arms } => {
            contracts
                .iter()
                .for_each(|c| expr_names(&c.expr, names, bound));
            arms.iter().for_each(|a| arm_names(a, names, bound));
        }
    }
}

fn pat_binds(p: &Pattern, bound: &mut HashSet<String>) {
    match &p.kind {
        PatKind::Bind(n) => {
            bound.insert(n.clone());
        }
        PatKind::Ctor {
            args: Some(args), ..
        } => {
            for a in args {
                match a {
                    PPat::Pos(p) | PPat::Named(_, Some(p)) => pat_binds(p, bound),
                    PPat::Named(n, None) => {
                        bound.insert(n.clone());
                    }
                    PPat::Rest => {}
                }
            }
        }
        PatKind::Tuple(ps) | PatKind::Or(ps) => ps.iter().for_each(|p| pat_binds(p, bound)),
        PatKind::Slice(ps) => {
            for s in ps {
                match s {
                    SPat::Pat(p) => pat_binds(p, bound),
                    SPat::Rest(Some(n)) => {
                        bound.insert(n.clone());
                    }
                    SPat::Rest(None) => {}
                }
            }
        }
        PatKind::As(p, n) => {
            pat_binds(p, bound);
            bound.insert(n.clone());
        }
        _ => {}
    }
}

fn arm_names(a: &Arm, names: &mut Names, bound: &mut HashSet<String>) {
    pat_binds(&a.pattern, bound);
    if let Some(g) = &a.guard {
        expr_names(g, names, bound);
    }
    arm_body_names(&a.body, names, bound);
}

fn arm_body_names(b: &ArmBody, names: &mut Names, bound: &mut HashSet<String>) {
    match b {
        ArmBody::Expr(e) => expr_names(e, names, bound),
        ArmBody::Block(ss) => ss.iter().for_each(|s| stmt_names(s, names, bound)),
    }
}

fn stmt_names(s: &Stmt, names: &mut Names, bound: &mut HashSet<String>) {
    let e = |x: &Expr, names: &mut Names, bound: &mut HashSet<String>| expr_names(x, names, bound);
    let block = |ss: &[Stmt], names: &mut Names, bound: &mut HashSet<String>| {
        ss.iter().for_each(|s| stmt_names(s, names, bound))
    };
    match &s.kind {
        StmtKind::Expr(x)
        | StmtKind::Fail(x)
        | StmtKind::Yield(x)
        | StmtKind::Assert(x)
        | StmtKind::Become(x)
        | StmtKind::Return(Some(x)) => e(x, names, bound),
        StmtKind::Assign { place, value, .. } => {
            e(place, names, bound);
            e(value, names, bound);
        }
        StmtKind::Let { pattern, value, .. } => {
            pat_binds(pattern, bound);
            e(value, names, bound);
        }
        StmtKind::If {
            branches,
            otherwise,
        } => {
            for (c, b) in branches {
                e(c, names, bound);
                block(b, names, bound);
            }
            if let Some(b) = otherwise {
                block(b, names, bound);
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            e(scrutinee, names, bound);
            arms.iter().for_each(|a| arm_names(a, names, bound));
        }
        StmtKind::For {
            pattern,
            iter,
            invariants,
            body,
            ..
        } => {
            pat_binds(pattern, bound);
            e(iter, names, bound);
            invariants
                .iter()
                .for_each(|c| expr_names(&c.expr, names, bound));
            block(body, names, bound);
        }
        StmtKind::While {
            cond,
            invariants,
            body,
            ..
        } => {
            e(cond, names, bound);
            invariants
                .iter()
                .for_each(|c| expr_names(&c.expr, names, bound));
            block(body, names, bound);
        }
        StmtKind::Loop { body, .. } | StmtKind::Par { body, .. } | StmtKind::Unsafe(body) => {
            block(body, names, bound)
        }
        StmtKind::With { kind, body } => {
            match kind {
                WithKind::Bind { name, value, .. } => {
                    e(value, names, bound);
                    // Only references made inside the body see this handler.
                    let mut inner = Names::new();
                    block(body, &mut inner, bound);
                    names.read_under(name, inner);
                    return;
                }
                WithKind::Deadline(x)
                | WithKind::Timeout(x)
                | WithKind::Shield(x)
                | WithKind::Supervisor(x) => e(x, names, bound),
            }
            block(body, names, bound);
        }
        StmtKind::Select(arms) => {
            for a in arms {
                e(&a.op, names, bound);
                if let Some(p) = &a.pattern {
                    pat_binds(p, bound);
                }
                arm_body_names(&a.body, names, bound);
            }
        }
        StmtKind::StageFor {
            pattern,
            iter,
            body,
        } => {
            pat_binds(pattern, bound);
            e(iter, names, bound);
            block(body, names, bound);
        }
        StmtKind::StageIf {
            cond,
            then,
            otherwise,
        } => {
            e(cond, names, bound);
            block(then, names, bound);
            if let Some(b) = otherwise {
                block(b, names, bound);
            }
        }
        StmtKind::Return(None)
        | StmtKind::Reveal(_)
        | StmtKind::Break(_)
        | StmtKind::Continue(_)
        | StmtKind::Unreachable => {}
    }
}

fn expr_names(e: &Expr, names: &mut Names, bound: &mut HashSet<String>) {
    let mut go = |x: &Expr| expr_names(x, names, bound);
    match &e.kind {
        ExprKind::Name(n) => {
            names.read(n, e.span);
        }
        ExprKind::Str(s) => {
            for p in &s.parts {
                if let StrPart::Interp { expr, .. } = p {
                    go(expr);
                }
            }
        }
        ExprKind::Paren(x)
        | ExprKind::Stage(x)
        | ExprKind::Field(x, _)
        | ExprKind::TypeField(x, _)
        | ExprKind::Reflect(x, _)
        | ExprKind::Cast(x, _)
        | ExprKind::Unary(_, x) => go(x),
        ExprKind::Question(x) => go(x),
        ExprKind::Tuple(xs) | ExprKind::List(xs) | ExprKind::Set(xs) => xs.iter().for_each(go),
        ExprKind::Grid(rows) => rows.iter().flatten().for_each(go),
        ExprKind::Map(kvs) => kvs.iter().for_each(|(k, v)| {
            go(k);
            go(v);
        }),
        ExprKind::Call(f, args) => {
            expr_names(f, names, bound);
            for a in args {
                match &a.kind {
                    ArgKind::Value(x) | ArgKind::Ref(x) | ArgKind::Become(x) => {
                        expr_names(x, names, bound)
                    }
                    ArgKind::Pun => {
                        if let Some(l) = &a.label {
                            names.read(l, a.span);
                        }
                    }
                }
            }
        }
        ExprKind::Index(x, ix) => {
            go(x);
            fn ix_names(i: &IxArg, names: &mut Names, bound: &mut HashSet<String>) {
                match i {
                    IxArg::Expr(x) => expr_names(x, names, bound),
                    IxArg::Slice { lo, hi, .. } => lo
                        .iter()
                        .chain(hi)
                        .for_each(|x| expr_names(x, names, bound)),
                    IxArg::Labeled(_, i) => ix_names(i, names, bound),
                }
            }
            ix.iter().for_each(|i| ix_names(i, names, bound));
        }
        ExprKind::Binary(_, l, r) => {
            go(l);
            go(r);
        }
        ExprKind::Is { value, pattern, .. } => {
            go(value);
            pat_binds(pattern, bound);
        }
        ExprKind::If {
            cond,
            then,
            otherwise,
        } => {
            go(cond);
            go(then);
            go(otherwise);
        }
        ExprKind::Fallback(lhs, fb) => {
            expr_names(lhs, names, bound);
            match fb.as_ref() {
                Fallback::Value(v) => expr_names(v, names, bound),
                Fallback::Bind(n, v) => {
                    bound.insert(n.clone());
                    expr_names(v, names, bound);
                }
                Fallback::Diverge(s) => stmt_names(s, names, bound),
                Fallback::Block(n, ss) => {
                    if let Some(n) = n {
                        bound.insert(n.clone());
                    }
                    ss.iter().for_each(|s| stmt_names(s, names, bound));
                }
            }
        }
        ExprKind::Lambda { params, body } => {
            bound.extend(params.iter().cloned());
            expr_names(body, names, bound);
        }
        ExprKind::Block(ss) => ss.iter().for_each(|s| stmt_names(s, names, bound)),
        ExprKind::ParFor {
            limit,
            pattern,
            iter,
            body,
            ..
        } => {
            if let Some(l) = limit {
                expr_names(l, names, bound);
            }
            pat_binds(pattern, bound);
            expr_names(iter, names, bound);
            body.iter().for_each(|s| stmt_names(s, names, bound));
        }
        ExprKind::Asm { args, .. } => {
            for a in args {
                if let AsmArg::Operand { value, .. } = a {
                    expr_names(value, names, bound);
                }
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod cap_selftest {
    use super::*;

    /// What a callee needs is served by the handler around the call, when one is around each call.
    #[test]
    fn a_handler_serves_the_callees_of_its_block() {
        let src = "say() =\n  io.print(\"a\")\n  log.info(\"b\")\n\ninside() =\n  with io = handler()\n    say()\n\nboth() =\n  with io = handler()\n    say()\n  with log = handler()\n    say()\n\nnested() =\n  with io = handler()\n    with log = handler()\n      say()\n\nout() =\n  with io = handler()\n    say()\n  say()\n\nthrough() =\n  inside()\n";
        let (m, ds) = crate::parse("t.yn", src);
        assert!(ds.is_empty(), "{ds:?}");
        let caps = infer_caps(&m);
        let of = |f: &str| caps[f].join(" ");
        assert_eq!(of("inside"), "log");
        assert_eq!(of("both"), "io log");
        assert_eq!(of("nested"), "");
        assert_eq!(of("out"), "io log");
        assert_eq!(of("through"), "log");
    }

    #[test]
    fn a_handler_excludes_only_uses_inside_its_block() {
        let src = "f() =\n  with io = handler()\n    io.print(\"inside\")\n  io.print(\"outside\")\n\ng() =\n  with io = handler()\n    io.print(\"inside\")\n";
        let (m, ds) = crate::parse("t.yn", src);
        assert!(ds.is_empty(), "{ds:?}");
        let caps = infer_caps(&m);
        assert_eq!(caps["f"], ["io"]);
        assert!(caps["g"].is_empty());
    }
}

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn reused_match_bodies_account_for_generated_slice_bindings() {
        for (count, expected) in [(2, false), (400, true)] {
            let alts = (0..8)
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join(" | ");
            let binds = (0..count)
                .map(|i| format!("v{i}"))
                .collect::<Vec<_>>()
                .join(", ");
            let src = format!(
                "f(x: int, xs: List[int]) -> int =\n  match x\n    {alts} ->\n      match xs\n        [{binds}] -> 1\n"
            );
            let (m, parse) = crate::parse("m.yn", &src);
            assert!(parse.is_empty(), "{parse:?}");
            let (_, diagnostics) = lower("m.yn", &src, &m).unwrap();
            assert_eq!(
                diagnostics
                    .iter()
                    .any(|d| d.code == "E017" && d.message.contains("match expansion")),
                expected
            );
        }
    }

    #[test]
    fn match_expansion_reports_a_diagnostic() {
        // An ordinary small match stays below the budget; a wide match with a shared source
        // arm body is rejected when lowering its copies would exceed the budget.
        let program = |n: usize| {
            format!(
                "f(x: Int) -> Int =\n  match x\n    {} -> 1\n",
                (0..n)
                    .map(|i| i.to_string())
                    .collect::<Vec<_>>()
                    .join(" | ")
            )
        };
        for (n, exceeds) in [(3, false), (MAX_MATCH_EXPANSION / 2 + 2, true)] {
            let src = program(n);
            let (m, parse) = crate::parse("m.yn", &src);
            assert!(parse.is_empty(), "{parse:?}");
            let (hir, diagnostics) = lower("m.yn", &src, &m).unwrap();
            assert_eq!(
                diagnostics
                    .iter()
                    .any(|d| d.code == "E017" && d.message.contains("match expansion")),
                exceeds,
                "{diagnostics:?}"
            );
            if !exceeds {
                let h::ItemKind::Func(f) = &hir.items[0].kind else {
                    panic!("expected a function");
                };
                let h::StmtKind::Match { cases, .. } = &f.body.as_ref().unwrap().stmts[0].kind
                else {
                    panic!("expected a match");
                };
                assert_eq!(cases.len(), n);
                assert!(
                    cases[1..]
                        .iter()
                        .all(|case| Arc::ptr_eq(&cases[0].body, &case.body))
                );
            }
        }
    }
}

#[cfg(test)]
mod temporal_tests {
    use super::invalid_temporal;

    /// R600: a zone the bundled tzdb lacks is E540 in a zoned literal too (#1209).
    #[test]
    fn a_zoned_literal_in_an_unknown_zone_is_e540() {
        let code = |t: &str| invalid_temporal(t).map(|(c, _)| c);
        assert_eq!(code("2026-03-01T10:00[Mars/Olympus]"), Some("E540"));
        assert_eq!(code("2026-03-01T10:00[Europe/Paris]"), None);
        assert_eq!(code("2026-03-01T10:00Z[UTC]"), None);
        assert_eq!(code("2026-02-30T10:00[Europe/Paris]"), Some("E540"));
    }
}
