//! One name, one item (17.2, R1652): a second type or trait of a name, or a second function,
//! subscript, constant, foreign item or constructor, is E250 at its name. Types and values are
//! told apart by where they are written, and a class, a newtype and a variant are both: the type
//! or its sum, and the function that makes a value.

use std::collections::HashMap;
use std::collections::hash_map::Entry;

use yan_core::ast as y;
use yan_diag::{Diagnostic, Span, message};
use yan_hir as j;

use crate::Cx;
use crate::cap_names::word_span;

/// What a name is looked up as.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Type,
    Value,
    /// The constructor of the class or newtype of the name.
    Ctor,
    /// A variant, which another sum may declare too: then `Sum.V` names it (R1110).
    Variant,
}

/// The names declared so far, as types and as values, each with its role and place.
#[derive(Default)]
struct Names {
    types: HashMap<String, (Role, Span)>,
    values: HashMap<String, (Role, Span)>,
}

impl Names {
    /// Declare `name`, or give the place of the item that has it.
    fn declare(&mut self, role: Role, name: &str, at: Span) -> Option<Span> {
        let space = match role {
            Role::Type => &mut self.types,
            _ => &mut self.values,
        };
        match space.entry(name.to_owned()) {
            Entry::Vacant(e) => {
                e.insert((role, at));
                None
            }
            Entry::Occupied(e) => {
                let (first, before) = *e.get();
                ((first, role) != (Role::Variant, Role::Variant)).then_some(before)
            }
        }
    }
}

/// The names that `it` declares in its module, each where it is written.
fn names(it: &j::Item) -> Vec<(Role, &str, Span)> {
    match &it.kind {
        j::ItemKind::Func(f) | j::ItemKind::Sub(f) | j::ItemKind::Lemma(f) => {
            vec![(Role::Value, &f.name, f.name_span)]
        }
        j::ItemKind::Const { name, .. } => vec![(Role::Value, name, it.name_span)],
        j::ItemKind::Trait(t) => vec![(Role::Type, &t.name, it.name_span)],
        j::ItemKind::Record(r) => both(&r.name, it.name_span),
        j::ItemKind::Type(t) => match &t.rhs {
            j::TypeRhs::Newtype(_) => both(&t.name, it.name_span),
            j::TypeRhs::Sum(vs) => {
                let variants = vs.iter().map(|v| (Role::Variant, &v.name[..], v.name_span));
                let sum = (Role::Type, &t.name[..], it.name_span);
                std::iter::once(sum).chain(variants).collect()
            }
            _ => vec![(Role::Type, &t.name, it.name_span)],
        },
        j::ItemKind::Extern(x) => (x.items.iter())
            .map(|i| match i {
                j::XItem::Fn {
                    name, name_span, ..
                } => (Role::Value, name.as_str(), *name_span),
                j::XItem::Static { name, ty_span, .. } => (Role::Value, name.as_str(), *ty_span),
                j::XItem::Type { name, .. } => (Role::Type, name.as_str(), it.name_span),
            })
            .collect(),
        j::ItemKind::Impl(_) | j::ItemKind::Verbatim(_) => Vec::new(),
    }
}

/// A class or a newtype: a type, and the constructor of its values.
fn both(name: &str, at: Span) -> Vec<(Role, &str, Span)> {
    vec![(Role::Type, name, at), (Role::Ctor, name, at)]
}

/// Where `name` is written: at `at`, which is a variant's own place on its sum's line, or else the
/// first place on that line.
fn place(cx: &Cx, at: Span, name: &str) -> Span {
    let line = at
        .line
        .checked_sub(1)
        .and_then(|n| cx.src.lines().nth(n as usize));
    let Some(line) = line else { return at };
    let rest = line.get(at.col.saturating_sub(1) as usize..).unwrap_or("");
    if rest.starts_with(name) {
        return at;
    }
    word_span(cx, at, name, "")
}

/// E250 for each item of `m` that has the name of an earlier one, which is taken out, so that the
/// name means the first item for the rest of elaboration. A type whose constructor alone has an
/// earlier item's name stays, as what is written in type position still means it.
pub(crate) fn check(m: &mut j::Module, cx: &mut Cx) {
    let mut first = Names::default();
    m.items.retain(|it| {
        let mut out = false;
        for (role, name, at) in names(it) {
            // A variant keeps its bare name in a copy from another module, which checks it there.
            if role == Role::Variant && at.is_pulled() {
                continue;
            }
            let at = place(cx, at, name);
            let Some(before) = first.declare(role, name, at) else {
                continue;
            };
            // The check also runs on what attributes add, and a type that stays is told once.
            if !(cx.diags.iter()).any(|d| d.code == "E250" && d.span == at) {
                cx.err("E250", at, name, message("E250", &[("name", name)]));
                cx.label(before, &message("E250.label_first_defined", &[]));
            }
            if matches!(role, Role::Type | Role::Value) {
                out = true;
                break; // What is taken out declares nothing else.
            }
        }
        !out
    });
}

/// [`check`] for `m`, a module of hand-written Yan Core.
pub fn check_yir(file: &str, m: &y::Module) -> Vec<Diagnostic> {
    let mut first = Names::default();
    let mut out = Vec::new();
    for it in &m.items {
        let (roles, path): (&[Role], _) = match &it.kind {
            y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => (&[Role::Value], &f.path),
            y::ItemKind::Const(c) => (&[Role::Value], &c.path),
            y::ItemKind::Lazy(l) => (&[Role::Value], &l.path),
            y::ItemKind::Record(r) => (&[Role::Type, Role::Ctor], &r.path),
            y::ItemKind::Newtype(n) => (&[Role::Type, Role::Ctor], &n.path),
            y::ItemKind::Sum(s) => (&[Role::Type], &s.path),
            y::ItemKind::Trait(t) => (&[Role::Type], &t.path),
            y::ItemKind::Inst(_)
            | y::ItemKind::Impl(_)
            | y::ItemKind::Test(_)
            | y::ItemKind::Extern(_) => continue,
        };
        let path = path.join(".");
        let mut names: Vec<(Role, &str)> = roles.iter().map(|r| (*r, &path[..])).collect();
        if let y::ItemKind::Sum(s) = &it.kind {
            names.extend(s.variants.iter().map(|v| (Role::Variant, &v.name[..])));
        }
        for (role, name) in names {
            let Some(before) = first.declare(role, name, it.span) else {
                continue;
            };
            let item = format!("{}.{name}", m.path.join("."));
            let msg = message("E250", &[("name", name)]);
            let mut d = Diagnostic::error("E250", file, it.span, name, msg).with_item(&item);
            let label = message("E250.label_first_defined", &[]);
            d.labels.push(yan_diag::Label::new(before, &label));
            out.push(d);
            if matches!(role, Role::Type | Role::Value) {
                break;
            }
        }
    }
    out
}
