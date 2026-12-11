//! `meta.info` of a module path (10.4, RFC 0105). The call is rewritten, where it is written, to
//! the `ModuleInfo` it denotes: the declarations and aliases of the module that the module
//! holding the call may name (RFC 0103 D3), each list sorted by name. A declaration is the
//! `DeclInfo` an attribute function receives, built by the same code.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use yan_diag::Span;
use yan_hir as j;

use super::{Linker, visible};
use crate::attrfn::{
    const_subject, construct, decl_info, expr, field, subject, text, type_expr, vis_expr,
};

/// The value and type names of a module's own items, which its bare names stand for.
pub(super) fn own_names(items: &[j::Item]) -> (HashSet<String>, HashSet<String>) {
    let (mut own, mut own_types) = (HashSet::new(), HashSet::new());
    for it in items {
        match &it.kind {
            j::ItemKind::Func(f) => {
                own.insert(f.name.clone());
            }
            j::ItemKind::Const { name, .. } => {
                own.insert(name.clone());
            }
            j::ItemKind::Record(r) => {
                own.insert(r.name.clone());
                own_types.insert(r.name.clone());
            }
            j::ItemKind::Type(t) => {
                own_types.insert(t.name.clone());
            }
            // A trait is named where a type is: in a bound, a supertrait list or an impl.
            j::ItemKind::Trait(t) => {
                own_types.insert(t.name.clone());
            }
            j::ItemKind::Extern(x) => {
                for xi in &x.items {
                    if let j::XItem::Fn { name, .. } | j::XItem::Static { name, .. } = xi {
                        own.insert(name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    (own, own_types)
}

fn variant(sum: &str, v: &str, fields: Vec<j::Arg>, span: Span) -> j::Expr {
    let head = expr(j::ExprKind::Name(sum.into()), span);
    construct(
        expr(j::ExprKind::Attr(Box::new(head), v.into(), span), span),
        fields,
        span,
    )
}

/// A type name the attribute pass spells `a.T` becomes the path the linker resolves.
fn dotted(e: &mut j::Expr, heads: &HashSet<String>) {
    use j::ExprKind as K;
    match &mut e.kind {
        K::Name(n) if n.contains('.') => {
            let mut parts = n.split('.');
            let head = parts.next().unwrap_or_default();
            if heads.contains(head) {
                let span = e.span;
                let mut path = expr(K::Name(head.to_owned()), span);
                for p in parts {
                    path = expr(K::Attr(Box::new(path), p.to_owned(), span), span);
                }
                *e = path;
            }
        }
        K::Call(f, args) => {
            dotted(f, heads);
            for a in args {
                if let j::ArgKind::Expr(x) = &mut a.kind {
                    dotted(x, heads);
                }
            }
        }
        K::Attr(inner, ..) => dotted(inner, heads),
        K::Index(a, b) => {
            dotted(a, heads);
            dotted(b, heads);
        }
        K::Tuple(es) | K::List(es) => es.iter_mut().for_each(|x| dotted(x, heads)),
        _ => {}
    }
}

/// What a module lists a declaration as.
enum Listed {
    Item(j::Expr),
    Alias(j::Expr),
}

impl Linker<'_> {
    /// The module that `meta.info(path)` reflects, when `path` names one.
    pub(super) fn reflected_module(&mut self, e: &j::Expr) -> Option<String> {
        let j::ExprKind::Call(f, args) = &e.kind else {
            return None;
        };
        if Self::spelled(f)? != ["meta", "info"] || self.locals.contains("meta") {
            return None;
        }
        let [
            j::Arg {
                name: None,
                kind: j::ArgKind::Expr(a),
                ..
            },
        ] = args.as_slice()
        else {
            return None;
        };
        let path = Self::spelled(a)?;
        // An item or local of that name is what the argument says.
        let shadowed = match (&self.at, path.as_slice()) {
            (None, [n]) => self.own_items.iter().any(|it| it.kind.name() == n),
            (Some(_), [n]) => self.own.contains(n) || self.own_types.contains(n),
            _ => false,
        };
        if shadowed || self.locals.contains(&path[0]) {
            return None;
        }
        if let Some(m) = self.names.get(&path.join(".")) {
            return Some(m.clone());
        }
        match self.split(&path)? {
            (m, []) => Some(m),
            _ => None,
        }
    }

    fn top_scope(&self) -> (HashMap<String, String>, HashSet<String>) {
        let ms = &self.env.modules;
        (
            ms.iter().map(|m| (m.clone(), m.clone())).collect(),
            ms.iter()
                .filter_map(|m| m.split('.').next().map(str::to_owned))
                .collect(),
        )
    }

    fn items_of(&mut self, module: &str) -> Option<(Vec<j::Item>, Vec<j::Reexport>)> {
        if module == self.env.this {
            return Some((self.own_items.clone(), self.own_reexports.clone()));
        }
        let m = self.module(module)?;
        Some((m.items.clone(), m.reexports.clone()))
    }

    /// Resolve the names of `e`, an expression built over the items of `module`, as that module
    /// reads them.
    fn in_module(&mut self, module: &str, items: &[j::Item], e: &mut j::Expr) {
        let (names, heads) = self.top_scope();
        let (own, own_types) = own_names(items);
        let this = module == self.env.this;
        let saved = (
            std::mem::replace(&mut self.at, (!this).then(|| module.to_owned())),
            std::mem::replace(&mut self.own, Rc::new(own)),
            std::mem::replace(&mut self.own_types, Rc::new(own_types)),
            std::mem::take(&mut self.locals),
            std::mem::replace(&mut self.shift, false),
            std::mem::replace(&mut self.names, names),
            std::mem::replace(&mut self.heads, heads),
        );
        self.enter(module);
        dotted(e, &self.heads);
        self.expr(e);
        (
            self.at,
            self.own,
            self.own_types,
            self.locals,
            self.shift,
            self.names,
            self.heads,
        ) = saved;
    }

    /// The `Subject` of `it`, a declaration of `module`, or none for a kind a module does not
    /// list (RFC 0105 D3).
    fn listed(
        &mut self,
        module: &str,
        items: &[j::Item],
        it: &j::Item,
        span: Span,
    ) -> Result<Option<Listed>, String> {
        let name = it.kind.name();
        let refuse = |what: &str| {
            Err(yan_diag::message(
                "modinfo.meta_info_module",
                &[("module", module), ("what", what), ("name", name)],
            ))
        };
        let built = |s: crate::R<Option<j::Expr>>| match s {
            Ok(Some(s)) => Ok(s),
            Ok(None) => unreachable!("a listed kind has a subject"),
            Err(u) => Err(yan_diag::message(
                "modinfo.meta_info_module_2",
                &[
                    ("module", module),
                    ("name", name),
                    ("what", &u.what.to_string()),
                ],
            )),
        };
        let mut listed = match &it.kind {
            j::ItemKind::Func(f) if !f.tparams.is_empty() => {
                return refuse(&yan_diag::message("modinfo.generic_function", &[]));
            }
            j::ItemKind::Func(_) => Listed::Item(built(subject(it, span))?),
            j::ItemKind::Record(r) if !r.tparams.is_empty() => {
                return refuse(&yan_diag::message("modinfo.generic_record", &[]));
            }
            j::ItemKind::Record(_) => Listed::Item(built(subject(it, span))?),
            j::ItemKind::Type(t) => match &t.rhs {
                _ if !t.tparams.is_empty() => {
                    return refuse(&yan_diag::message("modinfo.generic_type", &[]));
                }
                j::TypeRhs::Sum(_) | j::TypeRhs::Newtype(_) => {
                    Listed::Item(built(subject(it, span))?)
                }
                // `type M = f(T)` declares the type the function reifies, which no handle
                // written before the reifier ran can name.
                j::TypeRhs::Alias(ts) if matches!(ts.as_slice(), [j::Type::Call { .. }]) => {
                    return refuse(&yan_diag::message("modinfo.reified_type", &[]));
                }
                j::TypeRhs::Alias(ts) => match ts.as_slice() {
                    [t] => Listed::Alias(variant(
                        "Subject",
                        "Type",
                        vec![field("ty", built(type_expr(t, span).map(Some))?)],
                        span,
                    )),
                    _ => return refuse(&yan_diag::message("modinfo.union_alias", &[])),
                },
                j::TypeRhs::Caps(_) => {
                    return refuse(&yan_diag::message("modinfo.capability_set", &[]));
                }
            },
            j::ItemKind::Trait(t) if !t.tparams.is_empty() => {
                return refuse(&yan_diag::message("modinfo.generic_trait", &[]));
            }
            // The linker copies no trait of another module.
            j::ItemKind::Trait(_) if module != self.env.this => return refuse("the trait"),
            j::ItemKind::Trait(_) => Listed::Item(built(subject(it, span))?),
            j::ItemKind::Const { ty, .. } => {
                Listed::Item(built(const_subject(ty, span).map(Some))?)
            }
            j::ItemKind::Extern(_) => {
                return refuse(&yan_diag::message("modinfo.extern_block", &[]));
            }
            j::ItemKind::Lemma(_)
            | j::ItemKind::Sub(_)
            | j::ItemKind::Verbatim(_)
            | j::ItemKind::Impl(_) => return Ok(None),
        };
        let (Listed::Item(e) | Listed::Alias(e)) = &mut listed;
        self.in_module(module, items, e);
        Ok(Some(listed))
    }

    /// The target of the re-export `r` of `module` (RFC 0084 D5), followed to its declaration.
    fn reexport_target(
        &mut self,
        module: &str,
        r: &j::Reexport,
        span: Span,
    ) -> Result<Option<j::Expr>, String> {
        let dep = self.dep_of(module);
        let modules = &self.env.modules;
        let global = |rel: String| match dep {
            Some(d) => d.modules.contains(&rel).then(|| d.global(&rel)),
            None => modules.contains(&rel).then_some(rel),
        };
        if let Some(target) = global(r.path.join(".")) {
            let handle = construct(
                expr(j::ExprKind::Name("Module".into()), span),
                vec![field("id", text(&target, span))],
                span,
            );
            return Ok(Some(variant(
                "Subject",
                "Module",
                vec![field("m", handle)],
                span,
            )));
        }
        let Some((item, parent)) = r.path.split_last() else {
            return Ok(None);
        };
        let Some(mut target) = global(parent.join(".")) else {
            return Ok(None);
        };
        let mut item = item.clone();
        // A chain of re-exports is followed to its item; the hop limit stops a cycle.
        for _ in 0..16 {
            match self.reexported(&target, &item, span) {
                Some(t) => (target, item) = t,
                None => break,
            }
        }
        let Some((items, _)) = self.items_of(&target) else {
            return Ok(None);
        };
        let Some(it) = items.iter().find(|it| it.kind.name() == item) else {
            return Ok(None);
        };
        Ok(self.listed(&target, &items, it, span)?.map(|l| match l {
            Listed::Item(e) | Listed::Alias(e) => e,
        }))
    }

    /// The `ModuleInfo` of `module` as the module holding the call at `span` sees it.
    pub(super) fn module_info(&mut self, module: &str, span: Span) -> Result<j::Expr, String> {
        let from = self.home(&self.at.clone().unwrap_or_else(|| self.env.this.clone()));
        let decl = self.home(module);
        let Some((items, reexports)) = self.items_of(module) else {
            return Err(yan_diag::message(
                "modinfo.meta_info_module_3",
                &[("module", module)],
            ));
        };
        // The declarations that carry an application of an attribute function (RFC 0105 D4).
        let fns: HashSet<&str> = items
            .iter()
            .filter(|it| super::is_attribute(it))
            .map(|it| it.kind.name())
            .collect();
        let applies = |d: &j::Decorator| match d.path.as_slice() {
            [f] => fns.contains(f.as_str()),
            [head, ..] => self.heads.contains(head),
            [] => false,
        };
        let applied: Vec<String> = items
            .iter()
            .filter(|it| it.decorators.iter().any(applies))
            .map(|it| it.kind.name().to_owned())
            .collect();
        let (mut decls, mut aliases) = (Vec::new(), Vec::new());
        for it in items.iter().filter(|it| visible(it.vis, &decl, &from)) {
            let name = it.kind.name();
            let named = |target: &str, e| {
                vec![
                    field("name", text(name, span)),
                    field(target, e),
                    field("vis", vis_expr(it.vis, span)),
                ]
            };
            match self.listed(module, &items, it, span)? {
                Some(Listed::Item(s)) => {
                    decls.push((name, decl_info(name, module, s, it.vis, span)));
                }
                Some(Listed::Alias(s)) => {
                    let info = expr(j::ExprKind::Name("AliasInfo".into()), span);
                    aliases.push((name, construct(info, named("target", s), span)));
                }
                None => {}
            }
        }
        for r in &reexports {
            let Some(target) = self.reexport_target(module, r, span)? else {
                continue;
            };
            let fields = vec![
                field("name", text(&r.name, span)),
                field("vis", vis_expr(j::Vis::Pub, span)),
                field("target", target),
            ];
            let info = expr(j::ExprKind::Name("AliasInfo".into()), span);
            aliases.push((r.name.as_str(), construct(info, fields, span)));
        }
        let sorted = |mut xs: Vec<(&str, j::Expr)>| {
            xs.sort_by(|a, b| a.0.cmp(b.0));
            expr(
                j::ExprKind::List(xs.into_iter().map(|(_, e)| e).collect()),
                span,
            )
        };
        let path = match self.dep_of(module) {
            Some(d) if d.local == module => "lib",
            Some(d) => &module[d.local.len() + 1..],
            None => module,
        };
        // What the applications add is known once they ran: the attribute pass builds the
        // function that lists it with the written declarations.
        let items = if applied.is_empty() {
            sorted(decls)
        } else {
            let lister = format!("__module_items_{}_", self.reflected.len());
            let call = construct(
                expr(j::ExprKind::Name(lister.clone()), span),
                vec![j::Arg {
                    name: None,
                    span,
                    kind: j::ArgKind::Expr(expr(j::ExprKind::Name("int".into()), span)),
                }],
                span,
            );
            let written = decls.into_iter().map(|(n, e)| (n.to_owned(), e)).collect();
            self.reflected.push(super::Reflected {
                lister,
                module: module.to_owned(),
                decl,
                from,
                written,
                span,
            });
            if module != self.env.this {
                for name in &applied {
                    self.need(module, name);
                }
            }
            call
        };
        Ok(construct(
            expr(j::ExprKind::Name("ModuleInfo".into()), span),
            vec![
                field("path", text(path, span)),
                field("items", items),
                field("aliases", sorted(aliases)),
            ],
            span,
        ))
    }
}
