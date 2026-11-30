//! Field visibility (RFC 0103 D1): a field is named only where the item rule of R1069 lets it be,
//! capped by its record's visibility. Every naming form asks here, and here asks the one predicate.

use yan_diag::Span;
use yan_hir as j;

use super::Lower;
use crate::package::{declared, field_vis, visible, written_in};

impl Lower<'_, '_, '_> {
    /// `x.(f)` as the place `x.name`, when `f` is bound to a field in this `#for` iteration. The
    /// place keeps the span of the written `x.(f)`.
    ///
    /// In the same iteration `f.name` is the name as a `str` literal and `f.vis` the level as its
    /// `Vis` variant; `f.ty` is left to the name lookup, where a stage-0 `Type` has no value.
    pub(super) fn unreflect(&mut self, e: &j::Expr) -> Option<j::Expr> {
        let bound = |f: &str| self.reflect.iter().rev().find(|(t, _)| t == f);
        let kind = match &e.kind {
            j::ExprKind::Reflect(x, f) => {
                let name = bound(f)?.1.name.clone();
                self.rewritten.insert(e.span);
                j::ExprKind::Attr(x.clone(), name, e.span)
            }
            j::ExprKind::Attr(x, field, _) => {
                let j::ExprKind::Name(f) = &x.kind else {
                    return None;
                };
                let (_, fd) = bound(f)?;
                match field.as_str() {
                    "name" => j::ExprKind::Lit(j::Lit::Str {
                        prefix: String::new(),
                        value: fd.name.clone(),
                    }),
                    "vis" => j::ExprKind::Call(
                        Box::new(j::Expr {
                            kind: j::ExprKind::Name(fd.vis.clone()?),
                            span: e.span,
                            paren: false,
                        }),
                        Vec::new(),
                    ),
                    _ => return None,
                }
            }
            _ => return None,
        };
        Some(j::Expr {
            kind,
            span: e.span,
            paren: e.paren,
        })
    }

    /// Field `f` of record `r` is named at `at`: E290 unless it is visible from here, and E264
    /// when the name came from reflection (RFC 0103 D6.2).
    pub(super) fn name_field(&mut self, r: &str, f: &str, at: Span) {
        let Some(fd) = self
            .g
            .records
            .get(r)
            .and_then(|fs| fs.iter().find(|fd| fd.name == f))
        else {
            return;
        };
        let d = declared(&self.cx.links.homes, r, self.g.std_records.contains(r));
        let own = if d.newtype { j::Vis::Pub } else { fd.vis };
        let from = written_in(
            &self.cx.links.homes,
            &self.item,
            self.g.std_fns.contains(&self.item),
        );
        if visible(field_vis(fd.vis, &d), &d.home, &from) {
            return;
        }
        let level = |v| match v {
            j::Vis::Private => "private",
            j::Vis::Pkg => "`pkg`",
            j::Vis::Pub => "`pub`",
        };
        let module = match (d.home.package.as_str(), d.home.module.as_str()) {
            ("std", m) => format!("std.{m}"),
            (_, "") => "the module that declares it".to_owned(),
            (_, m) => format!("module `{m}`"),
        };
        let msg = if d.newtype {
            format!(
                "`value` of the newtype `{r}` has the newtype's visibility, and `{r}` is {}; declare `{r}` `pkg` to share it within the package or `pub` to export it",
                level(d.vis),
            )
        } else if own > d.vis {
            format!(
                "field `{f}` of `{r}` is {}, but `{r}` is {} and a field is reachable only where its record is; declare `{r}` `pkg` to share it within the package or `pub` to export it",
                level(own),
                level(d.vis),
            )
        } else if d.home.package != from.package {
            format!(
                "field `{f}` of `{r}` is not `pub` in its package; only `pub` fields are reachable from a dependent"
            )
        } else {
            format!(
                "field `{f}` of `{r}` is private to {module}; declare it `pkg` to share it within the package or `pub` to export it"
            )
        };
        let code = if self.rewritten.contains(&at) {
            "E264"
        } else {
            "E290"
        };
        self.err(code, at, msg);
    }

    /// A literal of record `r` at `at` names every field, defaults included (RFC 0103 D1.1).
    pub(super) fn name_all_fields(&mut self, r: &str, at: Span) {
        let names: Vec<String> = self
            .g
            .records
            .get(r)
            .into_iter()
            .flatten()
            .map(|fd| fd.name.clone())
            .collect();
        let before = self.cx.diags.len();
        for f in names {
            self.name_field(r, &f, at);
            if self.cx.diags.len() > before {
                break;
            }
        }
    }
}
