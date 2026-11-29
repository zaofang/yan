//! Field visibility (RFC 0103 D1): a field is named only where the item rule of R1069 lets it be,
//! capped by its record's visibility. Every naming form asks here, and here asks the one predicate.

use yan_diag::Span;
use yan_hir as j;

use super::Lower;
use crate::package::{Declared, Home, visible};

impl Lower<'_, '_, '_> {
    /// The module the function being lowered was written in.
    fn access_module(&self) -> Home {
        if let Some(d) = self.g.homes.get(&self.item) {
            return d.home.clone();
        }
        if self.g.std_fns.contains(&self.item) {
            let d = crate::stdlib::decl(&self.item)
                .or_else(|| crate::stdlib::decl(&format!("std.prelude.{}", self.item)));
            if let Some(d) = d {
                return Home {
                    package: "std".into(),
                    module: d.module.to_owned(),
                };
            }
        }
        Home::default()
    }

    /// Where record `r` is declared, and its own visibility. A record no source declares (a
    /// reified or generated one) belongs to the module being elaborated.
    fn declared(&self, r: &str) -> Declared {
        if let Some(d) = self.g.homes.get(r) {
            return d.clone();
        }
        match crate::stdlib::class_module(r) {
            Some(module) if self.g.std_records.contains(r) => Declared {
                home: Home {
                    package: "std".into(),
                    module: module.to_owned(),
                },
                vis: j::Vis::Pub,
                newtype: false,
            },
            _ => Declared {
                vis: j::Vis::Pub,
                ..Declared::default()
            },
        }
    }

    /// Field `f` of record `r` is named at `at`: E290 unless it is visible from here.
    pub(super) fn name_field(&mut self, r: &str, f: &str, at: Span) {
        let Some(fd) = self
            .g
            .records
            .get(r)
            .and_then(|fs| fs.iter().find(|fd| fd.name == f))
        else {
            return;
        };
        let d = self.declared(r);
        let own = if d.newtype { j::Vis::Pub } else { fd.vis };
        let vis = own.min(d.vis);
        let from = self.access_module();
        if visible(vis, &d.home, &from) {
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
        self.err("E290", at, msg);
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
