//! Reading a top-level `Lazy` (RFC 0139 D2, D3): `name.force()` calls the Yan Core `lazy` item,
//! `name()`, whose result is a `let` view of the value valid for the whole run, and copies the
//! value out of it, as `force()` of a local `Lazy` returns one. Any other use of the name is
//! not supported yet (E017).

use super::*;

impl Lower<'_, '_, '_> {
    /// The type of the top-level `Lazy` that `n` names, when no local hides it.
    fn top_level_lazy(&self, n: &str) -> Option<Ty> {
        if self.locals.contains_key(n) {
            return None;
        }
        match self.g.consts.get(n) {
            Some(Ty::Coll("Lazy", ts)) => Some(ts[0].clone()),
            _ => None,
        }
    }

    /// `name.force()` of a top-level `Lazy`: the view the item's call gives, copied.
    pub(super) fn lazy_force(
        &mut self,
        b: &j::Expr,
        m: &str,
        args: &[j::Arg],
        at: Span,
    ) -> R<Option<(Rhs, Ty, Option<Ty>)>> {
        let j::ExprKind::Name(n) = &b.kind else {
            return Ok(None);
        };
        let Some(t) = self.top_level_lazy(n) else {
            return Ok(None);
        };
        if m != "force" || !args.is_empty() {
            return unsupported(format!(
                "`{n}.{m}(...)` of a top-level `Lazy`, which is read by `force()` alone (#2326)"
            ));
        }
        let view = Ty::View(Box::new(t.clone()));
        let v = self.tmp(&view, Rhs::Call(call(n, Vec::new(), Vec::new(), at)), at);
        let Atom::Name(v, _) = v else {
            unreachable!("a call is bound to a fresh name")
        };
        let p = Place {
            root: v,
            root_span: at,
            projs: Vec::new(),
        };
        Ok(Some((Rhs::Copy(p), t, None)))
    }

    /// A top-level `Lazy` used as a value: E017, since only `force()` reads one.
    pub(super) fn lazy_as_value(&self, n: &str) -> R<()> {
        if self.top_level_lazy(n).is_some() {
            return unsupported(format!(
                "the top-level `Lazy` `{n}` as a value; read it with `{n}.force()` (#2326)"
            ));
        }
        Ok(())
    }
}
