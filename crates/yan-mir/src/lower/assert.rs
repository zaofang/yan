//! `assert` in native code (8.3, R885): a false bool panics with kind `assert`, the message of
//! `yan_rt::panic_text::assert` (the statement's line, and when the bool was bound by a comparison
//! both sides as `repr` shows them inside a container) and the operand fields of R796 and R883.
//! The sides are shown on the panic path only, as the interpreter shows them.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// `assert e` at source line `line`.
    pub(super) fn assert_stmt(&mut self, e: &y::Expr, line: u32) -> R<()> {
        let sides = match e {
            y::Expr::Atom(y::Atom::Name(n, _)) => self.cmps.get(n).cloned(),
            _ => None,
        };
        let t = self.expr(e)?;
        let mut fields = Vec::new();
        for (name, a) in [("left", 0), ("right", 1)]
            .into_iter()
            .filter_map(|(n, i)| sides.as_ref().map(|s| (n, s[i].clone())))
        {
            if let Some(v) = self.scalar_field(&a) {
                fields.push((name.to_owned(), v));
            }
        }
        let mut seen = Vec::new();
        for a in sides.iter().flatten() {
            if let y::Atom::Name(n, _) = a
                && !seen.contains(n)
            {
                seen.push(n.clone());
                if let Some(v) = self.scalar_field(a) {
                    fields.push((n.clone(), v));
                }
            }
        }
        let fields = fields.into_iter().map(|(n, v)| (self.lit(&n), v)).collect();
        let (ok, bad) = self.branch(t);
        self.cur = bad;
        let msg = match &sides {
            Some([l, r]) => {
                let (l, r) = (self.shown_side(l, r)?, self.shown_side(r, l)?);
                self.rt(
                    RtFn::AssertText,
                    Ty::Ptr,
                    vec![Operand::Int(i128::from(line)), l, r],
                )
            }
            None => self.lit(&yan_rt::panic_text::assert(line, None)),
        };
        self.finish(Term::PanicFields {
            kind: "assert",
            fields,
            msg: Some(msg),
        });
        self.cur = ok;
        Ok(())
    }

    /// Side `a` of a comparison as `repr` shows it inside a container, a fresh `Str`. A name
    /// that is no local (a fieldless variant) takes its type from the other side, `other`.
    fn shown_side(&mut self, a: &y::Atom, other: &y::Atom) -> R<Operand> {
        let (v, s) = match a {
            y::Atom::Name(n, _) if !self.names.contains_key(n) => {
                let (_, s) = self.atom_any(other)?;
                (self.atom(a, &s)?, s)
            }
            _ => self.atom_any(a)?,
        };
        self.show(&v, &s, true)
    }

    /// A drop of `n` ends what an `assert` can show of the comparisons that read it, as in the
    /// interpreter: the sides would name a dropped value.
    pub(super) fn forget_sides(&mut self, n: &str) {
        self.cmps.retain(|_, sides| {
            !sides
                .iter()
                .any(|a| matches!(a, y::Atom::Name(m, _) if m == n))
        });
    }
}
