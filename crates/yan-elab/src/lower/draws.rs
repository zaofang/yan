//! What draws the arguments of a property test (RFC 0131): `gen.choice`, and the functions
//! [`crate::test_draws`] adds.

use super::*;

impl Lower<'_, '_, '_> {
    /// Whether the function being lowered is std's own.
    pub(super) fn in_std(&self) -> bool {
        let home = self.cx.links.body_home(&self.item, self.cx.std);
        home.package == "std"
    }

    /// `gen.choice(kind, bound)`, which only `std.gen` calls: a number from 0 to `bound` read
    /// from the case's choice sequence, as [`yan_core::arbitrary::kind`] says.
    pub(super) fn gen_choice(&mut self, args: &[j::Arg], at: Span) -> R<(Rhs, Ty, Option<Ty>)> {
        let u64 = Ty::Fixed("u64");
        let xs = self
            .positional(args, 2, "choice", at)?
            .expect("std's own call");
        let mut out = Vec::new();
        for x in xs {
            out.push(let_arg(self.atom(x, Some(&u64))?.0));
        }
        let c = call(yan_core::arbitrary::CHOICE, vec![], out, at);
        Ok((Rhs::Call(c), u64, None))
    }

    /// The body of a function `test_draws::add` made, where the default it returns is a `Gen`:
    /// `return gen.drawn(default)`.
    pub(super) fn draw_body(&mut self, f: &j::FuncDef) -> Option<Vec<j::Stmt>> {
        let [j::Stmt { kind, span }] = f.body.as_ref()?.stmts.as_slice() else {
            return None;
        };
        let (j::StmtKind::Return(Some(e)), true) = (kind, yan_core::arbitrary::is_draw(&f.name))
        else {
            return None;
        };
        if !matches!(self.probe(e)?, Ty::Inst(n, _) if n == "Gen") {
            return None;
        }
        let expr = |kind| j::Expr {
            kind,
            span: e.span,
            paren: false,
        };
        let of = expr(j::ExprKind::Attr(
            Box::new(expr(j::ExprKind::Name("gen".into()))),
            "drawn".into(),
            e.span,
        ));
        let arg = j::Arg {
            name: None,
            kind: j::ArgKind::Expr(e.clone()),
            span: e.span,
        };
        Some(vec![j::Stmt {
            kind: j::StmtKind::Return(Some(expr(j::ExprKind::Call(Box::new(of), vec![arg])))),
            span: *span,
        }])
    }
}
