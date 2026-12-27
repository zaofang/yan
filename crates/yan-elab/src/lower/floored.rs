//! `%`, `//` and `divmod` on floats (RFC 0171). They are integer operations: on a binary float
//! type each is E201 with a fix naming the floored `std.math` function (D1). Yan Agent's lenient
//! reader reads them on `float` as `math.floor_mod`, `math.floor_div` and `math.floor_divmod`, with
//! N61 (D5); `--strict` and Yan keep the error.

use super::*;

/// A binary float type: `float` or a fixed-width one.
fn is_float(t: &Ty) -> bool {
    match t {
        Ty::Float => true,
        Ty::Fixed(n) => n.starts_with('f') || n.starts_with("bf"),
        _ => false,
    }
}

/// An integer or float literal, possibly negated.
fn is_lit(e: &j::Expr) -> bool {
    match &e.kind {
        j::ExprKind::Lit(_) => true,
        j::ExprKind::Unary("-", x) => is_lit(x),
        _ => false,
    }
}

/// The floored `std.math` function for `op`.
fn floored(op: &str) -> &'static str {
    if op == "%" { "floor_mod" } else { "floor_div" }
}

impl Lower<'_, '_, '_> {
    /// `x % y` or `x // y` with float operands of one type, `None` for any other operator or
    /// operands. `a` and `b` are the written operands; for `x %= y`, `a` is the target.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn floored_op(
        &mut self,
        op: &str,
        x: &Atom,
        tx: &Ty,
        y_: &Atom,
        ty: &Ty,
        (a, b): (&j::Expr, &j::Expr),
        at: Span,
    ) -> Option<R<(Rhs, Ty)>> {
        if !matches!(op, "%" | "//") || tx != ty || !is_float(tx) {
            return None;
        }
        let f = floored(op);
        // `x op y` is at `x`; `x op= y` reaches here as `x op y` at `y` (`stmt_form`), and is
        // reported at its target, where the statement starts.
        let (form, here) = if a.span == at {
            (op.to_owned(), at)
        } else {
            (format!("{op}="), a.span)
        };
        if *tx == Ty::Float && !self.cx.strict {
            let msg = yan_diag::message("N61", &[("op", &form), ("f", f)]);
            self.lenient("N61", here, &msg);
            return Some(self.floored_call(f, vec![x.clone(), y_.clone()], at));
        }
        self.floored_refused(&form, f, tx, here);
        if *tx == Ty::Float {
            self.floored_fix(&["", &form, ""], f, a, b, here);
        }
        Some(Ok((Rhs::Atom(x.clone()), Ty::Err)))
    }

    /// `divmod(a, b)` where an operand is a float, `None` otherwise. `a` and `b` are reusable: a
    /// name or a literal (`reusable`).
    pub(super) fn floored_divmod(
        &mut self,
        a: &j::Expr,
        b: &j::Expr,
        at: Span,
    ) -> R<Option<(Rhs, Ty)>> {
        let (Some(ta), Some(tb)) = (self.reusable_ty(a), self.reusable_ty(b)) else {
            return Ok(None);
        };
        let Some(t) = [&ta, &tb].into_iter().find(|t| is_float(t)).cloned() else {
            return Ok(None);
        };
        // Operands that would not reach `%` and `//` as one float type keep their own error: an
        // integer literal takes the float type, an `int` variable only under the lenient reader.
        let strict = self.cx.strict;
        let fits = |e: &j::Expr, u: &Ty| {
            *u == t || (*u == Ty::Int && (is_lit(e) || (t == Ty::Float && !strict)))
        };
        if !fits(a, &ta) || !fits(b, &tb) {
            return Ok(None);
        }
        if t == Ty::Float && !self.cx.strict {
            let mut xs = Vec::new();
            for e in [a, b] {
                let (x, u) = self.atom(e, Some(&Ty::Float))?;
                xs.push(self.widen_atom(x, u, &Ty::Float, e.span)?.0);
            }
            let msg = yan_diag::message("N61", &[("op", "divmod"), ("f", "floor_divmod")]);
            self.lenient("N61", at, &msg);
            return self.floored_call("floor_divmod", xs, at).map(Some);
        }
        self.floored_refused("divmod", "floor_divmod", &t, at);
        if t == Ty::Float {
            self.floored_fix(&["divmod", "(", "", ",", "", ")"], "floor_divmod", a, b, at);
        }
        Ok(Some((Rhs::Atom(Atom::Lit(Literal::Unit, at)), Ty::Err)))
    }

    /// The type of a name or literal operand `reusable` returned, without lowering it.
    fn reusable_ty(&self, e: &j::Expr) -> Option<Ty> {
        match &e.kind {
            j::ExprKind::Lit(j::Lit::Float(_)) => Some(Ty::Float),
            j::ExprKind::Lit(j::Lit::Int(_)) => Some(Ty::Int),
            j::ExprKind::Unary("-", x) => self.reusable_ty(x),
            j::ExprKind::Name(_) => self.ty_of_local(e),
            _ => None,
        }
    }

    /// The E201 for `op` on the float type `t` (D1).
    fn floored_refused(&mut self, op: &str, f: &str, t: &Ty, at: Span) {
        let t = self.ty_text(t);
        let msg = yan_diag::message("E201.floored", &[("op", op), ("t", &t), ("f", f)]);
        self.err("E201", at, msg);
        if let Some(d) = self.cx.diags.pop() {
            let note = yan_diag::message("E201.floored_note", &[]);
            self.cx.diags.push(d.with_note(note));
        }
    }

    /// The fix that writes the form at `at` as the call of `f`. `shape` lists the words of the
    /// form, with `""` where an operand goes: `["", "%", ""]`, `["", "%=", ""]` for `a %= b`, or the
    /// words of `divmod(a, b)`. It is offered only when each operand is a name or a number,
    /// whose text the tree keeps, and the source line at `at` is those words and nothing between
    /// them but spaces; the span of an operator form is its first token's, so the text is read
    /// from the source.
    fn floored_fix(&mut self, shape: &[&str], f: &str, a: &j::Expr, b: &j::Expr, at: Span) -> bool {
        let token = |e: &j::Expr| match &e.kind {
            j::ExprKind::Name(n) => Some(n.clone()),
            j::ExprKind::Lit(j::Lit::Int(s) | j::Lit::Float(s)) => Some(s.clone()),
            _ => None,
        };
        let (Some(ta), Some(tb)) = (token(a), token(b)) else {
            return false;
        };
        let line = Span {
            end_line: at.line,
            end_col: u32::MAX,
            ..at
        };
        let src = self.cx.text(line);
        let mut rest = src;
        let mut operands = [ta.as_str(), tb.as_str()].into_iter();
        for (i, w) in shape.iter().enumerate() {
            let w = if w.is_empty() {
                operands.next().unwrap_or_default()
            } else {
                w
            };
            if i > 0 {
                rest = rest.trim_start();
            }
            let Some(r) = rest.strip_prefix(w) else {
                return false;
            };
            rest = r;
        }
        // The last operand ends where its token does.
        if shape.last() == Some(&"")
            && rest.starts_with(|c: char| c.is_alphanumeric() || matches!(c, '_' | '.' | '(' | '['))
        {
            return false;
        }
        let len = (src.len() - rest.len()) as u32;
        let span = Span {
            end_line: at.line,
            end_col: at.col + len,
            ..at
        };
        let call = format!("math.{f}({ta}, {tb})");
        let fixed = if shape.get(1).is_some_and(|w| w.ends_with('=')) {
            format!("{ta} = {call}")
        } else {
            call
        };
        let title = yan_diag::message("E201.floored_fix", &[("f", f)]);
        self.cx.fix(Applicability::Auto, &title, span, &fixed);
        true
    }

    /// `std.math.f(xs..., round)` with the default rounding.
    fn floored_call(&mut self, f: &str, xs: Vec<Atom>, at: Span) -> R<(Rhs, Ty)> {
        let path = format!("std.math.{f}");
        let p = crate::stdlib::decl(&path)
            .and_then(|d| d.plain(&self.g.std_shadow))
            .expect("std.math declares the floored functions");
        let (_, round) = p.names[2];
        let (r, _) = self.atom(round.expect("a default rounding"), Some(&p.params[2].1))?;
        let mut args: Vec<_> = xs.into_iter().map(let_arg).collect();
        args.push(let_arg(r));
        let rt = if f == "floor_divmod" {
            Ty::Tuple(vec![Ty::Float, Ty::Float])
        } else {
            Ty::Float
        };
        Ok((Rhs::Call(call(&path, vec![], args, at)), rt))
    }
}
