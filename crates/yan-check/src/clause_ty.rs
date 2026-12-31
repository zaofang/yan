//! What a contract's clause or an `assert` names, and its type (8.4, R1609, #4300). A clause's
//! call is checked as a body's call is; the value of a `requires`, an `ensures` and an `invariant`
//! is a `bool`, a `cost` bound is an integer, and a clause has nowhere to hand a failure (E315).

use yan_core::ast::*;
use yan_diag::Span;

use crate::{Cx, How, Kind, type_text, value_text};

/// What a clause's value is.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Want {
    Bool,
    Integer,
    /// A `decreases` measure, which is checked at run time only where it is an integer (RFC 0195
    /// D3), or the call of an `example` that panics.
    Any,
}

impl Cx<'_, '_> {
    /// Checks the clause `e` of the function `self.def` in the scope it reads (R1609): the
    /// function's parameters, and in an `ensures` the result `out` and the entry value `old_p` of
    /// each parameter it names. The scope is a new one, so nothing the clause does reaches the
    /// body.
    pub(crate) fn clause_ty(&mut self, c: &Contract, e: &Expr) {
        let mut cx = Cx::new(
            self.g,
            self.file,
            self.src,
            self.item.clone(),
            self.def,
            false,
        );
        cx.outer = self.outer;
        cx.key.clone_from(&self.key);
        let want = match c {
            Contract::Requires(_) | Contract::Example(_, None) => Want::Bool,
            Contract::Ensures(_) => {
                cx.bind_exit_values(e);
                Want::Bool
            }
            Contract::Cost { .. } => Want::Integer,
            Contract::Decreases(_) | Contract::Example(_, Some(_)) => Want::Any,
        };
        cx.clause_value(e, want);
        self.diags.append(&mut cx.diags);
        self.generic_calls.append(&mut cx.generic_calls);
        self.bound_calls.extend(cx.bound_calls);
        self.dispatches.append(&mut cx.dispatches);
    }

    /// Binds `out` and each `old_p` that `e` reads and no parameter hides.
    fn bind_exit_values(&mut self, e: &Expr) {
        for (n, sp) in crate::contracts::reads(e) {
            if self.env.contains_key(n) {
                continue;
            }
            let ty = match n.strip_prefix("old_") {
                None if n == "out" => Some(self.def.ret.clone()),
                Some(p) => self
                    .env
                    .get(p)
                    .filter(|b| matches!(b.kind, Kind::Param(_)))
                    .and_then(|b| b.ty.clone()),
                None => None,
            };
            if ty.is_some() {
                self.bind(n, ty, Kind::Let, sp, false);
            }
        }
    }

    /// Checks the clause or `assert` condition `e` in the current scope: its call as a body's
    /// (E200, E201, E202, E301), a failure it would raise (E315) and its value's type against
    /// `want` (E201).
    pub(crate) fn clause_value(&mut self, e: &Expr, want: Want) {
        let (got, at) = match e {
            Expr::Atom(a) => (self.atom(a, How::Read), a.span()),
            Expr::Call(c) => {
                let before = self.diags.len();
                let (got, callee) = self.call(c);
                if self.diags.len() > before {
                    return;
                }
                let local = match c.path.as_slice() {
                    [n] => match self.env.get(n).and_then(|b| b.ty.as_ref()) {
                        Some(Type::Fn(ft)) => ft.fail.as_deref(),
                        _ => None,
                    },
                    _ => None,
                };
                let fails = (callee.as_deref().and_then(|f| f.fail.as_ref())).or(local);
                if fails.is_some_and(|t| type_text(t) != "Never") {
                    let msg = yan_diag::message("E315.contract", &[]);
                    self.err("E315", c.span, msg);
                    return;
                }
                (got, c.span)
            }
        };
        self.clause_result(got, want, at);
    }

    fn clause_result(&mut self, got: Option<String>, want: Want, at: Span) {
        let Some(got) = got else { return };
        let scalar = |g: &str| {
            let mut t = yan_core::parse_type(g).ok()?;
            while let Type::Refined { ty, .. } = t {
                t = *ty;
            }
            Some(value_text(&t))
        };
        let bool_ = self.built_in("bool");
        let (fits, want) = match want {
            Want::Any => return,
            Want::Bool => (scalar(&got).is_none_or(|t| t == bool_), bool_.as_str()),
            Want::Integer => (
                crate::own_name::int_lit(&got).is_some()
                    || scalar(&got).is_none_or(|t| yan_std::intrinsics::is_int(&t)),
                "i64",
            ),
        };
        if !fits && got != "Never" {
            let msg = yan_diag::message("E201.contract_value", &[("want", want), ("got", &got)]);
            self.err("E201", at, msg);
        }
    }
}
