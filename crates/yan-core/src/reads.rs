//! The names a statement reads.

use crate::ast::*;

/// Calls `f` with each name `s` reads, its nested blocks and closures included. A name `s`
/// binds or assigns whole is not a read.
pub fn names<'a>(s: &'a Stmt, f: &mut dyn FnMut(&'a Name)) {
    fn atom<'a>(a: &'a Atom, f: &mut dyn FnMut(&'a Name)) {
        if let Atom::Name(n, _) = a {
            f(n);
        }
    }
    fn place<'a>(p: &'a Place, f: &mut dyn FnMut(&'a Name)) {
        f(&p.root);
        for j in &p.projs {
            if let Proj::Index(a) = j {
                atom(a, f);
            }
        }
    }
    fn call<'a>(c: &'a Call, f: &mut dyn FnMut(&'a Name)) {
        if let [n] = c.path.as_slice() {
            f(n);
        }
        for a in &c.args {
            match a {
                Arg::Value(_, a, _) => atom(a, f),
                Arg::Place(p, _) => place(p, f),
                Arg::Cap(n, _) => f(n),
            }
        }
    }
    fn expr<'a>(e: &'a Expr, f: &mut dyn FnMut(&'a Name)) {
        match e {
            Expr::Atom(a) => atom(a, f),
            Expr::Call(c) => call(c, f),
        }
    }
    fn ctor<'a>(c: &'a Ctor, f: &mut dyn FnMut(&'a Name)) {
        match c {
            Ctor::Named { fields, .. } => fields.iter().for_each(|(_, a)| atom(a, f)),
            Ctor::Tuple(xs) => xs.iter().for_each(|a| atom(a, f)),
        }
    }
    match &s.kind {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            if let StmtKind::Assign { place: p, .. } = &s.kind
                && !p.projs.is_empty()
            {
                place(p, f);
            }
            match rhs {
                Rhs::Atom(a) => atom(a, f),
                Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => call(c, f),
                Rhs::Rest { root, .. } => f(root),
                Rhs::Ctor(c) => ctor(c, f),
                Rhs::Proj(p)
                | Rhs::Copy(p)
                | Rhs::Move(p)
                | Rhs::Dyn { place: p, .. }
                | Rhs::Widen { place: p, .. } => place(p, f),
                Rhs::Closure(c) => {
                    c.captures.iter().for_each(|(_, n, _)| f(n));
                    c.body.stmts.iter().for_each(|s| names(s, f));
                }
            }
        }
        StmtKind::If { cond: a, .. }
        | StmtKind::ComptimeIf { cond: a, .. }
        | StmtKind::Match { scrutinee: a, .. }
        | StmtKind::Break { value: Some(a), .. }
        | StmtKind::Ret(a)
        | StmtKind::Fail(a)
        | StmtKind::Yield(a)
        | StmtKind::With { handler: a, .. }
        | StmtKind::Deadline { at: a, .. }
        | StmtKind::ComptimeFor { iter: a, .. } => atom(a, f),
        StmtKind::Loop {
            invariants,
            decreases,
            ..
        } => invariants.iter().chain(decreases).for_each(|e| expr(e, f)),
        StmtKind::Jump { args, .. } => args.iter().for_each(|a| atom(a, f)),
        StmtKind::Become(c) => call(c, f),
        StmtKind::Assert(e) => expr(e, f),
        StmtKind::Drop(n) => f(n),
        StmtKind::Reuse { ctor: c, .. } => ctor(c, f),
        StmtKind::Asm { operands, .. } => operands.iter().for_each(|o| {
            if let AsmOperand::Reg { value, .. } = o {
                atom(value, f);
            }
        }),
        StmtKind::Break { value: None, .. }
        | StmtKind::Continue { .. }
        | StmtKind::Jp { .. }
        | StmtKind::Par { .. }
        | StmtKind::Unreachable
        | StmtKind::Unsafe(_) => {}
    }
    crate::bindings::children(s)
        .into_iter()
        .for_each(|b| b.stmts.iter().for_each(|s| names(s, f)));
}
