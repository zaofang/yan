//! Every refined type of a module replaced by its base. The checks of a value that enters one are
//! statements by then, so nothing after this pass meets a refinement.

use super::*;

pub(super) fn module(m: &mut Module) {
    for it in &mut m.items {
        match &mut it.kind {
            ItemKind::Fn(f) => fn_def(f),
            ItemKind::Inst(i) => {
                targs(&mut i.args);
                fn_def(&mut i.def);
            }
            ItemKind::Impl(i) => {
                targs(&mut i.trait_.args);
                ty(&mut i.for_ty);
                i.assoc.iter_mut().for_each(|(_, t)| ty(t));
                i.fns.iter_mut().for_each(fn_def);
            }
            ItemKind::Trait(t) => {
                let derived = t.derived.iter_mut().flatten();
                t.sigs.iter_mut().chain(derived).for_each(fn_def);
            }
            ItemKind::Record(r) => fields(&mut r.fields),
            ItemKind::Sum(s) => {
                let of = s.variants.iter_mut().filter_map(|v| v.fields.as_mut());
                of.for_each(|fs| fields(fs));
            }
            ItemKind::Newtype(n) => {
                n.pred = None;
                ty(&mut n.ty);
            }
            ItemKind::Const(c) => ty(&mut c.ty),
            ItemKind::Lazy(l) => ty(&mut l.ty),
            ItemKind::Test(t) => block(&mut t.body),
            _ => {}
        }
    }
}

fn fields(fs: &mut [Field]) {
    fs.iter_mut().for_each(|f| ty(&mut f.ty));
}

fn fn_def(f: &mut FnDef) {
    params(&mut f.params);
    ty(&mut f.ret);
    f.fail.iter_mut().for_each(ty);
    for c in &mut f.contracts {
        match c {
            Contract::Requires(e) | Contract::Ensures(e) | Contract::Example(e, _) => expr(e),
            Contract::Decreases(es) => es.iter_mut().for_each(expr),
            Contract::Cost { steps, alloc } => steps.iter_mut().chain(alloc).for_each(expr),
        }
    }
    f.body.iter_mut().for_each(block);
}

fn params(ps: &mut [Param]) {
    for p in ps {
        if let Param::Value { ty: t, .. } = p {
            ty(t);
        }
    }
}

fn targs(args: &mut [TArg]) {
    for a in args {
        if let TArg::Type(t) = a {
            ty(t);
        }
    }
}

fn ty(t: &mut Type) {
    while let Type::Refined { ty, .. } = t {
        *t = std::mem::replace(&mut **ty, Type::Tuple(Vec::new()));
    }
    match t {
        Type::Named(n) | Type::Dyn(n) => targs(&mut n.args),
        Type::Tuple(ts) | Type::Union(ts) => ts.iter_mut().for_each(ty),
        Type::Fn(f) => {
            f.params.iter_mut().for_each(|(_, t)| ty(t));
            ty(&mut f.ret);
            f.fail.iter_mut().for_each(|t| ty(t));
        }
        Type::Refined { .. } => unreachable!("replaced above"),
    }
}

fn expr(e: &mut Expr) {
    if let Expr::Call(c) = e {
        call(c);
    }
}

fn rhs(r: &mut Rhs) {
    match r {
        Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => call(c),
        Rhs::Ctor(c) => ctor(c),
        Rhs::Closure(c) => {
            params(&mut c.params);
            ty(&mut c.ret);
            c.fail.iter_mut().for_each(ty);
            block(&mut c.body);
        }
        _ => r.place_mut().into_iter().for_each(place),
    }
}

fn call(c: &mut Call) {
    targs(&mut c.targs);
    for a in &mut c.args {
        if let Arg::Place(p, _) = a {
            place(p);
        }
    }
}

fn place(p: &mut Place) {
    p.types_mut().for_each(ty);
}

fn ctor(c: &mut Ctor) {
    if let Ctor::Named { targs: args, .. } = c {
        targs(args);
    }
}

fn block(b: &mut Block) {
    for s in &mut b.stmts {
        match &mut s.kind {
            StmtKind::Let { ty: t, rhs: r, .. } => {
                ty(t);
                rhs(r);
            }
            StmtKind::Assign {
                place: p, rhs: r, ..
            } => {
                place(p);
                rhs(r);
            }
            StmtKind::Rhs(r) => rhs(r),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).for_each(block);
            }
            StmtKind::Match { arms, .. } => arms.iter_mut().for_each(|(_, b)| block(b)),
            StmtKind::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.iter_mut().chain(decreases).for_each(expr);
                block(body);
            }
            StmtKind::Jp {
                params: ps, body, ..
            } => {
                params(ps);
                block(body);
            }
            StmtKind::ComptimeFor { ty: t, body, .. } => {
                ty(t);
                block(body);
            }
            StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => block(body),
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(block),
            StmtKind::Become(c) => targs(&mut c.targs),
            StmtKind::Assert(e) => expr(e),
            StmtKind::Reuse { ctor: c, .. } => ctor(c),
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::Jump { .. }
            | StmtKind::Ret(_)
            | StmtKind::Fail(_)
            | StmtKind::Yield(_)
            | StmtKind::Unreachable
            | StmtKind::Asm { .. }
            | StmtKind::Drop(_) => {}
        }
    }
}
