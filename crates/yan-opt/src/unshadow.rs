//! On the native path, a binder that hides a local still in scope gets a fresh name before drop
//! elaboration: an inner `let`, a second `let` of one name in a block, a `match` arm binder, or a
//! join point, closure or `comptime for` parameter. Drop elaboration, the post-optimization check
//! and native lowering key ownership by name, so each then sees one binding per name (#3653). The
//! interpreter scopes names itself (R962) and keeps the source names its debugger shows. The
//! hashed text names locals by binding order (R519), so a module's hash does not change.

use std::collections::HashSet;

use yan_core::ast::*;

use crate::generated::Names;

pub(crate) fn module(m: &Module) -> Module {
    let copy = yan_check::own::ctors(&m.items);
    let mut u = Unshadow {
        names: Names::new(m),
        units: copy.units(),
    };
    let mut out = m.clone();
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => u.fn_def(f),
            ItemKind::Impl(i) => i.fns.iter_mut().for_each(|f| u.fn_def(f)),
            ItemKind::Test(t) => u.block(&mut t.body, &HashSet::new()),
            _ => {}
        }
    }
    out
}

struct Unshadow<'a> {
    names: Names,
    units: &'a HashSet<Name>,
}

impl Unshadow<'_> {
    fn fn_def(&mut self, f: &mut FnDef) {
        let vis: HashSet<Name> = f.params.iter().map(|p| param_name(p).clone()).collect();
        if let Some(b) = &mut f.body {
            self.block(b, &vis);
        }
    }

    fn fresh(&mut self, x: &Name) -> Name {
        self.names.fresh(&format!("{x}_"), 1)
    }

    fn block(&mut self, b: &mut Block, outer: &HashSet<Name>) {
        let mut vis = outer.clone();
        for i in 0..b.stmts.len() {
            self.nested(&mut b.stmts[i].kind, &vis);
            let StmtKind::Let { pat, .. } = &mut b.stmts[i].kind else {
                continue;
            };
            let mut bound = Vec::new();
            binders(pat, true, self.units, &mut bound);
            for x in bound {
                if vis.contains(&x) {
                    let y = self.fresh(&x);
                    if let StmtKind::Let { pat, .. } = &mut b.stmts[i].kind {
                        pat_rename(pat, &x, &y);
                    }
                    for s in &mut b.stmts[i + 1..] {
                        stmt(&mut s.kind, &x, &y);
                    }
                    vis.insert(y);
                } else {
                    vis.insert(x);
                }
            }
        }
    }

    /// A scope that binds `bound` over `body`, which `rename` renames in what declares them.
    fn scope(
        &mut self,
        bound: Vec<Name>,
        body: &mut Block,
        vis: &HashSet<Name>,
        rename: &mut dyn FnMut(&Name, &Name),
    ) {
        let mut inner = vis.clone();
        for x in bound {
            if inner.contains(&x) {
                let y = self.fresh(&x);
                rename(&x, &y);
                block(body, &x, &y);
                inner.insert(y);
            } else {
                inner.insert(x);
            }
        }
        self.block(body, &inner);
    }

    fn nested(&mut self, k: &mut StmtKind, vis: &HashSet<Name>) {
        match k {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                if let Rhs::Closure(c) = rhs {
                    let bound = c.params.iter().map(|p| param_name(p).clone()).collect();
                    let params = &mut c.params;
                    self.scope(bound, &mut c.body, vis, &mut |x, y| {
                        params_rename(params, x, y)
                    });
                }
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.block(then, vis);
                if let Some(e) = els {
                    self.block(e, vis);
                }
            }
            StmtKind::Match { arms, .. } => {
                for (p, b) in arms {
                    let mut bound = Vec::new();
                    binders(p, false, self.units, &mut bound);
                    self.scope(bound, b, vis, &mut |x, y| pat_rename(p, x, y));
                }
            }
            StmtKind::Jp { params, body, .. } => {
                let bound = params.iter().map(|p| param_name(p).clone()).collect();
                self.scope(bound, body, vis, &mut |x, y| params_rename(params, x, y));
            }
            StmtKind::ComptimeFor { name, body, .. } => {
                let bound = vec![name.clone()];
                self.scope(bound, body, vis, &mut |_, y| *name = y.clone());
            }
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => self.block(body, vis),
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| self.block(b, vis)),
            _ => {}
        }
    }
}

fn param_name(p: &Param) -> &Name {
    match p {
        Param::Value { name, .. } | Param::Cap { name, .. } => name,
    }
}

/// The names `p` binds; at a `match` arm (`whole` false) a bare name of a variant without fields
/// tests for it instead (`bindings::Site`).
fn binders(p: &Pat, whole: bool, units: &HashSet<Name>, out: &mut Vec<Name>) {
    match p {
        Pat::Bind(x) if (whole || !units.contains(x)) && !out.contains(x) => out.push(x.clone()),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().for_each(|(_, p)| binders(p, false, units, out)),
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| binders(p, false, units, out)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| binders(p, false, units, out));
            if let Some(Some(x)) = rest
                && !out.contains(x)
            {
                out.push(x.clone());
            }
        }
        _ => {}
    }
}

fn name(n: &mut Name, x: &Name, y: &Name) {
    if n == x {
        *n = y.clone();
    }
}

fn pat_rename(p: &mut Pat, x: &Name, y: &Name) {
    match p {
        Pat::Bind(n) => name(n, x, y),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter_mut().for_each(|(_, p)| pat_rename(p, x, y)),
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter_mut().for_each(|p| pat_rename(p, x, y)),
        Pat::Slice { elems, rest } => {
            elems.iter_mut().for_each(|p| pat_rename(p, x, y));
            if let Some(Some(n)) = rest {
                name(n, x, y);
            }
        }
        _ => {}
    }
}

fn params_rename(ps: &mut [Param], x: &Name, y: &Name) {
    for p in ps {
        if let Param::Value { name: n, .. } = p {
            name(n, x, y);
        }
    }
}

fn atom(a: &mut Atom, x: &Name, y: &Name) {
    if let Atom::Name(n, _) = a {
        name(n, x, y);
    }
}

fn place(p: &mut Place, x: &Name, y: &Name) {
    name(&mut p.root, x, y);
    for pr in &mut p.projs {
        if let Proj::Index(a) = pr {
            atom(a, x, y);
        }
    }
}

fn call(c: &mut Call, x: &Name, y: &Name) {
    for a in &mut c.args {
        if let Arg::Value(_, a, _) = a {
            atom(a, x, y);
        }
    }
}

fn ctor(c: &mut Ctor, x: &Name, y: &Name) {
    match c {
        Ctor::Named { fields, .. } => fields.iter_mut().for_each(|(_, a)| atom(a, x, y)),
        Ctor::Tuple(xs) => xs.iter_mut().for_each(|a| atom(a, x, y)),
    }
}

fn expr(e: &mut Expr, x: &Name, y: &Name) {
    match e {
        Expr::Atom(a) => atom(a, x, y),
        Expr::Call(c) => call(c, x, y),
    }
}

fn rhs(r: &mut Rhs, x: &Name, y: &Name) {
    match r {
        Rhs::Atom(a) => atom(a, x, y),
        Rhs::Call(c) | Rhs::Try(c) => call(c, x, y),
        Rhs::Propagate { call: c, drops, .. } => {
            call(c, x, y);
            drops.iter_mut().for_each(|n| name(n, x, y));
        }
        Rhs::Rest { root, .. } => name(root, x, y),
        Rhs::Ctor(c) => ctor(c, x, y),
        Rhs::Proj(p)
        | Rhs::Copy(p)
        | Rhs::Move(p)
        | Rhs::Dyn { place: p, .. }
        | Rhs::Widen { place: p, .. } => place(p, x, y),
        Rhs::Closure(c) => {
            c.captures.iter_mut().for_each(|(_, n, _)| name(n, x, y));
            params_rename(&mut c.params, x, y);
            block(&mut c.body, x, y);
        }
    }
}

fn block(b: &mut Block, x: &Name, y: &Name) {
    b.stmts.iter_mut().for_each(|s| stmt(&mut s.kind, x, y));
}

/// Renames every local `x` in `k`, binders included: the caller renames from where the binding
/// `x` hides another to the end of its scope.
fn stmt(k: &mut StmtKind, x: &Name, y: &Name) {
    match k {
        StmtKind::Let { pat, rhs: r, .. } => {
            pat_rename(pat, x, y);
            rhs(r, x, y);
        }
        StmtKind::Assign {
            place: p, rhs: r, ..
        } => {
            place(p, x, y);
            rhs(r, x, y);
        }
        StmtKind::Rhs(r) => rhs(r, x, y),
        StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
            atom(cond, x, y);
            block(then, x, y);
            if let Some(e) = els {
                block(e, x, y);
            }
        }
        StmtKind::Match { scrutinee, arms } => {
            atom(scrutinee, x, y);
            for (p, b) in arms {
                pat_rename(p, x, y);
                block(b, x, y);
            }
        }
        StmtKind::Loop {
            invariants,
            decreases,
            body,
            ..
        } => {
            invariants.iter_mut().for_each(|e| expr(e, x, y));
            decreases.iter_mut().for_each(|e| expr(e, x, y));
            block(body, x, y);
        }
        StmtKind::Break { value: Some(a), .. }
        | StmtKind::Ret(a)
        | StmtKind::Fail(a)
        | StmtKind::Yield(a) => atom(a, x, y),
        StmtKind::Jp { params, body, .. } => {
            params_rename(params, x, y);
            block(body, x, y);
        }
        StmtKind::Jump { args, .. } => args.iter_mut().for_each(|a| atom(a, x, y)),
        StmtKind::Become(c) => call(c, x, y),
        StmtKind::With { handler, body, .. } => {
            atom(handler, x, y);
            block(body, x, y);
        }
        StmtKind::Deadline { at, body, .. } => {
            atom(at, x, y);
            block(body, x, y);
        }
        StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| block(b, x, y)),
        StmtKind::ComptimeFor {
            name: n,
            iter,
            body,
            ..
        } => {
            name(n, x, y);
            atom(iter, x, y);
            block(body, x, y);
        }
        StmtKind::Assert(e) => expr(e, x, y),
        StmtKind::Unsafe(b) => block(b, x, y),
        StmtKind::Asm { operands, .. } => {
            for o in operands {
                if let AsmOperand::Reg { value, .. } = o {
                    atom(value, x, y);
                }
            }
        }
        StmtKind::Drop(n) => name(n, x, y),
        StmtKind::Reuse { name: n, ctor: c } => {
            name(n, x, y);
            ctor(c, x, y);
        }
        StmtKind::Break { value: None, .. } | StmtKind::Continue { .. } | StmtKind::Unreachable => {
        }
    }
}
