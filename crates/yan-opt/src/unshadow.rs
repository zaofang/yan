//! On the native path, a binder that hides a local still in scope gets a fresh name before drop
//! elaboration: an inner `let`, a second `let` of one name in a block, a `match` arm binder, or a
//! join point, closure or `comptime for` parameter. Drop elaboration, the post-optimization check
//! and native lowering key ownership by name, so each then sees one binding per name (#3653). The
//! interpreter scopes names itself (R962) and keeps the source names its debugger shows. The
//! hashed text names locals by binding order (R519), so a module's hash does not change.

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;

use crate::generated::Names;

pub(crate) fn module(m: &Module) -> Module {
    let copy = yan_check::own::ctors(&m.items);
    let mut u = Unshadow {
        m,
        names: Names::new(m),
        variants: copy.variants(),
        branch_jps: HashSet::new(),
        hoisted: Vec::new(),
    };
    let mut out = m.clone();
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => u.fn_def(f),
            ItemKind::Impl(i) => i.fns.iter_mut().for_each(|f| u.fn_def(f)),
            ItemKind::Test(t) => {
                u.block(&mut t.body, &HashSet::new());
            }
            _ => {}
        }
    }
    out
}

struct Unshadow<'a> {
    m: &'a Module,
    names: Names,
    /// The variants, which a bare name in a pattern tests for (`own::Ctors::variants`).
    variants: &'a HashSet<Name>,
    /// The join points that are part of a `par` branch (`bindings::branch_jps`): what their
    /// bodies bind is owned to the end of the enclosing block, so a later binder of one of
    /// those names hides it, as drop elaboration keys by name.
    branch_jps: HashSet<*const Stmt>,
    /// The names the join point walked last binds, its parameters and the top of its body,
    /// renamed.
    hoisted: Vec<Name>,
}

impl Unshadow<'_> {
    fn fn_def(&mut self, f: &mut FnDef) {
        let vis: HashSet<Name> = f.params.iter().map(|p| param_name(p).clone()).collect();
        if let Some(b) = &mut f.body {
            self.block(b, &vis);
        }
    }

    /// Renames the binders of `b` that hide a name of `outer`, and returns the names visible at
    /// its end with the renames made at its top level, in order, for a `par` that exports them.
    fn block(&mut self, b: &mut Block, outer: &HashSet<Name>) -> (HashSet<Name>, Vec<Ren>) {
        let mut vis = outer.clone();
        let mut made = Vec::new();
        for i in 0..b.stmts.len() {
            let mut bound = Vec::new();
            let branch = self.branch_jps.contains(&std::ptr::from_ref(&b.stmts[i]));
            let mut renames = self.nested(&mut b.stmts[i].kind, &vis, &mut bound);
            if branch {
                vis.extend(std::mem::take(&mut self.hoisted));
            }
            if let StmtKind::Let { pat, .. } = &b.stmts[i].kind {
                binders(pat, true, self.variants, &mut bound);
            }
            for x in bound {
                if !vis.contains(&x) {
                    vis.insert(x);
                    continue;
                }
                let r = self.ren(&x);
                if let StmtKind::Let { pat, .. } = &mut b.stmts[i].kind {
                    r.pat(pat, true);
                }
                vis.insert(r.y.clone());
                renames.push(r);
            }
            for r in &renames {
                b.stmts[i + 1..]
                    .iter_mut()
                    .for_each(|s| r.stmt(&mut s.kind));
            }
            made.extend(renames);
        }
        (vis, made)
    }

    fn ren(&mut self, x: &Name) -> Ren {
        Ren {
            y: self.names.fresh(&format!("{x}_"), 1),
            variant: self.variants.contains(x),
            x: x.clone(),
        }
    }

    /// A scope that binds `bound` over `body`, which `rename` renames in what declares them.
    /// Returns the names it binds, `bound` and those at the top of `body`, renamed.
    fn scope(
        &mut self,
        bound: Vec<Name>,
        body: &mut Block,
        vis: &HashSet<Name>,
        rename: &mut dyn FnMut(&Ren),
    ) -> Vec<Name> {
        let mut inner = vis.clone();
        for x in bound {
            if inner.contains(&x) {
                let r = self.ren(&x);
                rename(&r);
                r.block(body);
                inner.insert(r.y);
            } else {
                inner.insert(x);
            }
        }
        let (end, _) = self.block(body, &inner);
        end.into_iter().filter(|n| !vis.contains(n)).collect()
    }

    /// Unshadows the blocks inside `k`. A `par` whose branches all fall through keeps what they
    /// bind to the end of the enclosing block (R427, `yan_check::par_exports`): those names go
    /// to `bound`, and the renames their branches made are returned for the statements after it.
    /// `yan_check` binds a `par`'s branches in order in one environment, so a later branch sees
    /// what an earlier one bound, renamed as there.
    fn nested(&mut self, k: &mut StmtKind, vis: &HashSet<Name>, bound: &mut Vec<Name>) -> Vec<Ren> {
        match k {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                if let Rhs::Closure(c) = rhs {
                    // A capability parameter keeps its name, as a `with` binder does: its
                    // capability type may derive from it. A `let` in the body that hides it is
                    // renamed.
                    let (caps, values): (Vec<&Param>, Vec<&Param>) = c
                        .params
                        .iter()
                        .partition(|p| matches!(p, Param::Cap { .. }));
                    let names = values.into_iter().map(|p| param_name(p).clone()).collect();
                    let mut vis = vis.clone();
                    vis.extend(caps.into_iter().map(|p| param_name(p).clone()));
                    let params = &mut c.params;
                    self.scope(names, &mut c.body, &vis, &mut |r| r.params(params));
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
                    let mut names = Vec::new();
                    binders(p, false, self.variants, &mut names);
                    self.scope(names, b, vis, &mut |r| r.pat(p, false));
                }
            }
            StmtKind::Jp { params, body, .. } => {
                let names = params.iter().map(|p| param_name(p).clone()).collect();
                self.hoisted = self.scope(names, body, vis, &mut |r| r.params(params));
            }
            StmtKind::ComptimeFor { name, body, .. } => {
                let names = vec![name.clone()];
                self.scope(names, body, vis, &mut |r| *name = r.y.clone());
            }
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => {
                self.block(body, vis);
            }
            StmtKind::Par { blocks, .. } => {
                let exports = yan_check::par_exports(blocks);
                // What a branch's join point bodies bind that the `par` exports
                // (`bindings::jp_exports`): each `let` with its names in binding order.
                let jp = yan_core::bindings::jp_exports(self.m, blocks);
                let want: HashSet<*const Stmt> = jp.keys().copied().collect();
                let mut before = HashMap::new();
                let_binders(blocks, &want, self.variants, &mut before);
                for b in blocks.iter() {
                    self.branch_jps.extend(yan_core::bindings::branch_jps(b));
                }
                let mut made: Vec<Ren> = Vec::new();
                let mut seen = vis.clone();
                for b in blocks.iter_mut() {
                    for r in &made {
                        r.block(b);
                    }
                    let (end, renames) = self.block(b, &seen);
                    made.extend(renames);
                    seen = end;
                }
                if !exports {
                    return Vec::new();
                }
                bound.extend(seen.into_iter().filter(|n| !vis.contains(n)));
                // Each exported name is read after the `par` by the name its `let` has now.
                let mut after = HashMap::new();
                let_binders(blocks, &want, self.variants, &mut after);
                for (s, names) in jp {
                    let (Some(before), Some(after)) = (before.get(&s), after.get(&s)) else {
                        continue;
                    };
                    for (x, y) in before.iter().zip(after) {
                        if !names.contains(x) {
                            continue;
                        }
                        if !bound.contains(y) {
                            bound.push(y.clone());
                        }
                        if x != y {
                            made.push(Ren {
                                x: x.clone(),
                                y: y.clone(),
                                variant: self.variants.contains(x),
                            });
                        }
                    }
                }
                return made;
            }
            _ => {}
        }
        Vec::new()
    }
}

/// The names each `let` of `want` binds, in order, by address: lets at the top of `blocks` or of
/// the join point bodies there, as `bindings::jp_exports` gives them. Renaming writes names in
/// place, so a statement keeps its address.
fn let_binders(
    blocks: &[Block],
    want: &HashSet<*const Stmt>,
    variants: &HashSet<Name>,
    out: &mut HashMap<*const Stmt, Vec<Name>>,
) {
    for b in blocks {
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let { pat, .. } if want.contains(&std::ptr::from_ref(s)) => {
                    let mut names = Vec::new();
                    binders(pat, true, variants, &mut names);
                    out.insert(std::ptr::from_ref(s), names);
                }
                StmtKind::Jp { body, .. } => {
                    let_binders(std::slice::from_ref(body), want, variants, out)
                }
                _ => {}
            }
        }
    }
}

pub(crate) fn param_name(p: &Param) -> &Name {
    match p {
        Param::Value { name, .. } | Param::Cap { name, .. } => name,
    }
}

/// The names `p` binds; at a `match` arm (`whole` false) a bare name of a variant, with fields or
/// without, tests for it instead (`bindings::Site`).
pub(crate) fn binders(p: &Pat, whole: bool, variants: &HashSet<Name>, out: &mut Vec<Name>) {
    match p {
        Pat::Bind(x) if (whole || !variants.contains(x)) && !out.contains(x) => out.push(x.clone()),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs
            .iter()
            .for_each(|(_, p)| binders(p, false, variants, out)),
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| binders(p, false, variants, out)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| binders(p, false, variants, out));
            if let Some(Some(x)) = rest
                && !out.contains(x)
            {
                out.push(x.clone());
            }
        }
        _ => {}
    }
}

/// Renames local `x` to `y`. A bare name that is a variant, with fields or without, tests for it
/// at a `match` arm or inside a pattern (`bindings::Site`), so there it is never the local.
pub(crate) struct Ren {
    pub x: Name,
    pub y: Name,
    pub variant: bool,
}

impl Ren {
    fn name(&self, n: &mut Name) {
        if *n == self.x {
            *n = self.y.clone();
        }
    }

    fn pat(&self, p: &mut Pat, whole: bool) {
        match p {
            Pat::Bind(n) if whole || !self.variant => self.name(n),
            Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => fs.iter_mut().for_each(|(_, p)| self.pat(p, false)),
            Pat::Tuple(ps) | Pat::Or(ps) => ps.iter_mut().for_each(|p| self.pat(p, false)),
            Pat::Slice { elems, rest } => {
                elems.iter_mut().for_each(|p| self.pat(p, false));
                if let Some(Some(n)) = rest {
                    self.name(n);
                }
            }
            _ => {}
        }
    }

    fn params(&self, ps: &mut [Param]) {
        for p in ps {
            if let Param::Value { name: n, .. } = p {
                self.name(n);
            }
        }
    }

    fn atom(&self, a: &mut Atom) {
        if let Atom::Name(n, _) = a {
            self.name(n);
        }
    }

    fn place(&self, p: &mut Place) {
        self.name(&mut p.root);
        for pr in &mut p.projs {
            if let Some(a) = pr.operand_mut() {
                self.atom(a);
            }
        }
    }

    /// A one-segment callee that names a local calls that local (`yan_check`'s environment
    /// comes before functions).
    fn call(&self, c: &mut Call) {
        if let [f] = c.path.as_mut_slice() {
            self.name(f);
        }
        for a in &mut c.args {
            match a {
                Arg::Value(_, a, _) => self.atom(a),
                Arg::Place(p, _) => self.place(p),
                Arg::Cap(..) => {}
            }
        }
    }

    fn ctor(&self, c: &mut Ctor) {
        match c {
            Ctor::Named { fields, .. } => fields.iter_mut().for_each(|(_, a)| self.atom(a)),
            Ctor::Tuple(xs) => xs.iter_mut().for_each(|a| self.atom(a)),
        }
    }

    fn expr(&self, e: &mut Expr) {
        match e {
            Expr::Atom(a) => self.atom(a),
            Expr::Call(c) => self.call(c),
        }
    }

    fn dropped(&self, d: &mut Dropped) {
        self.name(&mut d.name);
        self.parts(&mut d.except);
    }

    fn parts(&self, ps: &mut [Part]) {
        let flags = ps.iter_mut().filter_map(|p| p.flag.as_mut());
        flags.for_each(|f| self.name(f));
    }

    fn rhs(&self, r: &mut Rhs) {
        match r {
            Rhs::Atom(a) => self.atom(a),
            Rhs::Call(c) | Rhs::Try(c) => self.call(c),
            Rhs::Propagate { call: c, drops, .. } => {
                self.call(c);
                drops.iter_mut().for_each(|d| self.dropped(d));
            }
            Rhs::Ctor(c) => self.ctor(c),
            Rhs::Proj(p)
            | Rhs::Copy(p)
            | Rhs::Move(p)
            | Rhs::Dyn { place: p, .. }
            | Rhs::Widen { place: p, .. } => self.place(p),
            Rhs::Closure(c) => {
                c.captures.iter_mut().for_each(|(_, n, _)| self.name(n));
                // A capability parameter of this name is not this local in the body.
                let cap = |p: &Param| matches!(p, Param::Cap { name, .. } if *name == self.x);
                if !c.params.iter().any(cap) {
                    self.params(&mut c.params);
                    self.block(&mut c.body);
                }
            }
        }
    }

    fn block(&self, b: &mut Block) {
        b.stmts.iter_mut().for_each(|s| self.stmt(&mut s.kind));
    }

    /// Renames every local `x` in `k`, binders included: the caller renames from where the binding
    /// `x` hides another to the end of its scope.
    pub(crate) fn stmt(&self, k: &mut StmtKind) {
        match k {
            StmtKind::Let { pat, rhs: r, .. } => {
                self.pat(pat, true);
                self.rhs(r);
            }
            StmtKind::Assign {
                place: p,
                moved,
                rhs: r,
                ..
            } => {
                self.place(p);
                self.parts(moved);
                self.rhs(r);
            }
            StmtKind::Rhs(r) => self.rhs(r),
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                self.atom(cond);
                self.block(then);
                if let Some(e) = els {
                    self.block(e);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                self.atom(scrutinee);
                for (p, b) in arms {
                    self.pat(p, false);
                    self.block(b);
                }
            }
            StmtKind::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.iter_mut().for_each(|e| self.expr(e));
                decreases.iter_mut().for_each(|e| self.expr(e));
                self.block(body);
            }
            StmtKind::Break { value: Some(a), .. }
            | StmtKind::Ret(a)
            | StmtKind::Fail(a)
            | StmtKind::Yield(a) => self.atom(a),
            StmtKind::Jp { params, body, .. } => {
                self.params(params);
                self.block(body);
            }
            StmtKind::Jump { args, .. } => args.iter_mut().for_each(|a| self.atom(a)),
            StmtKind::Become(c) => self.call(c),
            // `with x = h { .. }` binds `x` over its body, so there `x` is not this local.
            StmtKind::With {
                name,
                handler,
                body,
                ..
            } => {
                self.atom(handler);
                if *name != self.x {
                    self.block(body);
                }
            }
            StmtKind::Deadline { at, body, .. } => {
                self.atom(at);
                self.block(body);
            }
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| self.block(b)),
            StmtKind::ComptimeFor {
                name: n,
                iter,
                body,
                ..
            } => {
                self.name(n);
                self.atom(iter);
                self.block(body);
            }
            StmtKind::Assert(e) => self.expr(e),
            StmtKind::Unsafe(b) => self.block(b),
            StmtKind::Asm { operands, .. } => {
                for o in operands {
                    if let AsmOperand::Reg { value, .. } = o {
                        self.atom(value);
                    }
                }
            }
            StmtKind::Drop(d) => self.dropped(d),
            StmtKind::Reuse { name: n, ctor: c } => {
                self.name(n);
                self.ctor(c);
            }
            StmtKind::Break { value: None, .. }
            | StmtKind::Continue { .. }
            | StmtKind::Unreachable => {}
        }
    }
}

#[cfg(test)]
mod tests {
    fn unshadowed(src: &str) -> String {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        yan_core::print(&super::module(&m.expect("parses")))
    }

    fn has(text: &str, lines: &[&str]) {
        let got: Vec<&str> = text.lines().map(str::trim).collect();
        for l in lines {
            assert!(got.contains(l), "`{l}` missing in\n{text}");
        }
    }

    #[test]
    fn what_a_falling_through_par_binds_is_read_after_it() {
        let t = unshadowed(
            "module t
            fn two() -> i64 { ret 2 }
            fn f() -> i64 {
                let x: i64 = 1
                par {
                    { let x: i64 = two() }
                    { let w: i64 = two() }
                }
                ret x
            }",
        );
        has(&t, &["let x_1: i64 = two()", "ret x_1"]);
    }

    #[test]
    fn two_par_branches_that_bind_one_name_export_the_later() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                par {
                    { let x: i64 = 1 }
                    { let x: i64 = 2 }
                }
                ret x
            }",
        );
        has(&t, &["let x: i64 = 1", "let x_1: i64 = 2", "ret x_1"]);
    }

    #[test]
    fn a_par_branch_that_rebinds_twice_exports_its_last() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                let x: i64 = 0
                par {
                    { let x: i64 = 1
                      let x: i64 = 2 }
                    { let w: i64 = 3 }
                }
                ret x
            }",
        );
        has(&t, &["let x_1: i64 = 1", "let x_1_1: i64 = 2", "ret x_1_1"]);
    }

    #[test]
    fn a_with_that_binds_the_name_keeps_it_in_its_body() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                let k: i64 = 1
                let k: i64 = 2
                with k = k {
                    ret k
                }
                ret k
            }",
        );
        has(
            &t,
            &["let k_1: i64 = 2", "with k = k_1 {", "ret k", "ret k_1"],
        );
    }

    #[test]
    fn a_closure_capability_parameter_keeps_its_name() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                let fs: i64 = 1
                let g: i64 = fn [](cap fs: Fs) -> i64 {
                    with fs = fs {
                        ret 2
                    }
                }
                ret fs
            }",
        );
        has(
            &t,
            &["let g: i64 = fn [](cap fs: Fs) -> i64 {", "with fs = fs {"],
        );
    }

    #[test]
    fn a_rename_stops_at_a_closure_capability_parameter_of_its_name() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                let fs: i64 = 1
                let fs: i64 = 2
                let g: i64 = fn [](cap fs: Fs) -> i64 {
                    with fs = fs {
                        ret 2
                    }
                }
                ret fs
            }",
        );
        has(&t, &["let fs_1: i64 = 2", "with fs = fs {", "ret fs_1"]);
    }

    #[test]
    fn a_call_of_a_local_closure_calls_the_one_in_scope() {
        let t = unshadowed(
            "module t
            fn f() -> i64 {
                let f: Fn() -> i64 = fn []() -> i64 { ret 1 }
                let f: Fn() -> i64 = fn []() -> i64 { ret 2 }
                let r: i64 = f()
                ret r
            }",
        );
        has(
            &t,
            &[
                "let f_1: Fn() -> i64 = fn []() -> i64 {",
                "let r: i64 = f_1()",
            ],
        );
    }

    #[test]
    fn an_arm_that_tests_a_variant_keeps_its_name() {
        let t = unshadowed(
            "module t
            sum S { A, B }
            fn f(let v: S) -> i64 {
                let A: i64 = 1
                let A: i64 = 2
                match v {
                    A => { ret A }
                    B => { ret 0 }
                }
            }",
        );
        has(&t, &["let A_1: i64 = 2", "A => {", "ret A_1"]);
    }
}
