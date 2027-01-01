//! Which variant a local holds where a statement drops it or reuses its blocks (5.3): that of the
//! `match` arm the statement is in, or of the constructor that made the local. Drop
//! specialization, reuse analysis and the post-optimization check all ask this one analysis.

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;

/// Each `drop` and `reuse` of a local whose variant is known there, to that variant.
pub type Variants = HashMap<*const Stmt, Name>;

/// Local names to the variant each holds.
type State = HashMap<Name, Name>;

pub fn variants(m: &Module) -> Variants {
    let mut w = Walk {
        variants: yan_core::bindings::variants(&m.items),
        lent: HashSet::new(),
        out: Variants::new(),
    };
    for it in &m.items {
        match &it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => w.body(f.body.as_ref()),
            ItemKind::Impl(i) => i.fns.iter().for_each(|f| w.body(f.body.as_ref())),
            ItemKind::Test(t) => w.body(Some(&t.body)),
            _ => {}
        }
    }
    w.out
}

struct Walk {
    variants: HashSet<Name>,
    /// The locals some closure of the body captures by `inout`: a call of it may write them, and
    /// says nothing of them.
    lent: HashSet<Name>,
    out: Variants,
}

impl Walk {
    fn body(&mut self, b: Option<&Block>) {
        let Some(b) = b else { return };
        let mut lent = HashSet::new();
        b.stmts.iter().for_each(|s| inout_captures(s, &mut lent));
        let outer = std::mem::replace(&mut self.lent, lent);
        self.block(b, State::new());
        self.lent = outer;
    }

    /// `x` holds variant `v` from here on.
    fn holds(&self, st: &mut State, x: &Name, v: Option<&Name>) {
        if let Some(v) = v.filter(|_| !self.lent.contains(x)) {
            st.insert(x.clone(), v.clone());
        }
    }

    fn block(&mut self, b: &Block, mut st: State) {
        for (i, s) in b.stmts.iter().enumerate() {
            self.stmt(s, &b.stmts[i + 1..], &mut st);
        }
    }

    fn stmt(&mut self, s: &Stmt, rest: &[Stmt], st: &mut State) {
        if let StmtKind::Drop(Dropped { name, .. }) | StmtKind::Reuse { name, .. } = &s.kind
            && let Some(v) = st.get(name)
        {
            self.out.insert(s, v.clone());
        }
        if let Some(Rhs::Closure(c)) = rhs(s) {
            self.body(Some(&c.body));
        }
        match &s.kind {
            StmtKind::Match { scrutinee, arms } => {
                for (p, b) in arms {
                    let mut st = st.clone();
                    let mut bound = Vec::new();
                    crate::own::pat_binders(p, &mut bound);
                    bound.iter().for_each(|n| drop(st.remove(n)));
                    if let Atom::Name(x, _) = scrutinee {
                        self.holds(&mut st, x, self.tested(p));
                    }
                    self.block(b, st);
                }
            }
            // The body runs again after its own writes, and a join point's after those of what
            // jumps to it.
            StmtKind::Loop { body, .. } | StmtKind::ComptimeFor { body, .. } => {
                let mut st = st.clone();
                forget(&mut st, body.stmts.iter());
                self.block(body, st);
            }
            StmtKind::Jp { params, body, .. } => {
                let mut st = st.clone();
                forget(&mut st, body.stmts.iter().chain(rest));
                for p in params {
                    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
                    st.remove(name);
                }
                self.block(body, st);
            }
            // The branches run beside each other, each in a task of its own.
            StmtKind::Par { blocks, .. } => {
                blocks.iter().for_each(|b| self.block(b, State::new()));
            }
            _ => {
                let inside = yan_core::bindings::children(s);
                inside.iter().for_each(|b| self.block(b, st.clone()));
            }
        }
        forget(st, [s]);
        match &s.kind {
            StmtKind::Let { pat, rhs, .. } => {
                let mut bound = Vec::new();
                crate::own::pat_binders(pat, &mut bound);
                bound.iter().for_each(|n| drop(st.remove(n)));
                if let (Pat::Bind(x), Rhs::Ctor(c)) = (pat, rhs) {
                    self.holds(st, x, self.made(c));
                }
            }
            StmtKind::Reuse { name, ctor } => self.holds(st, name, self.made(ctor)),
            _ => {}
        }
    }

    /// The variant `p` tests for.
    fn tested<'a>(&self, p: &'a Pat) -> Option<&'a Name> {
        let v = match p {
            Pat::Ctor { path, .. } => path.last()?,
            Pat::Bind(n) => n,
            _ => return None,
        };
        self.variants.contains(v).then_some(v)
    }

    /// The variant `c` makes.
    fn made<'a>(&self, c: &'a Ctor) -> Option<&'a Name> {
        let Ctor::Named { path, .. } = c else {
            return None;
        };
        path.last().filter(|v| self.variants.contains(*v))
    }
}

fn rhs(s: &Stmt) -> Option<&Rhs> {
    match &s.kind {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => Some(rhs),
        _ => None,
    }
}

/// Forgets what `st` says of each local that one of `stmts` may write.
fn forget<'a>(st: &mut State, stmts: impl IntoIterator<Item = &'a Stmt>) {
    for s in stmts {
        if st.is_empty() {
            return;
        }
        writes(s, &mut |n| drop(st.remove(n)));
    }
}

/// The names that closures made in `s` capture by `inout`.
fn inout_captures(s: &Stmt, out: &mut HashSet<Name>) {
    if let Some(Rhs::Closure(c)) = rhs(s) {
        let inout = c.captures.iter().filter(|(conv, ..)| *conv == Conv::Inout);
        out.extend(inout.map(|(_, n, _)| n.clone()));
    }
    for b in yan_core::bindings::children(s) {
        b.stmts.iter().for_each(|s| inout_captures(s, out));
    }
}

/// Calls `f` with each local `s` may write, its blocks included, but for what its closures write.
pub fn writes(s: &Stmt, f: &mut dyn FnMut(&Name)) {
    let call = |c: &Call, f: &mut dyn FnMut(&Name)| {
        for a in &c.args {
            match a {
                Arg::Value(Conv::Inout, Atom::Name(n, _), _) => f(n),
                Arg::Place(p, _) => f(&p.root),
                _ => {}
            }
        }
    };
    if let Some(Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. }) = rhs(s) {
        call(c, f);
    }
    match &s.kind {
        StmtKind::Assign { place, .. } => f(&place.root),
        StmtKind::Reuse { name, .. } => f(name),
        StmtKind::Assert(Expr::Call(c)) | StmtKind::Become(c) => call(c, f),
        StmtKind::Asm { operands, .. } => operands.iter().for_each(|o| {
            if let AsmOperand::Reg { dir, value, .. } = o
                && *dir != AsmDir::In
                && let Atom::Name(n, _) = value
            {
                f(n);
            }
        }),
        _ => {}
    }
    for b in yan_core::bindings::children(s) {
        b.stmts.iter().for_each(|s| writes(s, f));
    }
}
