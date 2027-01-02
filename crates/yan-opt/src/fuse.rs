//! Fused comprehensions (R480): a list comprehension that a `for`, `any` or `all` only iterates is
//! not built. Elaboration writes the comprehension as a loop that appends to a list and its use as
//! a loop over that list; here the use's body takes the place of the append, so each element is
//! computed when the use takes it (RFC 0259 D1), by the interpreter as by native code.
//!
//! The two loops become one only where that is the one thing that changes. The elements have no
//! effect but a panic: no capability, no `fail`, nothing written or dropped that code elsewhere
//! can see. And the body writes, moves and drops nothing that the elements are computed from, so
//! `for k in [k for k in d]: d.remove(k)` still goes over what `d` held at the start. Any other
//! comprehension is built, as written.
//!
//! The list that `split` or `splitlines` gives is such a list too ([`pieces`]).

use std::collections::{HashMap, HashSet};

use yan_check::own::{self, Ctors, Observable};
use yan_core::ast::*;
use yan_core::bindings::{self, Site};
use yan_core::facts::{self, Body, Decl};
use yan_diag::Span;
use yan_std::registry;

use crate::generated::Names;
use crate::unshadow::Ren;

mod entry;
mod pieces;
mod reduce;
#[cfg(test)]
mod tests;

pub(crate) use entry::entries;

/// `m` with its fused comprehensions, or `None` when it has none.
pub(crate) fn module(m: &Module) -> Option<Module> {
    let (out, sites, split) = with_sites(m);
    (split || !sites.is_empty()).then_some(out)
}

/// `m` with its fused comprehensions, where each of those is written, and whether anything else
/// changed.
pub(crate) fn with_sites(m: &Module) -> (Module, HashSet<Span>, bool) {
    walked(m, false)
}

/// [`with_sites`], or `m` with what [`entry`] does instead.
fn walked(m: &Module, entries: bool) -> (Module, HashSet<Span>, bool) {
    let mut out = m.clone();
    let mut f = Fuse {
        m,
        decls: facts::decls(&m.items),
        ctors: own::ctors(&m.items),
        seen_drops: Observable::new(m),
        fns: functions(m),
        names: None,
        generic: HashSet::new(),
        sites: HashSet::new(),
        split: false,
        entries,
    };
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(d) | ItemKind::Gen(d) | ItemKind::Inst(Inst { def: d, .. }) => {
                f.def(d, &[]);
            }
            ItemKind::Impl(i) => i.fns.iter_mut().for_each(|d| f.def(d, &i.tparams)),
            ItemKind::Trait(t) => t.sigs.iter_mut().for_each(|d| f.def(d, &t.tparams)),
            ItemKind::Test(t) => {
                f.generic.clear();
                f.block(&mut t.body, &mut Scope::default());
            }
            _ => {}
        }
    }
    (out, f.sites, f.split)
}

/// The functions of `m` and the functions its traits declare, by the path a call names.
fn functions(m: &Module) -> HashMap<String, FnDef> {
    let mut out = HashMap::new();
    for it in &m.items {
        match &it.kind {
            ItemKind::Fn(d) => {
                out.insert(d.path.join("."), d.clone());
            }
            ItemKind::Trait(t) => {
                let t_path = t.path.join(".");
                for d in &t.sigs {
                    out.insert(format!("{t_path}.{}", d.path.join(".")), d.clone());
                }
            }
            _ => {}
        }
    }
    out
}

/// What is known of a name in scope.
#[derive(Clone)]
struct Known {
    /// `None` where two bindings of the name differ.
    ty: Option<Type>,
    /// The names whose values it may show a part of.
    of: Vec<Name>,
}

#[derive(Clone, Default)]
struct Scope(HashMap<Name, Known>);

impl Scope {
    fn bind(&mut self, n: &Name, ty: &Type, of: Vec<Name>) {
        let ty = match self.0.get(n) {
            Some(k) if k.ty.as_ref() != Some(ty) => None,
            _ => Some(ty.clone()),
        };
        let mut of = of;
        if let Some(k) = self.0.get(n) {
            of.extend(k.of.iter().cloned());
        }
        self.0.insert(n.clone(), Known { ty, of });
    }

    fn params(&mut self, ps: &[Param]) {
        for p in ps {
            if let Param::Value { name, ty, .. } = p {
                self.bind(name, ty, Vec::new());
            }
        }
    }
}

struct Fuse<'a> {
    m: &'a Module,
    decls: HashMap<String, Decl>,
    ctors: Ctors,
    seen_drops: Observable,
    fns: HashMap<String, FnDef>,
    names: Option<Names>,
    /// The type parameters of the function at hand, of which nothing is known.
    generic: HashSet<Name>,
    sites: HashSet<Span>,
    /// Whether a loop takes the pieces of a text one by one.
    split: bool,
    /// Whether this walk is that of [`entry`].
    entries: bool,
}

/// What takes the elements of a list that is only iterated.
enum Use {
    /// The loop over the list at this index of the block.
    For { at: usize, body: Box<Each> },
    /// `let r = any(c)`, or `all`, at this index; `stop` is the element that ends it.
    Search { at: usize, stop: bool },
}

/// The body of a loop over a list, without the steps that go over it.
struct Each {
    label: Name,
    /// Before these, the element takes its name.
    before: Vec<Stmt>,
    /// The `let` of the element, or of a part of it.
    elem: Stmt,
    after: Vec<Stmt>,
}

impl Fuse<'_> {
    fn def(&mut self, d: &mut FnDef, outer: &[TParam]) {
        self.generic = (outer.iter().chain(&d.tparams))
            .map(|p| p.name.clone())
            .collect();
        let mut scope = Scope::default();
        scope.params(&d.params);
        if let Some(b) = &mut d.body {
            self.block(b, &mut scope);
        }
    }

    /// Fuses inside each statement of `b`, then the statements of `b` themselves, the last list
    /// first: the one that the elements of another are computed from comes after it.
    fn block(&mut self, b: &mut Block, scope: &mut Scope) {
        for s in &mut b.stmts {
            self.nested(s, scope);
            if let StmtKind::Let { pat, ty, rhs, .. } = &s.kind {
                let of = self.shown(ty, rhs);
                bindings::bind(self.m, pat, ty, Site::Let, &mut |n, t| {
                    scope.bind(n, t, of.clone());
                });
            }
        }
        let mut i = b.stmts.len();
        while i > 0 {
            i -= 1;
            let at = b.stmts[i].span;
            if self.entries {
                self.split |= self.entry(b, i, scope);
                continue;
            }
            if let Some((c, t)) = new_list(&b.stmts[i])
                && self.fuse(b, i, &c, &t, scope)
            {
                self.sites.insert(at);
            } else if self.pieces(b, i, scope) {
                self.split = true;
            }
        }
    }

    fn nested(&mut self, s: &mut Stmt, scope: &Scope) {
        let mut inner = scope.clone();
        match &mut s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                if let Rhs::Closure(c) = rhs {
                    inner.params(&c.params);
                    self.block(&mut c.body, &mut inner);
                }
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.block(then, &mut inner);
                if let Some(e) = els {
                    self.block(e, &mut scope.clone());
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let root = match scrutinee {
                    Atom::Name(n, _) => Some(n.clone()),
                    Atom::Lit(..) => None,
                };
                let ty = (root.as_ref()).and_then(|n| scope.0.get(n)?.ty.clone());
                for (p, b) in arms {
                    let mut inner = scope.clone();
                    let of: Vec<Name> = root.iter().cloned().collect();
                    if let Some(t) = &ty {
                        bindings::bind(self.m, p, t, Site::Test, &mut |n, t| {
                            inner.bind(n, t, of.clone());
                        });
                    }
                    self.block(b, &mut inner);
                }
            }
            StmtKind::Jp { params, body, .. } => {
                inner.params(params);
                self.block(body, &mut inner);
            }
            StmtKind::ComptimeFor { name, ty, body, .. } => {
                inner.bind(name, ty, Vec::new());
                self.block(body, &mut inner);
            }
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => self.block(body, &mut inner),
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    self.block(b, &mut scope.clone());
                }
            }
            _ => {}
        }
    }

    /// The names whose values the value of `rhs`, a `ty`, may show a part of.
    fn shown(&self, ty: &Type, rhs: &Rhs) -> Vec<Name> {
        let place = |p: &Place| vec![p.root.clone()];
        match rhs {
            Rhs::Proj(p) => place(p),
            Rhs::Atom(Atom::Name(n, _)) => vec![n.clone()],
            _ if !self.ctors.is_view(ty) => Vec::new(),
            Rhs::Copy(p) | Rhs::Move(p) => place(p),
            Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => (c.args.iter())
                .filter_map(|a| match a {
                    Arg::Value(_, Atom::Name(n, _), _) => Some(n.clone()),
                    Arg::Place(p, _) => Some(p.root.clone()),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    /// Makes the loop that fills the list `c` of `t`, made at `i`, and the use of it one.
    fn fuse(&mut self, b: &mut Block, i: usize, c: &Name, t: &Type, scope: &Scope) -> bool {
        let said: Vec<usize> = (b.stmts.iter().map(|s| count(s, c))).collect();
        let Some(fill) = (i + 1..b.stmts.len()).find(|k| said[*k] > 0) else {
            return false;
        };
        let StmtKind::Loop {
            label: fill_label,
            invariants,
            decreases,
            body,
        } = &b.stmts[fill].kind
        else {
            return false;
        };
        if !invariants.is_empty()
            || !decreases.is_empty()
            || said[fill] != 1
            || tail(body, c).is_none()
        {
            return false;
        }
        let fill_label = fill_label.clone();
        let uses: Vec<usize> = (fill + 1..said.len()).filter(|k| said[*k] > 0).collect();
        if let [k] = uses[..]
            && said[k] == 1
            && let Some(how) = reduce::of(self, b, k, c, t)
        {
            return self.unseen(t) && self.reduce(b, (i, fill), c, how, scope);
        }
        let Some(used) = self.the_use(b, fill, c, (&said, &uses)) else {
            return false;
        };
        if !self.plain(t) || !self.quiet_loop(&b.stmts[fill], scope) {
            return false;
        }
        if let Use::For { body, .. } = &used {
            let rest = || (body.before.iter()).chain([&body.elem]).chain(&body.after);
            if labels(rest(), &fill_label) || !self.apart(&b.stmts[fill], rest(), scope) {
                return false;
            }
            // A name that the elements bind is not the one of that spelling in the body.
            let mut said = HashSet::new();
            rest().for_each(|s| mentioned(s, &mut said));
            let mut bound = Vec::new();
            bound_in(&b.stmts[fill], self.ctors.variants(), &mut bound);
            for x in bound.into_iter().filter(|x| said.contains(x)) {
                let y = self.fresh();
                let variant = self.ctors.variants().contains(&x);
                Ren { x, y, variant }.stmt(&mut b.stmts[fill].kind);
            }
        }
        let StmtKind::Loop { body, .. } = &mut b.stmts[fill].kind else {
            unreachable!("the loop that was read")
        };
        let (elem, at) = tail(body, c).expect("the append that was read");
        let (taken, uses) = match used {
            Use::For { at: k, body } => {
                (self.taken(*body, elem, t, at, &fill_label), fill + 1..k + 1)
            }
            Use::Search { at: k, stop } => {
                let found = self.fresh();
                let stmt = |kind| Stmt { kind, span: at };
                let truth = |v: bool| Rhs::Atom(Atom::Lit(Literal::Bool(v), at));
                let out = Block {
                    stmts: vec![
                        stmt(StmtKind::Assign {
                            place: whole(&found, at),
                            moved: Vec::new(),
                            rhs: truth(stop),
                            rhs_span: at,
                        }),
                        stmt(StmtKind::Break {
                            label: fill_label,
                            value: None,
                        }),
                    ],
                };
                let none = Block { stmts: Vec::new() };
                let (then, els) = if stop { (out, None) } else { (none, Some(out)) };
                let StmtKind::Let { rhs, .. } = &mut b.stmts[k].kind else {
                    unreachable!("the call that was read")
                };
                *rhs = Rhs::Atom(Atom::Name(found.clone(), at));
                b.stmts[i] = stmt(StmtKind::Let {
                    mutable: true,
                    pat: Pat::Bind(found),
                    pat_span: at,
                    ty: named("bool"),
                    rhs: truth(!stop),
                    rhs_span: at,
                });
                let taken = vec![stmt(StmtKind::If {
                    cond: elem,
                    then,
                    els,
                })];
                (taken, 0..0)
            }
        };
        let StmtKind::Loop { body, .. } = &mut b.stmts[fill].kind else {
            unreachable!("the loop that was read")
        };
        put(body, c, taken);
        if !uses.is_empty() {
            b.stmts.drain(uses);
            b.stmts.remove(i);
        }
        true
    }

    /// The one use of the list `c` after the loop at `fill`, where `said` counts what each
    /// statement says of it.
    fn the_use(
        &self,
        b: &Block,
        fill: usize,
        c: &Name,
        (said, uses): (&[usize], &[usize]),
    ) -> Option<Use> {
        match uses[..] {
            [k] if said[k] == 1 => {
                let StmtKind::Let {
                    pat: Pat::Bind(_),
                    rhs: Rhs::Call(call),
                    ..
                } = &b.stmts[k].kind
                else {
                    return None;
                };
                let stop = match call.path.as_slice() {
                    [f] if f == "any" => true,
                    [f] if f == "all" => false,
                    _ => return None,
                };
                let std = self.fns.get(&call.path[0])?;
                searches(std, stop).then_some(Use::Search { at: k, stop })
            }
            // `var _i = 0`, `let _n = len(c)` and the loop.
            [n, k] if (n, k) == (fill + 2, fill + 3) && said[n] == 1 && said[k] == 1 => {
                let (i, zero) = let_of(&b.stmts[fill + 1])?;
                let (len, Rhs::Call(l)) = let_of(&b.stmts[n])? else {
                    return None;
                };
                let goes = matches!(zero, Rhs::Atom(Atom::Lit(Literal::Int(z), _)) if z == "0")
                    && l.path.join(".") == "std.list.len";
                let alone = b.stmts[k + 1..]
                    .iter()
                    .all(|s| count(s, i) == 0 && count(s, len) == 0);
                let body = (goes && alone).then(|| over(&b.stmts[k], c, i, len))??;
                Some(Use::For {
                    at: k,
                    body: Box::new(body),
                })
            }
            _ => None,
        }
    }

    /// The body with the element `v` of type `t` where it took one from the list, in the loop
    /// `label`.
    fn taken(&mut self, body: Each, v: Atom, t: &Type, at: Span, label: &Name) -> Vec<Stmt> {
        let value = match &v {
            Atom::Name(n, s) if !self.ctors.is_copy(t) => Rhs::Move(whole(n, *s)),
            _ => Rhs::Atom(v.clone()),
        };
        let mut elem = body.elem;
        let StmtKind::Let { rhs, .. } = &mut elem.kind else {
            unreachable!("the element's `let`")
        };
        let mut out = body.before;
        match rhs {
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) if p.projs.len() > 1 => {
                let n = self.fresh();
                out.push(Stmt {
                    kind: StmtKind::Let {
                        mutable: false,
                        pat: Pat::Bind(n.clone()),
                        pat_span: at,
                        ty: t.clone(),
                        rhs: value,
                        rhs_span: at,
                    },
                    span: elem.span,
                });
                p.root = n;
                p.projs.remove(0);
            }
            _ => *rhs = value,
        }
        out.push(elem);
        out.extend(body.after);
        for s in &mut out {
            relabel(s, &body.label, label);
        }
        out
    }

    fn fresh(&mut self) -> Name {
        let m = self.m;
        self.names
            .get_or_insert_with(|| Names::new(m))
            .fresh("_f", 1)
    }

    /// Whether the statements `rest` write, move or drop nothing that the loop `fill` reads.
    fn apart<'s>(&self, fill: &Stmt, rest: impl Iterator<Item = &'s Stmt>, scope: &Scope) -> bool {
        let mut read = HashSet::new();
        let mut todo = Vec::new();
        yan_core::reads::names(fill, &mut |n| todo.push(n.clone()));
        while let Some(n) = todo.pop() {
            if let Some(k) = scope.0.get(&n) {
                todo.extend(k.of.iter().filter(|o| !read.contains(*o)).cloned());
            }
            read.insert(n);
        }
        let mut changed = HashSet::new();
        rest.for_each(|s| changes(s, &mut changed));
        read.is_disjoint(&changed)
    }

    /// Whether what the loop `s` does can be seen only in the list it fills, or as a panic.
    fn quiet_loop(&self, s: &Stmt, scope: &Scope) -> bool {
        let mut bound = Vec::new();
        bound_in(s, self.ctors.variants(), &mut bound);
        let bound: HashSet<Name> = bound.into_iter().collect();
        let mut known = true;
        yan_core::reads::names(s, &mut |n| {
            known &= bound.contains(n)
                || match scope.0.get(n) {
                    Some(k) => k.ty.as_ref().is_some_and(|t| self.plain(t)),
                    None => {
                        self.fns.contains_key(n) || registry::id(n).is_some() || self.constant(n)
                    }
                };
        });
        known && self.quiet(s, &bound)
    }

    /// A constant of the module, or a variant with no fields.
    fn constant(&self, n: &Name) -> bool {
        self.ctors.units().contains(n) || yan_core::lent::const_ty(self.m, n).is_some()
    }

    fn quiet(&self, s: &Stmt, bound: &HashSet<Name>) -> bool {
        let here = match &s.kind {
            StmtKind::Let { ty, rhs, .. } => self.plain(ty) && self.quiet_rhs(rhs, bound),
            StmtKind::Assign { place, rhs, .. } => {
                (bound.contains(&place.root) || place.root.starts_with('_'))
                    && self.quiet_rhs(rhs, bound)
            }
            StmtKind::Rhs(rhs) => self.quiet_rhs(rhs, bound),
            StmtKind::Loop {
                invariants,
                decreases,
                ..
            } => invariants.is_empty() && decreases.is_empty(),
            StmtKind::If { .. }
            | StmtKind::Match { .. }
            | StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::Jp { .. }
            | StmtKind::Jump { .. }
            | StmtKind::Drop(_)
            | StmtKind::Unreachable => true,
            _ => false,
        };
        here && (bindings::children(s).into_iter())
            .flat_map(|b| &b.stmts)
            .all(|s| self.quiet(s, bound))
    }

    fn quiet_rhs(&self, r: &Rhs, bound: &HashSet<Name>) -> bool {
        match r {
            Rhs::Atom(_)
            | Rhs::Ctor(_)
            | Rhs::Proj(_)
            | Rhs::Copy(_)
            | Rhs::Move(_)
            | Rhs::Widen { .. } => true,
            Rhs::Call(c) | Rhs::Try(c) => {
                !matches!(c.path.as_slice(), [f] if bound.contains(f))
                    && self.quiet_call(c, &mut HashSet::new())
            }
            Rhs::Propagate { .. } | Rhs::Dyn { .. } | Rhs::Closure(_) => false,
        }
    }

    /// Whether the call `c`, whose arguments are plain values, does nothing but give its result.
    fn quiet_call(&self, c: &Call, open: &mut HashSet<String>) -> bool {
        if c.args.iter().any(|a| matches!(a, Arg::Cap(..))) {
            return false;
        }
        let path = c.path.join(".");
        if let Some(d) = self.fns.get(&path) {
            let caps = d.params.iter().any(|p| matches!(p, Param::Cap { .. }));
            return !d.is_unsafe && !caps && self.quiet_body(&path, d, open);
        }
        registry::id(&path).is_some_and(|id| {
            let e = registry::entry(id);
            e.capability.is_none() && !e.shares && e.effect != registry::Effect::Cap
        })
    }

    /// Whether the function `d` and all it calls stay within Yan: what code outside does with no
    /// capability is for its `unsafe` block to answer for.
    fn quiet_body(&self, path: &str, d: &FnDef, open: &mut HashSet<String>) -> bool {
        let Some(b) = &d.body else {
            return true;
        };
        if !open.insert(path.to_owned()) {
            return true;
        }
        let mut quiet = true;
        yan_core::path::walk_body(b, &mut |_, n| match n {
            yan_core::path::Node::Stmt(s) => {
                quiet &= !matches!(s.kind, StmtKind::Unsafe(_) | StmtKind::Asm { .. });
            }
            // A name that is no function is a closure's, whose body is in this one.
            yan_core::path::Node::Call(c) if quiet => {
                let local = c.path.len() == 1 && !self.fns.contains_key(&c.path[0]);
                quiet &= local || self.quiet_call(c, open);
            }
            _ => {}
        });
        quiet
    }

    /// Whether a `t` is a value alone: nothing in it can be written elsewhere while it is held,
    /// and nothing sees it dropped.
    fn plain(&self, t: &Type) -> bool {
        !self.seen_drops.of(t) && self.value(t, &mut HashSet::new())
    }

    /// Whether nothing sees a `t` dropped, whatever type parameters stand for.
    fn unseen(&self, t: &Type) -> bool {
        !self.seen_drops.of(t) && !self.generic.iter().any(|g| yan_core::subst::names(t, g))
    }

    fn value(&self, t: &Type, open: &mut HashSet<String>) -> bool {
        const VALUES: [&str; 24] = [
            "Unit",
            "Str",
            "StrView",
            "View",
            "List",
            "Map",
            "Set",
            "Option",
            "Result",
            "Bytes",
            "BigInt",
            "Deque",
            "Heap",
            "SortedMap",
            "SortedSet",
            "Duration",
            "Instant",
            "MonoInstant",
            "PlainDate",
            "PlainTime",
            "PlainDateTime",
            "Period",
            "Path",
            "Array",
        ];
        let n = match t {
            Type::Named(n) => n,
            Type::Tuple(ts) | Type::Union(ts) => return ts.iter().all(|t| self.value(t, open)),
            Type::Refined { ty, .. } => return self.value(ty, open),
            Type::Fn(_) | Type::Dyn(_) => return false,
        };
        let args = (n.args.iter()).all(|a| match a {
            TArg::Type(t) => self.value(t, open),
            TArg::Nat(_) => true,
        });
        let path = n.path.join(".");
        if !args || self.generic.contains(&path) {
            return false;
        }
        let Some(d) = self.decls.get(&path) else {
            return VALUES.contains(&path.as_str()) || facts::scalar(&path).is_some();
        };
        if !open.insert(path) {
            return true;
        }
        let mut field = |t: &Type| {
            // A field that names a parameter of its type holds an argument, which was looked at.
            self.value(&yan_core::subst::apply(t, &d.params, &n.args), open)
        };
        match &d.body {
            Body::Record(fs) => fs.iter().all(|(_, t)| field(t)),
            Body::Sum(vs) => vs.iter().flat_map(|(_, fs)| fs).all(|(_, t)| field(t)),
            Body::Newtype(t) => field(t),
            Body::Capability { .. } => false,
        }
    }
}

fn named(n: &str) -> Type {
    Type::Named(Named {
        path: vec![n.to_owned()],
        args: Vec::new(),
    })
}

fn whole(n: &Name, at: Span) -> Place {
    Place {
        root: n.clone(),
        root_span: at,
        projs: Vec::new(),
    }
}

fn let_of(s: &Stmt) -> Option<(&Name, &Rhs)> {
    match &s.kind {
        StmtKind::Let {
            pat: Pat::Bind(n),
            rhs,
            ..
        } => Some((n, rhs)),
        _ => None,
    }
}

/// The name of the list that `s` makes for a comprehension, and the type of its elements.
fn new_list(s: &Stmt) -> Option<(Name, Type)> {
    let (c, Rhs::Call(call)) = let_of(s)? else {
        return None;
    };
    let made = c.strip_prefix("_c")?.bytes().all(|b| b.is_ascii_digit());
    match call.targs.as_slice() {
        [TArg::Type(t)] if made && call.path.join(".") == "std.list.new" => {
            Some((c.clone(), t.clone()))
        }
        _ => None,
    }
}

fn is_append(s: &Stmt, c: &Name) -> Option<(Atom, Span)> {
    let StmtKind::Rhs(Rhs::Call(call)) = &s.kind else {
        return None;
    };
    match call.args.as_slice() {
        [
            Arg::Value(Conv::Inout, Atom::Name(n, _), _),
            Arg::Value(Conv::Sink, v, _),
        ] if n == c && call.path.join(".") == "std.list.append" => Some((v.clone(), s.span)),
        _ => None,
    }
}

/// The value that `b` appends to `c` as the last thing it does, on the paths where it does.
fn tail(b: &Block, c: &Name) -> Option<(Atom, Span)> {
    let last = b.stmts.last()?;
    match &last.kind {
        StmtKind::If { .. } | StmtKind::Match { .. } => bindings::children(last)
            .into_iter()
            .find_map(|b| tail(b, c)),
        _ => is_append(last, c),
    }
}

/// `taken` in place of the append of [`tail`].
fn put(b: &mut Block, c: &Name, taken: Vec<Stmt>) {
    let Some(last) = b.stmts.last_mut() else {
        return;
    };
    let inner = match &mut last.kind {
        StmtKind::If { then, els, .. } => {
            (std::iter::once(then).chain(els)).find(|b| tail(b, c).is_some())
        }
        StmtKind::Match { arms, .. } => {
            (arms.iter_mut().map(|(_, b)| b)).find(|b| tail(b, c).is_some())
        }
        _ => {
            b.stmts.pop();
            b.stmts.extend(taken);
            return;
        }
    };
    if let Some(b) = inner {
        put(b, c, taken);
    }
}

/// The body of the loop `s` over the list `c` by the index `i` up to `len`.
fn over(s: &Stmt, c: &Name, i: &Name, len: &Name) -> Option<Each> {
    let StmtKind::Loop {
        label,
        invariants,
        decreases,
        body,
    } = &s.kind
    else {
        return None;
    };
    let [done, leave, rest @ ..] = body.stmts.as_slice() else {
        return None;
    };
    let (q, Rhs::Call(ge)) = let_of(done)? else {
        return None;
    };
    let names: Vec<_> = (ge.args.iter())
        .map(|a| match a {
            Arg::Value(_, Atom::Name(n, _), _) => Some(n),
            _ => None,
        })
        .collect();
    let leaves = matches!(&leave.kind, StmtKind::If { cond: Atom::Name(n, _), then, els: None }
        if n == q && matches!(&then.stmts[..], [Stmt { kind: StmtKind::Break { label: l, value: None }, .. }] if l == label));
    if !invariants.is_empty()
        || !decreases.is_empty()
        || ge.path != ["ge_i64"]
        || names != [Some(i), Some(len)]
        || !leaves
    {
        return None;
    }
    let at = rest.iter().position(|s| count(s, c) > 0)?;
    let elem = rest[at].clone();
    let (_, Rhs::Proj(p) | Rhs::Copy(p)) = let_of(&elem)? else {
        return None;
    };
    if p.root != *c || !matches!(p.projs.first(), Some(Proj::Index(Atom::Name(n, _))) if n == i) {
        return None;
    }
    let step = rest.iter().position(|s| {
        matches!(&s.kind, StmtKind::Assign { place, .. } if place.root == *i && place.projs.is_empty())
    })?;
    if step < at {
        return None;
    }
    let keep = |(k, _): &(usize, &Stmt)| *k != step && *k != at;
    let all: Vec<(usize, &Stmt)> = rest.iter().enumerate().filter(keep).collect();
    let own = |s: &Stmt| [i, len, q].iter().any(|n| count(s, n) > 0);
    if all.iter().any(|(_, s)| own(s)) || count(&elem, i) != 1 {
        return None;
    }
    let (before, after): (Vec<_>, Vec<_>) = all.into_iter().partition(|(k, _)| *k < at);
    let stmts = |v: Vec<(usize, &Stmt)>| v.into_iter().map(|(_, s)| s.clone()).collect();
    Some(Each {
        label: label.clone(),
        before: stmts(before),
        elem,
        after: stmts(after),
    })
}

/// Whether `d` is std's `any`, or its `all`: `ret stop` at the first element that is `stop`, and
/// the other at the end.
fn searches(d: &FnDef, stop: bool) -> bool {
    let Some(Block { stmts }) = &d.body else {
        return false;
    };
    let gives = |s: &Stmt, v: bool| matches!(s.kind, StmtKind::Ret(Atom::Lit(Literal::Bool(b), _)) if b == v);
    let [_, _, each, end] = stmts.as_slice() else {
        return false;
    };
    let StmtKind::Loop { body, .. } = &each.kind else {
        return false;
    };
    let found = body.stmts.last().is_some_and(|s| match &s.kind {
        StmtKind::If {
            then, els: None, ..
        } => {
            matches!(&then.stmts[..], [s] if gives(s, stop))
        }
        _ => false,
    });
    found && gives(end, !stop) && body.stmts.len() == if stop { 5 } else { 6 }
}

/// How often `s` says the name `n`.
fn count(s: &Stmt, n: &Name) -> usize {
    let mut k = 0;
    yan_core::reads::names(s, &mut |m| k += usize::from(m == n));
    if let StmtKind::Assign { place, .. } = &s.kind {
        k += usize::from(place.projs.is_empty() && place.root == *n);
    }
    let inner = bindings::children(s).into_iter().flat_map(|b| &b.stmts);
    k + inner.map(|s| assigned(s, n)).sum::<usize>()
}

/// How often `s` assigns `n` as a whole, which [`yan_core::reads`] leaves out.
fn assigned(s: &Stmt, n: &Name) -> usize {
    let here = matches!(&s.kind, StmtKind::Assign { place, .. } if place.projs.is_empty() && place.root == *n);
    let inner = bindings::children(s).into_iter().flat_map(|b| &b.stmts);
    usize::from(here) + inner.map(|s| assigned(s, n)).sum::<usize>()
}

/// The names `s` speaks of, those it binds or assigns included.
fn mentioned(s: &Stmt, out: &mut HashSet<Name>) {
    yan_core::reads::names(s, &mut |n| {
        out.insert(n.clone());
    });
    let mut bound = Vec::new();
    bound_in(s, &HashSet::new(), &mut bound);
    out.extend(bound);
    changes(s, out);
}

/// The names that `s` binds, at any depth outside closures.
fn bound_in(s: &Stmt, variants: &HashSet<Name>, out: &mut Vec<Name>) {
    match &s.kind {
        StmtKind::Let { pat, .. } => crate::unshadow::binders(pat, true, variants, out),
        StmtKind::Match { arms, .. } => {
            (arms.iter()).for_each(|(p, _)| crate::unshadow::binders(p, false, variants, out));
        }
        StmtKind::Jp { params, .. } => {
            out.extend(
                params
                    .iter()
                    .map(|p| crate::unshadow::param_name(p).clone()),
            );
        }
        StmtKind::ComptimeFor { name, .. } | StmtKind::With { name, .. } => out.push(name.clone()),
        _ => {}
    }
    for b in bindings::children(s) {
        b.stmts.iter().for_each(|s| bound_in(s, variants, out));
    }
}

/// The names that `s` may write, move out of or drop.
fn changes(s: &Stmt, out: &mut HashSet<Name>) {
    let mut add = |n: &Name| {
        out.insert(n.clone());
    };
    let atom = |a: &Atom, add: &mut dyn FnMut(&Name)| {
        if let Atom::Name(n, _) = a {
            add(n);
        }
    };
    let call = |c: &Call, add: &mut dyn FnMut(&Name)| {
        for a in &c.args {
            match a {
                Arg::Value(Conv::Inout | Conv::Sink, a, _) => atom(a, add),
                Arg::Place(p, _) => add(&p.root),
                Arg::Value(Conv::Let, ..) | Arg::Cap(..) => {}
            }
        }
    };
    match &s.kind {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            if let StmtKind::Assign { place, .. } = &s.kind {
                add(&place.root);
            }
            match rhs {
                Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => call(c, &mut add),
                Rhs::Ctor(Ctor::Named { fields, .. }) => {
                    fields.iter().for_each(|(_, a)| atom(a, &mut add));
                }
                Rhs::Ctor(Ctor::Tuple(xs)) => xs.iter().for_each(|a| atom(a, &mut add)),
                Rhs::Move(p)
                | Rhs::Dyn {
                    copy: false,
                    place: p,
                }
                | Rhs::Widen {
                    copy: false,
                    place: p,
                } => add(&p.root),
                Rhs::Closure(c) => {
                    let taken = c.captures.iter().filter(|(v, ..)| *v != Conv::Let);
                    taken.for_each(|(_, n, _)| add(n));
                }
                Rhs::Atom(_)
                | Rhs::Proj(_)
                | Rhs::Copy(_)
                | Rhs::Dyn { .. }
                | Rhs::Widen { .. } => {}
            }
        }
        StmtKind::Jump { args, .. } => args.iter().for_each(|a| atom(a, &mut add)),
        StmtKind::With { handler, .. } => atom(handler, &mut add),
        StmtKind::Become(c) => call(c, &mut add),
        StmtKind::Drop(d) => add(&d.name),
        StmtKind::Reuse { name, .. } => add(name),
        StmtKind::Asm { operands, .. } => {
            for o in operands {
                if let AsmOperand::Reg { value, .. } = o {
                    atom(value, &mut add);
                }
            }
        }
        _ => {}
    }
    for b in bindings::children(s) {
        b.stmts.iter().for_each(|s| changes(s, out));
    }
}

/// Whether a loop in `stmts` has the label `l`.
fn labels<'s>(mut stmts: impl Iterator<Item = &'s Stmt>, l: &Name) -> bool {
    stmts.any(|s| {
        matches!(&s.kind, StmtKind::Loop { label, .. } if label == l)
            || (bindings::children(s).into_iter()).any(|b| labels(b.stmts.iter(), l))
    })
}

/// The `break` and `continue` of loop `from` in `s`, of loop `to`.
fn relabel(s: &mut Stmt, from: &Name, to: &Name) {
    match &mut s.kind {
        StmtKind::Break { label, .. } | StmtKind::Continue { label } if label == from => {
            label.clone_from(to);
        }
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            (then.stmts.iter_mut())
                .chain(els.iter_mut().flat_map(|b| &mut b.stmts))
                .for_each(|s| relabel(s, from, to));
        }
        StmtKind::Match { arms, .. } => {
            (arms.iter_mut().flat_map(|(_, b)| &mut b.stmts)).for_each(|s| relabel(s, from, to));
        }
        StmtKind::Loop { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::Deadline { body, .. }
        | StmtKind::Unsafe(body) => body.stmts.iter_mut().for_each(|s| relabel(s, from, to)),
        StmtKind::Par { blocks, .. } => {
            (blocks.iter_mut().flat_map(|b| &mut b.stmts)).for_each(|s| relabel(s, from, to));
        }
        _ => {}
    }
}
