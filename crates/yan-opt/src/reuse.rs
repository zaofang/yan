//! Reuse analysis (5.3 step 3). `let x = V{..}` in a block that then drops a local `l` of the same
//! type, whose variant is known there ([`yan_check::known`]) and whose owning fields have all
//! moved, becomes `reuse l as V{..}`: the new value takes the blocks of the old one. `x` is `l`
//! from there on, and the drop of `l` is gone. An owning field that has not moved is dropped
//! first, as a local of its own.
//!
//! The drop runs at the constructor then, before what stood between them. That shows nowhere
//! (R385) when no field is left to drop; with one left, only statements that read no memory and
//! run no `drop` body may stand between.
//!
//! Only a sum that holds its own type again has its fields in blocks (5.1), so only such a type
//! is asked about. A field that is left and has parts that moved is not handled: its `drop`
//! would need a list of them, and a name.

use std::collections::{HashMap, HashSet};

use yan_check::known::Variants;
use yan_check::own::{self, View, Views};
use yan_core::ast::*;

use crate::drops::rhs_mut;
use crate::generated::Names;
use crate::unshadow::Ren;

pub(crate) fn module(m: Module) -> Module {
    let known = yan_check::known::variants(&m);
    if known.is_empty() {
        return m;
    }
    let mut out = m.clone();
    let copy = own::ctors(&m.items);
    let mut r = Reuse {
        m: &m,
        known,
        variants: copy.variants().clone(),
        copy,
        obs: own::Observable::new(&m),
        names: Names::new(&m),
        recursive: HashMap::new(),
        views: Views::new(),
        tys: HashMap::new(),
        arms: Vec::new(),
    };
    for (new, old) in out.items.iter_mut().zip(&m.items) {
        match (&mut new.kind, &old.kind) {
            (
                ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }),
                ItemKind::Fn(o) | ItemKind::Inst(Inst { def: o, .. }),
            ) => r.func(f, o),
            (ItemKind::Impl(i), ItemKind::Impl(o)) => {
                i.fns.iter_mut().zip(&o.fns).for_each(|(f, o)| r.func(f, o));
            }
            (ItemKind::Test(t), ItemKind::Test(o)) => {
                r.views.clear();
                r.tys.clear();
                t.body = r.body(&[], &o.body);
            }
            _ => {}
        }
    }
    out
}

/// A `match` arm the walk is in.
struct Arm<'m> {
    scrutinee: &'m Name,
    pat: &'m Pat,
    /// The fields its pattern shall name too, each with the name.
    binds: Vec<(Name, Name)>,
}

struct Reuse<'m> {
    m: &'m Module,
    known: Variants,
    variants: HashSet<Name>,
    copy: own::Ctors,
    obs: own::Observable,
    names: Names,
    /// Whether the sum of each name seen so far holds itself again.
    recursive: HashMap<Name, bool>,
    views: Views,
    tys: HashMap<Name, Type>,
    arms: Vec<Arm<'m>>,
}

/// `let x = ctor` at the start of some statements, where the drop of `l` at `drop` among them
/// gives its blocks to it.
struct Plan<'m> {
    x: &'m Name,
    ctor: &'m Ctor,
    l: &'m Name,
    drop: usize,
    /// The fields of `l` to drop first: each with the name of its view.
    left: Vec<(Name, Type)>,
}

impl<'m> Reuse<'m> {
    fn func(&mut self, new: &mut FnDef, old: &'m FnDef) {
        self.views.clear();
        self.tys.clear();
        new.body = old.body.as_ref().map(|b| self.body(&old.params, b));
    }

    /// The body of a function or closure, which shares the names of what it captures.
    fn body(&mut self, params: &[Param], b: &'m Block) -> Block {
        let arms = std::mem::take(&mut self.arms);
        self.params(params);
        let b = self.block(b);
        self.arms = arms;
        b
    }

    fn params(&mut self, params: &[Param]) {
        for p in params {
            if let Param::Value { name, ty, .. } = p {
                self.tys.insert(name.clone(), ty.clone());
                self.views.remove(name);
            }
        }
    }

    fn block(&mut self, b: &'m Block) -> Block {
        let mut out: Vec<Stmt> = Vec::with_capacity(b.stmts.len());
        let mut renames = Vec::new();
        let mut gone = HashSet::new();
        for (i, s) in b.stmts.iter().enumerate() {
            if gone.contains(&i) {
                continue;
            }
            let Some(p) = self.plan(&b.stmts[i..], |k| gone.contains(&(i + k))) else {
                out.push(self.stmt(s));
                continue;
            };
            self.note(s);
            let at = s.span;
            for (n, ty) in p.left {
                let d = self.names.fresh("_r", 1);
                out.push(Stmt {
                    kind: StmtKind::Let {
                        mutable: false,
                        pat: Pat::Bind(d.clone()),
                        pat_span: at,
                        ty,
                        rhs: Rhs::Move(Place {
                            root: n,
                            root_span: at,
                            projs: Vec::new(),
                        }),
                        rhs_span: at,
                    },
                    span: at,
                });
                out.push(Stmt {
                    kind: StmtKind::Drop(d.into()),
                    span: at,
                });
            }
            out.push(Stmt {
                kind: StmtKind::Reuse {
                    name: p.l.clone(),
                    ctor: p.ctor.clone(),
                },
                span: at,
            });
            gone.insert(i + p.drop);
            renames.push((out.len(), p.x, p.l));
        }
        // The last first: what it names may have a new name itself.
        for (from, x, l) in renames.into_iter().rev() {
            let variant = self.variants.contains(x);
            let (x, y) = (x.clone(), l.clone());
            let ren = Ren { x, y, variant };
            out[from..].iter_mut().for_each(|s| ren.stmt(&mut s.kind));
            // `l = move x` gave `l` the value it holds now.
            let mut rest = out.split_off(from);
            rest.retain(|s| !gives_itself(&s.kind, l));
            out.append(&mut rest);
        }
        Block { stmts: out }
    }

    fn stmt(&mut self, s: &'m Stmt) -> Stmt {
        let mut new = s.clone();
        match (&mut new.kind, &s.kind) {
            (StmtKind::Match { arms, .. }, StmtKind::Match { scrutinee, arms: o }) => {
                for ((pat, body), (p, b)) in arms.iter_mut().zip(o) {
                    (*pat, *body) = self.arm(scrutinee, p, b);
                }
            }
            (
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. },
                StmtKind::If {
                    then: t, els: e, ..
                }
                | StmtKind::ComptimeIf {
                    then: t, els: e, ..
                },
            ) => {
                *then = self.block(t);
                *els = e.as_ref().map(|e| self.block(e));
            }
            (
                StmtKind::Loop { body, .. }
                | StmtKind::ComptimeFor { body, .. }
                | StmtKind::With { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::Unsafe(body),
                StmtKind::Loop { body: o, .. }
                | StmtKind::ComptimeFor { body: o, .. }
                | StmtKind::With { body: o, .. }
                | StmtKind::Deadline { body: o, .. }
                | StmtKind::Unsafe(o),
            ) => *body = self.block(o),
            (
                StmtKind::Jp { body, .. },
                StmtKind::Jp {
                    params, body: o, ..
                },
            ) => {
                self.params(params);
                *body = self.block(o);
            }
            (StmtKind::Par { blocks, .. }, StmtKind::Par { blocks: o, .. }) => {
                // A branch is a task: a local of the one around it is not its own to reuse.
                let tys = std::mem::take(&mut self.tys);
                *blocks = o.iter().map(|b| self.block(b)).collect();
                self.tys = tys;
            }
            _ => {}
        }
        if let (Some(Rhs::Closure(c)), Some(Rhs::Closure(o))) =
            (rhs_mut(&mut new.kind), crate::owned::rhs_of(&s.kind))
        {
            c.body = self.body(&o.params, &o.body);
        }
        self.note(s);
        new
    }

    fn arm(&mut self, scrutinee: &'m Atom, p: &'m Pat, b: &'m Block) -> (Pat, Block) {
        let Atom::Name(x, _) = scrutinee else {
            return (p.clone(), self.block(b));
        };
        let base = own::scrutinee_view(&self.views, x);
        let bound = own::pat_views(p, &self.copy, self.tys.get(x), &base);
        let mut binders = Vec::new();
        own::pat_binders(p, &mut binders);
        for n in binders {
            self.views.remove(&n);
            self.tys.remove(&n);
        }
        self.views.extend(bound);
        self.arms.push(Arm {
            scrutinee: x,
            pat: p,
            binds: Vec::new(),
        });
        let body = self.block(b);
        let arm = self.arms.pop().expect("pushed");
        let mut pat = p.clone();
        if let Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } = &mut pat
        {
            for (f, n) in arm.binds {
                fs.retain(|(g, _)| *g != f);
                fs.push((f, Pat::Bind(n)));
            }
        }
        (pat, body)
    }

    /// What `s` binds.
    fn note(&mut self, s: &Stmt) {
        let StmtKind::Let { pat, ty, rhs, .. } = &s.kind else {
            return;
        };
        let Pat::Bind(x) = pat else { return };
        self.tys.insert(x.clone(), ty.clone());
        match rhs {
            Rhs::Proj(p) if !self.copy.is_copy(ty) => {
                let v = own::proj_view(&self.views, p);
                self.views.insert(x.clone(), v);
            }
            _ => drop(self.views.remove(x)),
        }
    }

    /// The plan for the first of `stmts`, which runs before the others; `gone` are those an
    /// earlier plan took.
    fn plan(&mut self, stmts: &'m [Stmt], gone: impl Fn(usize) -> bool) -> Option<Plan<'m>> {
        let (first, rest) = stmts.split_first()?;
        let StmtKind::Let {
            mutable: false,
            pat: Pat::Bind(x),
            ty,
            rhs: Rhs::Ctor(ctor @ Ctor::Named { path, .. }),
            ..
        } = &first.kind
        else {
            return None;
        };
        let Type::Named(sum) = ty else { return None };
        let v = path.last().filter(|v| self.variants.contains(*v))?;
        if !self.owns(sum, v) || self.obs.is_drop(ty) || !self.holds_itself(sum) {
            return None;
        }
        // A flag for what moves on some paths only guards the local it follows.
        if rest.first().is_some_and(is_flag) {
            return None;
        }
        for (k, s) in rest.iter().enumerate().filter(|(k, _)| !gone(k + 1)) {
            if let StmtKind::Drop(d) = &s.kind
                && self.tys.get(&d.name) == Some(ty)
                && let Some(old) = self.known.get(&std::ptr::from_ref(s)).cloned()
                && self.owns(sum, &old)
                && let Some(left) = self.left(sum, d, &old, &rest[..k])
                && self.last_use(x, &d.name, rest, k)
            {
                let l = &d.name;
                let left = left.into_iter().map(|(f, view, ty)| {
                    let n = view.unwrap_or_else(|| {
                        let n = self.names.fresh("_r", 1);
                        let arm = self.arms.iter_mut().rfind(|a| a.scrutinee == l);
                        let arm = arm.expect("`left` found it");
                        arm.binds.push((f, n.clone()));
                        n
                    });
                    (n, ty)
                });
                let left = left.collect();
                let drop = k + 1;
                return Some(Plan {
                    x,
                    ctor,
                    l,
                    drop,
                    left,
                });
            }
            if !falls_on(s) {
                return None;
            }
        }
        None
    }

    /// Whether variant `v` of `sum` has a field that owns something.
    fn owns(&self, sum: &Named, v: &str) -> bool {
        let fs = yan_core::bindings::variant_fields(self.m, sum, v);
        fs.is_some_and(|fs| fs.iter().any(|(_, t)| !self.copy.is_copy(t)))
    }

    /// Whether `sum` holds its own type again, behind whatever it takes.
    fn holds_itself(&mut self, sum: &Named) -> bool {
        let Some(name) = sum.path.last() else {
            return false;
        };
        if let Some(r) = self.recursive.get(name) {
            return *r;
        }
        let all = own::holders(self.m, HashSet::from([name.clone()]));
        let r = self.m.items.iter().any(|it| match &it.kind {
            ItemKind::Sum(s) if s.path.last() == Some(name) => (s.variants.iter())
                .flat_map(|v| v.fields.iter().flatten())
                .any(|f| own::mentions(&f.ty, &all)),
            _ => false,
        });
        self.recursive.insert(name.clone(), r);
        r
    }

    /// The fields of variant `v` of `d`'s local that are there when `d` drops it, each with the
    /// view that names it if one does and its type. `None` where the plan does not hold: a part
    /// that moved is not a whole field or is flagged, a field that is there has no name and its
    /// arm cannot give it one, or `between` could see it go early.
    fn left(
        &self,
        sum: &Named,
        d: &Dropped,
        v: &Name,
        between: &[Stmt],
    ) -> Option<Vec<(Name, Option<Name>, Type)>> {
        let mut moved = HashSet::new();
        for p in &d.except {
            match (p.path.as_slice(), &p.flag) {
                ([w, f], None) if w == v => moved.insert(f),
                _ => return None,
            };
        }
        let fs = yan_core::bindings::variant_fields(self.m, sum, v)?;
        let there = |(f, t): &(Name, Type)| !moved.contains(f) && !self.copy.is_copy(t);
        let left: Vec<_> = (fs.into_iter().filter(there))
            .map(|(f, t)| Some((f.clone(), self.named(&d.name, v, &f)?, t)))
            .collect::<Option<_>>()?;
        let hidden = left.iter().all(|(.., t)| !self.obs.of(t));
        let quiet = |s: &Stmt| match &s.kind {
            StmtKind::Let { rhs, .. } => matches!(rhs, Rhs::Ctor(_) | Rhs::Move(_) | Rhs::Atom(_)),
            StmtKind::Drop(o) => hidden && self.tys.get(&o.name).is_some_and(|t| !self.obs.of(t)),
            s => is_flag_write(s),
        };
        (left.is_empty() || between.iter().all(quiet)).then_some(left)
    }

    /// The view that names field `f` of variant `v` of local `l`, or `None` inside where the arm
    /// that `match`ed `l` can name it.
    fn named(&self, l: &Name, v: &Name, f: &Name) -> Option<Option<Name>> {
        let arm = self.arms.iter().rfind(|a| a.scrutinee == l)?;
        let Pat::Ctor { path, fields } = arm.pat else {
            return None;
        };
        let (fs, _) = fields.as_ref().filter(|_| path.last() == Some(v))?;
        if let Some((_, n)) = arm.binds.iter().find(|(g, _)| g == f) {
            return Some(Some(n.clone()));
        }
        match fs.iter().find(|(g, _)| g == f) {
            None | Some((_, Pat::Wild)) => Some(None),
            Some((_, Pat::Bind(n))) => {
                let at = View {
                    root: l.clone(),
                    path: vec![v.clone(), f.clone()],
                    elem: false,
                };
                (self.views.get(n) == Some(&at)).then(|| Some(n.clone()))
            }
            Some(_) => None,
        }
    }

    /// Whether nothing but the drop at `at` uses `l` or a part of it in `rest`, before a write
    /// gives `l` a new value; `x`, which takes the name `l`, has no use after that.
    fn last_use(&self, x: &Name, l: &Name, rest: &[Stmt], at: usize) -> bool {
        let of_l = |n: &Name| n == l || self.views.get(n).is_some_and(|v| v.root == *l);
        let mut over = false;
        for (k, s) in rest.iter().enumerate().filter(|(k, _)| *k != at) {
            let mut free = true;
            let mut see = |n: &Name| free &= if over { n != x } else { !of_l(n) };
            yan_core::reads::names(s, &mut see);
            if !free
                || dropped_with(s)
                    .iter()
                    .any(|n| if over { *n == x } else { of_l(n) })
            {
                return false;
            }
            let mut written = false;
            yan_check::known::writes(s, &mut |n| written |= n == l);
            if written && !over {
                let whole = matches!(&s.kind, StmtKind::Assign { place, .. }
                    if place.root == *l && place.projs.is_empty());
                if k < at || !whole {
                    return false;
                }
                over = true;
            }
        }
        true
    }
}

/// `l = move l`.
fn gives_itself(k: &StmtKind, l: &Name) -> bool {
    let whole = |p: &Place| p.root == *l && p.projs.is_empty();
    match k {
        StmtKind::Assign { place, rhs, .. } if whole(place) => match rhs {
            Rhs::Move(p) => whole(p),
            Rhs::Atom(Atom::Name(n, _)) => n == l,
            _ => false,
        },
        _ => false,
    }
}

/// The locals the drop lists in `s` name.
fn dropped_with(s: &Stmt) -> Vec<&Name> {
    let mut out = Vec::new();
    fn walk<'s>(s: &'s Stmt, out: &mut Vec<&'s Name>) {
        match crate::owned::rhs_of(&s.kind) {
            Some(Rhs::Propagate { drops, .. }) => out.extend(drops.iter().map(|d| &d.name)),
            Some(Rhs::Closure(c)) => c.body.stmts.iter().for_each(|s| walk(s, out)),
            _ => {}
        }
        for b in yan_core::bindings::children(s) {
            b.stmts.iter().for_each(|s| walk(s, out));
        }
    }
    walk(s, &mut out);
    out
}

/// `var _dN: bool = true`, a drop flag or a local that looks like one.
fn is_flag(s: &Stmt) -> bool {
    matches!(
        &s.kind,
        StmtKind::Let {
            mutable: true,
            rhs: Rhs::Atom(Atom::Lit(Literal::Bool(true), _)),
            ..
        }
    )
}

fn is_flag_write(k: &StmtKind) -> bool {
    matches!(
        k,
        StmtKind::Assign {
            rhs: Rhs::Atom(Atom::Lit(Literal::Bool(_), _)),
            ..
        }
    )
}

/// Whether the statement after `s` always runs next. A statement with blocks may leave, or may
/// be entered from elsewhere.
fn falls_on(s: &Stmt) -> bool {
    matches!(
        &s.kind,
        StmtKind::Let { .. }
            | StmtKind::Assign { .. }
            | StmtKind::Rhs(_)
            | StmtKind::Drop(_)
            | StmtKind::Assert(_)
    )
}

#[cfg(test)]
mod tests;
