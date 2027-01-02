//! R340: a value enters a refined type `{x: T | p}` only where `p` holds, in every build mode.
//! Where a value of `T` stands at such a type (a `let`, an assignment, a field, an argument, a
//! `ret`, a jump), a call of a generated function whose `requires` is `p` comes before it, so
//! each backend checks it as it checks any `requires`, and a false one panics with kind
//! `contract`. A value whose own type is the refined one is not checked again. The result has the
//! base in place of each refined type.

mod decode;
mod erase;

use std::collections::HashMap;

use yan_core::ast::*;
use yan_core::bindings::{self, Site};
use yan_core::facts::{Body, Decl, decls};
use yan_core::subst;
use yan_diag::Span;

use crate::Error;
use crate::generated::Names;

/// `m` with the checks, or `None` when it has no refined type.
pub(crate) fn checked(m: &Module) -> Result<Option<Module>, Error> {
    if !m.items.iter().any(item_refined) {
        return Ok(None);
    }
    // An `inout` argument that is part of a refined value goes back into it by an assignment.
    let (m, _) = yan_core::lent::unlend(m);
    let m = &*m;
    let mut out = m.clone();
    let mut decls = decls(&m.items);
    for it in &m.items {
        if let ItemKind::Newtype(n) = &it.kind
            && let Some(pred) = &n.pred
            && let Some(d) = decls.get_mut(&n.path.join("."))
        {
            // The clause of a Core newtype reads its value as `value`.
            d.body = Body::Newtype(Type::Refined {
                name: "value".into(),
                ty: Box::new(n.ty.clone()),
                pred: pred.clone(),
            });
        }
    }
    let mut p = Pass {
        m,
        decls,
        fns: m.items.iter().filter_map(function).collect(),
        names: Names::new(m),
        made: Vec::new(),
        items: Vec::new(),
        left: Vec::new(),
        decoders: decode::Decoders::default(),
    };
    for it in &m.items {
        if let ItemKind::Fn(f) = &it.kind {
            p.tool(f, &it.attrs)?;
        }
    }
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(Inst { def: f, .. }) => {
                p.function(f)?
            }
            ItemKind::Impl(i) => i.fns.iter_mut().try_for_each(|f| p.function(f))?,
            ItemKind::Trait(t) => {
                for f in t.derived.iter_mut().flatten() {
                    p.function(f)?;
                }
            }
            ItemKind::Test(t) => p.block(&mut t.body, &mut Scope::default())?,
            _ => {}
        }
    }
    out.items.append(&mut p.items);
    out.items.append(&mut p.decoder_items()?);
    erase::module(&mut out);
    Ok(Some(out))
}

fn function(it: &Item) -> Option<(String, FnDef)> {
    let f = match &it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(Inst { def: f, .. }) => f,
        _ => return None,
    };
    let sig = FnDef {
        body: None,
        contracts: Vec::new(),
        ..f.clone()
    };
    Some((f.path.join("."), sig))
}

/// Whether a type that `it` writes holds a refined one.
fn item_refined(it: &Item) -> bool {
    let fields = |fs: &[Field]| fs.iter().any(|f| refined(&f.ty));
    match &it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(Inst { def: f, .. }) => fn_refined(f),
        ItemKind::Impl(i) => i.fns.iter().any(fn_refined),
        ItemKind::Trait(t) => t
            .sigs
            .iter()
            .chain(t.derived.iter().flatten())
            .any(fn_refined),
        ItemKind::Record(r) => fields(&r.fields),
        ItemKind::Sum(s) => s
            .variants
            .iter()
            .filter_map(|v| v.fields.as_deref())
            .any(fields),
        ItemKind::Newtype(n) => n.pred.is_some() || refined(&n.ty),
        ItemKind::Const(c) => refined(&c.ty),
        ItemKind::Lazy(l) => refined(&l.ty),
        ItemKind::Test(t) => block_refined(&t.body),
        _ => false,
    }
}

fn fn_refined(f: &FnDef) -> bool {
    params_refined(&f.params) || refined(&f.ret) || f.body.as_ref().is_some_and(block_refined)
}

fn params_refined(ps: &[Param]) -> bool {
    ps.iter()
        .any(|p| matches!(p, Param::Value { ty, .. } if refined(ty)))
}

fn block_refined(b: &Block) -> bool {
    let rhs = |r: &Rhs| match r {
        Rhs::Closure(c) => params_refined(&c.params) || refined(&c.ret) || block_refined(&c.body),
        Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => c.targs.iter().any(targ),
        Rhs::Ctor(Ctor::Named { targs, .. }) => targs.iter().any(targ),
        _ => false,
    };
    b.stmts.iter().any(|s| {
        (match &s.kind {
            StmtKind::Let { ty, rhs: r, .. } => refined(ty) || rhs(r),
            StmtKind::Assign { rhs: r, .. } | StmtKind::Rhs(r) => rhs(r),
            StmtKind::Jp { params, .. } => params_refined(params),
            StmtKind::Become(c) => c.targs.iter().any(targ),
            _ => false,
        }) || bindings::children(s).into_iter().any(block_refined)
    })
}

fn targ(a: &TArg) -> bool {
    matches!(a, TArg::Type(t) if refined(t))
}

/// Whether `t` is or holds a refined type.
fn refined(t: &Type) -> bool {
    match t {
        Type::Refined { .. } => true,
        Type::Named(n) | Type::Dyn(n) => n.args.iter().any(targ),
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(refined),
        Type::Fn(f) => f.params.iter().any(|(_, t)| refined(t)) || refined(&f.ret),
    }
}

/// Whether `a` is the refined type `b`: the one text, since two places write its predicate.
fn same(a: Option<&Type>, b: &Type) -> bool {
    let refined = |t: &Type| matches!(t, Type::Refined { .. });
    a.is_some_and(|a| refined(a) && refined(b) && yan_core::type_text(a) == yan_core::type_text(b))
}

fn unsupported(id: &str) -> Error {
    Error::Unsupported(yan_diag::message(id, &[]))
}

#[derive(Clone, Default)]
struct Scope {
    /// The declared type of each binding whose type the source gives.
    env: HashMap<Name, Type>,
    /// The parameters of each join point in scope.
    jps: HashMap<Name, Vec<Param>>,
    ret: Option<Type>,
}

struct Pass<'a> {
    m: &'a Module,
    decls: HashMap<String, Decl>,
    fns: HashMap<String, FnDef>,
    names: Names,
    /// The check made for each refined type, by the type's text.
    made: Vec<(String, Path)>,
    items: Vec<Item>,
    /// The checks that follow the call being walked, of what it leaves in its `inout` arguments.
    left: Vec<Stmt>,
    decoders: decode::Decoders,
}

fn bind_params(s: &mut Scope, ps: &[Param]) {
    for p in ps {
        if let Param::Value { name, ty, .. } = p {
            s.env.insert(name.clone(), ty.clone());
        }
    }
}

/// Forgets the type of each name `p` may bind.
fn unbind(p: &Pat, env: &mut HashMap<Name, Type>) {
    match p {
        Pat::Bind(n) => {
            env.remove(n);
        }
        Pat::Ctor { fields, .. } => {
            let fields = fields.iter().flat_map(|(fs, _)| fs);
            fields.for_each(|(_, p)| unbind(p, env));
        }
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| unbind(p, env)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| unbind(p, env));
            if let Some(Some(n)) = rest {
                env.remove(n);
            }
        }
        Pat::Wild | Pat::Lit(_) | Pat::Range(..) => {}
    }
}

fn unbind_all(b: &Block, env: &mut HashMap<Name, Type>) {
    for s in &b.stmts {
        if let StmtKind::Let { pat, .. } = &s.kind {
            unbind(pat, env);
        }
        for c in bindings::children(s) {
            unbind_all(c, env);
        }
    }
}

impl Pass<'_> {
    fn function(&mut self, f: &mut FnDef) -> Result<(), Error> {
        let mut s = Scope {
            ret: Some(f.ret.clone()),
            ..Scope::default()
        };
        bind_params(&mut s, &f.params);
        match &mut f.body {
            Some(b) => self.block(b, &mut s),
            None => Ok(()),
        }
    }

    fn block(&mut self, b: &mut Block, s: &mut Scope) -> Result<(), Error> {
        for st in &b.stmts {
            if let StmtKind::Jp { name, params, .. } = &st.kind {
                s.jps.insert(name.clone(), params.clone());
            }
        }
        let mut out = Vec::with_capacity(b.stmts.len());
        for mut st in std::mem::take(&mut b.stmts) {
            let mut after = Vec::new();
            self.stmt(&mut st, s, &mut out, &mut after)?;
            out.push(st);
            out.append(&mut after);
            out.append(&mut self.left);
        }
        b.stmts = out;
        Ok(())
    }

    fn stmt(
        &mut self,
        st: &mut Stmt,
        s: &mut Scope,
        before: &mut Vec<Stmt>,
        after: &mut Vec<Stmt>,
    ) -> Result<(), Error> {
        let at = st.span;
        match &mut st.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                self.rhs(rhs, Some(ty), s, at, before)?;
                match (&*pat, &*ty) {
                    (_, Type::Refined { .. }) if same(self.rhs_ty(rhs, s).as_ref(), ty) => {}
                    (_, Type::Refined { .. }) if let Rhs::Atom(a) = rhs => {
                        self.enter(a, ty, s, at, before);
                    }
                    (Pat::Bind(n), Type::Refined { .. }) => {
                        let mut new = s.clone();
                        new.env.remove(n);
                        self.enter(&Atom::Name(n.clone(), at), ty, &new, at, after);
                    }
                    (_, Type::Refined { .. }) => return Err(unsupported("refined.pattern")),
                    _ => {}
                }
                let env = &mut s.env;
                bindings::bind(self.m, pat, ty, Site::Let, &mut |n, t| {
                    env.insert(n.clone(), t.clone());
                });
            }
            StmtKind::Assign { place, rhs, .. } => {
                let ty = self.place_ty(place, s);
                self.rhs(rhs, ty.as_ref(), s, at, before)?;
                if let Some((k, whole)) = self.around(place, s) {
                    return self.write_inside(place, k, &whole, (rhs, ty), s, at, before);
                }
                let Some(t @ Type::Refined { ty: base, .. }) = &ty else {
                    return Ok(());
                };
                if same(self.rhs_ty(rhs, s).as_ref(), t) {
                    return Ok(());
                }
                // A name is checked where it is; a second one for it would be a view of what a
                // write back of a lent part assigns, and hold the value as moved after it.
                let named = match rhs {
                    Rhs::Atom(a) => Some(a.clone()),
                    Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) if p.projs.is_empty() => {
                        Some(Atom::Name(p.root.clone(), p.root_span))
                    }
                    _ => None,
                };
                let a = named.unwrap_or_else(|| {
                    let n = self.names.fresh("_r", 1);
                    let bound = StmtKind::Let {
                        mutable: false,
                        pat: Pat::Bind(n.clone()),
                        pat_span: at,
                        ty: (**base).clone(),
                        rhs: std::mem::replace(rhs, Rhs::Atom(Atom::Name(n.clone(), at))),
                        rhs_span: at,
                    };
                    before.push(Stmt {
                        kind: bound,
                        span: at,
                    });
                    Atom::Name(n, at)
                });
                self.enter(&a, t, s, at, before);
            }
            StmtKind::Rhs(r) => self.rhs(r, None, s, at, before)?,
            StmtKind::Ret(a) => {
                if let Some(t) = s.ret.clone() {
                    self.enter(a, &t, s, at, before);
                }
            }
            StmtKind::Become(c) => {
                self.decoded(c)?;
                self.leaving(c, s, at, before)?;
            }
            StmtKind::Jump { name, args } => {
                let params = s.jps.get(name).cloned().unwrap_or_default();
                for (a, p) in args.iter().zip(&params) {
                    if let Param::Value { ty, .. } = p {
                        self.enter(a, ty, s, at, before);
                    }
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let ty = self.atom_ty(scrutinee, s);
                for (p, b) in arms {
                    let mut inner = s.clone();
                    unbind(p, &mut inner.env);
                    if let Some(t) = &ty {
                        let env = &mut inner.env;
                        bindings::bind(self.m, p, t, Site::Test, &mut |n, t| {
                            env.insert(n.clone(), t.clone());
                        });
                    }
                    self.block(b, &mut inner)?;
                }
            }
            StmtKind::Jp { params, body, .. } => {
                let mut inner = s.clone();
                bind_params(&mut inner, params);
                self.block(body, &mut inner)?;
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                for b in std::iter::once(then).chain(els) {
                    self.block(b, &mut s.clone())?;
                }
            }
            StmtKind::ComptimeFor { name, ty, body, .. } => {
                let mut inner = s.clone();
                inner.env.insert(name.clone(), ty.clone());
                self.block(body, &mut inner)?;
            }
            StmtKind::Loop { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => self.block(body, &mut s.clone())?,
            StmtKind::Par { blocks, .. } => {
                for b in &mut *blocks {
                    self.block(b, &mut s.clone())?;
                }
                // What a branch binds is in scope after the `par` (R427), with no type here.
                for b in blocks.iter() {
                    unbind_all(b, &mut s.env);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// How much of `p` leads to the outermost refined value that it is a part of, with its type.
    fn around(&self, p: &Place, s: &Scope) -> Option<(usize, Type)> {
        (0..p.projs.len()).find_map(|k| {
            let prefix = Place {
                projs: p.projs[..k].to_vec(),
                ..p.clone()
            };
            let t = self.place_ty(&prefix, s)?;
            matches!(t, Type::Refined { .. }).then_some((k, t))
        })
    }

    /// `p = r` where the first `k` parts of `p` lead to a refined value: it is taken out, written
    /// and put back, so its predicate is checked of the value as written.
    #[allow(clippy::too_many_arguments)]
    fn write_inside(
        &mut self,
        p: &mut Place,
        k: usize,
        whole: &Type,
        (r, ty): (&mut Rhs, Option<Type>),
        s: &Scope,
        at: Span,
        before: &mut Vec<Stmt>,
    ) -> Result<(), Error> {
        let (Some(ty), Type::Refined { ty: base, .. }) = (ty, whole) else {
            return Err(unsupported("refined.part"));
        };
        let root = |n: &Name, projs: Vec<Proj>| Place {
            root: n.clone(),
            root_span: at,
            projs,
        };
        let binding = |mutable, n: &Name, ty: Type, rhs: Rhs| Stmt {
            kind: StmtKind::Let {
                mutable,
                pat: Pat::Bind(n.clone()),
                pat_span: at,
                ty,
                rhs,
                rhs_span: at,
            },
            span: at,
        };
        let rest = p.projs.split_off(k);
        let (new, held) = (self.names.fresh("_r", 1), self.names.fresh("_r", 1));
        let value = std::mem::replace(r, Rhs::Move(root(&held, Vec::new())));
        before.push(binding(false, &new, ty.clone(), value));
        before.push(binding(true, &held, (**base).clone(), Rhs::Move(p.clone())));
        let mut inner = s.clone();
        inner.env.insert(held.clone(), (**base).clone());
        inner.env.insert(new.clone(), ty);
        let mut write = Stmt {
            kind: StmtKind::Assign {
                place: root(&held, rest),
                moved: Vec::new(),
                rhs: Rhs::Move(root(&new, Vec::new())),
                rhs_span: at,
            },
            span: at,
        };
        // A refined value inside this one is written the same way.
        self.stmt(&mut write, &mut inner, before, &mut Vec::new())?;
        before.push(write);
        self.enter(&Atom::Name(held, at), whole, &inner, at, before);
        Ok(())
    }

    /// The checks inside `r`, a value that `want` is declared for.
    fn rhs(
        &mut self,
        r: &mut Rhs,
        want: Option<&Type>,
        s: &Scope,
        at: Span,
        before: &mut Vec<Stmt>,
    ) -> Result<(), Error> {
        if let Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } = r {
            self.decoded(c)?;
        }
        match r {
            Rhs::Call(c) | Rhs::Try(c) => self.call(c, s, at, before)?,
            Rhs::Propagate { call: c, .. } => self.leaving(c, s, at, before)?,
            Rhs::Ctor(c) => {
                for (a, t) in self.fields(c, want) {
                    self.enter(&a, &t, s, at, before);
                }
            }
            Rhs::Closure(c) => {
                let mut inner = s.clone();
                inner.jps.clear();
                inner.ret = Some(c.ret.clone());
                bind_params(&mut inner, &c.params);
                self.block(&mut c.body, &mut inner)?;
            }
            _ => {}
        }
        Ok(())
    }

    /// Each value that `c` takes with the type of its field, where that is refined.
    fn fields(&self, c: &Ctor, want: Option<&Type>) -> Vec<(Atom, Type)> {
        let named = |t: Option<&Type>| match t {
            Some(Type::Named(n)) => n.args.clone(),
            _ => Vec::new(),
        };
        let types: Vec<Type> = match c {
            Ctor::Tuple(_) => match want {
                Some(Type::Tuple(ts)) => ts.clone(),
                _ => return Vec::new(),
            },
            Ctor::Named {
                path,
                targs,
                fields,
            } => {
                let args = match targs.is_empty() {
                    true => named(want),
                    false => targs.clone(),
                };
                let arg = |k: usize| match args.get(k) {
                    Some(TArg::Type(t)) => vec![t.clone()],
                    _ => Vec::new(),
                };
                let at = |fs: Vec<(Name, Type)>| {
                    let ty = |n: &Name| fs.iter().find(|(f, _)| f == n).map(|(_, t)| t.clone());
                    let unit = || Type::Tuple(Vec::new());
                    fields
                        .iter()
                        .map(|(n, _)| ty(n).unwrap_or_else(unit))
                        .collect()
                };
                match (self.ctor_fields(path, &args), path.join(".").as_str()) {
                    (Some(fs), _) => at(fs),
                    (None, "Some" | "Ok") => arg(0),
                    (None, "Err") => arg(1),
                    _ => return Vec::new(),
                }
            }
        };
        types
            .into_iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, Type::Refined { .. }))
            .map(|(k, t)| (c.atom(k).clone(), t))
            .collect()
    }

    fn ctor_fields(&self, path: &Path, args: &[TArg]) -> Option<Vec<(Name, Type)>> {
        if let Some(d) = self.decls.get(&path.join(".")) {
            return match d.at(args) {
                Body::Record(fs) => Some(fs),
                Body::Newtype(t) => Some(vec![("value".to_owned(), t)]),
                _ => None,
            };
        }
        let (name, sum) = path.split_last()?;
        let sum = sum.join(".");
        self.decls.iter().find_map(|(n, d)| match d.at(args) {
            Body::Sum(vs) if sum.is_empty() || *n == sum => {
                vs.into_iter().find(|(v, _)| v == name).map(|(_, fs)| fs)
            }
            _ => None,
        })
    }

    /// [`Self::call`] of a call after which no statement may run.
    fn leaving(
        &mut self,
        c: &Call,
        s: &Scope,
        at: Span,
        before: &mut Vec<Stmt>,
    ) -> Result<(), Error> {
        self.call(c, s, at, before)?;
        match self.left.is_empty() {
            true => Ok(()),
            false => Err(unsupported("refined.inout")),
        }
    }

    fn call(&mut self, c: &Call, s: &Scope, at: Span, before: &mut Vec<Stmt>) -> Result<(), Error> {
        let name = c.path.join(".");
        let params: Vec<(Conv, Type)> = if let Some(Type::Fn(f)) = s.env.get(&name) {
            f.params.clone()
        } else if let Some(f) = self.fns.get(&name) {
            (f.params.iter())
                .map(|p| match p {
                    Param::Value { conv, ty, .. } => {
                        (*conv, subst::apply(ty, &f.tparams, &c.targs))
                    }
                    Param::Cap { .. } => (Conv::Let, Type::Tuple(Vec::new())),
                })
                .collect()
        } else if c.targs.iter().any(targ) {
            return Err(unsupported("refined.type_argument"));
        } else {
            let lent = |a: &Arg| matches!(a, Arg::Value(Conv::Inout, ..) | Arg::Place(..));
            let conv = |a| if lent(a) { Conv::Inout } else { Conv::Let };
            // A std function takes a value at the base of its type.
            let base = || Type::Tuple(Vec::new());
            c.args.iter().map(|a| (conv(a), base())).collect()
        };
        for (a, (conv, want)) in c.args.iter().zip(&params) {
            let (from, atom) = match a {
                Arg::Value(_, a, _) => (self.atom_ty(a, s), Some(a)),
                Arg::Place(p, _) => (self.place_ty(p, s), None),
                Arg::Cap(..) => continue,
            };
            // What the callee leaves in the argument enters its type again.
            if *conv == Conv::Inout
                && let Some(t @ Type::Refined { .. }) = &from
                && !same(Some(t), want)
            {
                let Some(Atom::Name(n, _)) = atom else {
                    return Err(unsupported("refined.inout"));
                };
                let mut unknown = s.clone();
                unknown.env.remove(n);
                let mut left = Vec::new();
                self.enter(&Atom::Name(n.clone(), at), t, &unknown, at, &mut left);
                self.left.append(&mut left);
            }
            if let Some(atom) = atom {
                self.enter(atom, want, s, at, before);
            }
        }
        Ok(())
    }

    /// Checks `a` ahead of where it stands at type `t`, unless its own type is `t`.
    fn enter(&mut self, a: &Atom, t: &Type, s: &Scope, at: Span, out: &mut Vec<Stmt>) {
        let Type::Refined { ty, .. } = t else { return };
        if same(self.atom_ty(a, s).as_ref(), t) {
            return;
        }
        // Of `{x: {y: T | p} | q}`, `p` holds first.
        self.enter(a, ty, s, at, out);
        let call = Call {
            path: self.check(t),
            span: at,
            targs: Vec::new(),
            args: vec![Arg::Value(Conv::Let, a.clone(), at)],
        };
        out.push(Stmt {
            kind: StmtKind::Rhs(Rhs::Call(call)),
            span: at,
        });
    }

    /// The function that checks refined type `t`.
    fn check(&mut self, t: &Type) -> Path {
        let key = yan_core::type_text(t);
        if let Some((_, p)) = self.made.iter().find(|(k, _)| *k == key) {
            return p.clone();
        }
        let Type::Refined { name, ty, pred } = t else {
            unreachable!("only a refined type has a check")
        };
        // Its place is the predicate's; the caller's frame has the place of the value.
        let at = match pred {
            Expr::Call(c) => c.span,
            Expr::Atom(a) => a.span(),
        };
        // It is in the module of the predicate's function, whose file its place is in.
        let mut path = match pred {
            Expr::Call(c) if self.fns.contains_key(&c.path.join(".")) => {
                c.path[..c.path.len() - 1].to_vec()
            }
            _ => Vec::new(),
        };
        path.push(self.names.fresh("__refined_", 1));
        self.items.push(Item {
            attrs: Vec::new(),
            kind: ItemKind::Fn(FnDef {
                vis: Vis::Private,
                is_unsafe: false,
                path: path.clone(),
                name_span: at,
                tparams: Vec::new(),
                params: vec![Param::Value {
                    comptime: false,
                    conv: Conv::Let,
                    name: name.clone(),
                    ty: (**ty).clone(),
                }],
                ret: Type::Named(Named {
                    path: vec!["Unit".into()],
                    args: Vec::new(),
                }),
                from: Vec::new(),
                fail: None,
                contracts: vec![Contract::Requires(pred.clone())],
                body: Some(Block {
                    stmts: vec![Stmt {
                        kind: StmtKind::Ret(Atom::Lit(Literal::Unit, at)),
                        span: at,
                    }],
                }),
            }),
            span: at,
        });
        self.made.push((key, path.clone()));
        path
    }

    fn atom_ty(&self, a: &Atom, s: &Scope) -> Option<Type> {
        match a {
            Atom::Name(n, _) => s.env.get(n).cloned(),
            Atom::Lit(..) => None,
        }
    }

    fn rhs_ty(&self, r: &Rhs, s: &Scope) -> Option<Type> {
        match r {
            Rhs::Atom(a) => self.atom_ty(a, s),
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => self.place_ty(p, s),
            Rhs::Call(c) | Rhs::Propagate { call: c, .. } => {
                let name = c.path.join(".");
                match (s.env.get(&name), self.fns.get(&name)) {
                    (Some(Type::Fn(f)), _) => Some((*f.ret).clone()),
                    (None, Some(f)) => Some(subst::apply(&f.ret, &f.tparams, &c.targs)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn place_ty(&self, p: &Place, s: &Scope) -> Option<Type> {
        let mut t = s.env.get(&p.root)?.clone();
        for step in &p.projs {
            while let Type::Refined { ty, .. } = t {
                t = *ty;
            }
            t = match (step, t) {
                (Proj::Field(f, _), Type::Tuple(ts)) => ts.get(f.parse::<usize>().ok()?)?.clone(),
                (Proj::Field(f, _), Type::Named(n)) => {
                    let fs = self.ctor_fields(&n.path, &n.args)?;
                    fs.into_iter().find(|(g, _)| g == f)?.1
                }
                (Proj::Index(_), Type::Named(n)) => match n.args.last()? {
                    TArg::Type(t) => t.clone(),
                    TArg::Nat(_) => return None,
                },
                (Proj::Entry(..), Type::Named(n)) => yan_core::lent::entry_ty(&n)?.1.clone(),
                _ => return None,
            };
        }
        Some(t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const POS: &str = "{v: i64 | gt_i64(let v, let 0)}";

    fn check(body: &str) -> Result<String, Error> {
        let src = format!(
            "module t\n\nfn need(let n: {POS}) -> i64 {{\n ret n\n}}\n\nfn bump(inout n: i64) -> Unit {{\n \
             n = sub_checked_i64(let n, let 9)\n ret ()\n}}\n\nfn f(let n: i64) -> {POS} {{\n{body}\n}}\n"
        );
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let out = checked(&m.expect("parses"))?.expect("holds a refined type");
        let text = yan_core::print(&out);
        assert!(!text.contains(" | "), "{text}");
        let at = text.find("fn f(").expect("a function `f`");
        Ok(text[at..].split("\n}\n").next().unwrap().to_owned())
    }

    #[test]
    fn a_value_is_checked_once_where_it_enters() {
        let text = check(&format!(
            " let a: {POS} = n\n let b: i64 = need(let a)\n let c: i64 = need(let b)\n ret a"
        ));
        let text = text.expect("is supported");
        let calls = text.matches("__refined_1(let n)").count();
        assert_eq!(calls, 1, "{text}");
        assert_eq!(text.matches("__refined_1(let b)").count(), 1, "{text}");
        assert_eq!(text.matches("__refined_").count(), 2, "{text}");
    }

    #[test]
    fn what_a_callee_leaves_in_a_refined_binding_is_checked_after_the_call() {
        let text = check(&format!(" var a: {POS} = n\n bump(inout a)\n ret a"));
        let text = text.expect("is supported");
        let call = text.find("bump(inout a)").expect("the call");
        assert!(text[call..].contains("__refined_1(let a)"), "{text}");
    }

    #[test]
    fn a_binding_that_hides_a_refined_one_is_checked() {
        let text = check(&format!(
            " let a: {POS} = n\n if true {{\n  let a: i64 = 0\n  ret a\n }}\n ret a"
        ));
        let text = text.expect("is supported");
        assert_eq!(text.matches("__refined_1(let a)").count(), 1, "{text}");
    }
}
