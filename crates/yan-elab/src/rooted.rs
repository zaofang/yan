//! The program a run of one module of a unit executes (RFC 0187 D3): the unit's Yan Core seen
//! from that module as the root of its own closure. The unit lowers every item once, in its own
//! module's context (D2), so a run takes its items from it rather than elaborating its closure
//! again: the root's items keep their own names and lines, every other module's item is a copy,
//! named by its module and `PULLED` lines down as the root's own link copies it, and only what
//! the root reaches is kept.
//!
//! A unit whose stage 0 reflected on declarations (`meta.info`, an attribute application, a type
//! function, a derived block's loop over fields) has no such program: stage 0 reads a
//! declaration's name by its path in the unit, `m.T`, where the root's own closure reads `T`,
//! and keeps what it read though nothing names it after stage 0. A run of it elaborates its own
//! closure, as a unit that stops does (D4).

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

use yan_core::ast as y;
use yan_diag::Span;
use yan_surface::TriviaTable;

use crate::package::PULLED;

/// The program of a unit's module run as the root: its Yan Core, and for each of its items the
/// position of the unit's item it was made from.
#[derive(Clone, Debug, PartialEq)]
pub struct Rooted {
    pub module: y::Module,
    from: Vec<usize>,
}

impl Rooted {
    /// The trivia of the program, from `table`, the unit's trivia of `core`: each item's keyed by
    /// its identity in the program.
    pub fn trivia(&self, core: &y::Module, table: &TriviaTable) -> Result<TriviaTable, String> {
        let before = yan_core::hash::hash_module(core).map_err(|e| e.to_string())?;
        let after = yan_core::hash::hash_module(&self.module).map_err(|e| e.to_string())?;
        let keys: HashMap<String, String> = self
            .from
            .iter()
            .zip(&after)
            .map(|(&i, h)| (before[i].identity.to_string(), h.identity.to_string()))
            .collect();
        Ok(table.rekeyed(|key| keys.get(key).cloned()))
    }
}

/// The unit module `core`, whose modules `starts` holds as (dotted path, line offset, line count),
/// as the program of its module `k` run as the root, `stem` its file's stem; `None` when the
/// unit's stage 0 reflected on declarations.
pub fn rooted(
    core: &y::Module,
    starts: &[(String, u32, u32)],
    k: usize,
    stem: &str,
) -> Option<Rooted> {
    if reflects(core, starts) {
        return None;
    }
    let by_name: HashMap<String, usize> = core
        .items
        .iter()
        .enumerate()
        .flat_map(|(i, it)| defined(it).into_iter().map(move |p| (p.join("."), i)))
        .collect();
    // A name resolves to the item it names or of which it names a member: `m.Shape.Circle`
    // names `m.Shape`.
    let resolve = |n: &str| {
        let mut n = n;
        loop {
            if let Some(&i) = by_name.get(n) {
                return Some(i);
            }
            n = n.rsplit_once('.')?.0;
        }
    };
    let named = |t: &y::Named| resolve(&t.path.join("."));
    // The module of the unit an item is written in: a named item by its path, `m.f`, since a std
    // item keeps its own file's lines; an impl by its lines, when it names an item of a module.
    // A std item, a dependency's and a copy of an `ffi/` item have none.
    let of_path = |it: &y::Item| -> Option<usize> {
        let path = defined(it).first()?.join(".");
        if it.span.is_pulled() {
            return None;
        }
        starts
            .iter()
            .enumerate()
            .filter(|(_, (m, _, _))| {
                path.strip_prefix(m.as_str())
                    .is_some_and(|r| r.starts_with('.'))
            })
            .max_by_key(|(_, (m, _, _))| m.len())
            .map(|(j, _)| j)
    };
    let mut home: Vec<Option<usize>> = core.items.iter().map(of_path).collect();
    for (i, it) in core.items.iter().enumerate() {
        if let y::ItemKind::Impl(imp) = &it.kind {
            let ty = match &imp.for_ty {
                y::Type::Named(t) => named(t),
                _ => None,
            };
            let ours = [ty, named(&imp.trait_)]
                .into_iter()
                .flatten()
                .any(|t| home[t].is_some());
            if ours && !it.span.is_pulled() && !unplaced(it.span) {
                home[i] = module_at(starts, it.span.line);
            }
        }
    }
    let dotted = format!("{}.", starts[k].0);
    let own: HashSet<String> = core
        .items
        .iter()
        .zip(&home)
        .filter(|(_, h)| **h == Some(k))
        .flat_map(|(it, _)| defined(it))
        .filter_map(|p| {
            let full = p.join(".");
            let rest = full.strip_prefix(&dotted)?;
            rest.split('.').next().map(str::to_owned)
        })
        .collect();
    let prefix: Vec<String> = starts[k].0.split('.').map(str::to_owned).collect();
    let map = Map {
        starts,
        k,
        prefix: &prefix,
        dotted,
        own: &own,
        seen: RefCell::new(Vec::new()),
        moves: Cell::new(true),
    };
    let impls: Vec<(usize, Option<usize>, Option<usize>)> = core
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| match &it.kind {
            y::ItemKind::Impl(imp) => {
                let ty = match &imp.for_ty {
                    y::Type::Named(t) => named(t).filter(|&t| home[t].is_some()),
                    _ => None,
                };
                Some((i, ty, named(&imp.trait_)))
            }
            _ => None,
        })
        .collect();
    // What the root reaches: its own items, what they name, directly or through each other, and
    // each impl that comes with what is reached, as the root's link copies one: with its type,
    // or, for a type that is no module's, with its trait.
    let mut made: Vec<Option<y::Item>> = vec![None; core.items.len()];
    let mut work: Vec<usize> = (0..core.items.len())
        .filter(|&i| home[i] == Some(k))
        .collect();
    loop {
        while let Some(i) = work.pop() {
            if made[i].is_some() {
                continue;
            }
            let mut it = core.items[i].clone();
            // A std item, a dependency's or an `ffi/` copy is the same in every closure.
            map.moves.set(home[i].is_some());
            map.item(&mut it);
            if home[i].is_some_and(|h| h != k) {
                copy_of(&mut it);
            }
            made[i] = Some(it);
            for n in map.seen.take() {
                if let Some(r) = resolve(&n)
                    && made[r].is_none()
                {
                    work.push(r);
                }
            }
        }
        for &(i, ty, tr) in &impls {
            let due = match ty {
                Some(t) => made[t].is_some(),
                None => tr.is_some_and(|t| made[t].is_some()),
            };
            if due && made[i].is_none() {
                work.push(i);
            }
        }
        if work.is_empty() {
            break;
        }
    }
    // The root's copies come before its own items, as its own link puts them.
    let (mut items, mut from) = (Vec::new(), Vec::new());
    let mut own_items = Vec::new();
    for (i, it) in made.into_iter().enumerate() {
        let Some(it) = it else { continue };
        if home[i] == Some(k) {
            own_items.push((i, it));
        } else {
            from.push(i);
            items.push(it);
        }
    }
    for (i, it) in own_items {
        from.push(i);
        items.push(it);
    }
    Some(Rooted {
        module: y::Module {
            header: core.header.clone(),
            path: vec![stem.to_owned()],
            items,
        },
        from,
    })
}

/// Whether `core` holds std's reflection records (`meta`'s `TypeInfo`, `DeclInfo` and the
/// rest), which only a stage 0 that reflects on declarations brings in.
fn reflects(core: &y::Module, starts: &[(String, u32, u32)]) -> bool {
    core.items.iter().any(|it| {
        let path = match &it.kind {
            y::ItemKind::Record(r) => r.path.join("."),
            y::ItemKind::Sum(s) => s.path.join("."),
            _ => return false,
        };
        let std =
            it.span.is_pulled() || unplaced(it.span) || module_at(starts, it.span.line).is_none();
        std && crate::stdlib::class_module(&path).or_else(|| crate::stdlib::sum_module(&path))
            == Some("meta")
    })
}

/// Whether `s` is the place given to what has none of its own, as a std type has: the empty span
/// at the start of line 1, which is no module's.
fn unplaced(s: Span) -> bool {
    s.line == 1 && s.col == 1 && s.end_line == 1 && s.end_col == 1
}

/// The module of `starts` whose text holds the unit line `line`.
fn module_at(starts: &[(String, u32, u32)], line: u32) -> Option<usize> {
    starts
        .iter()
        .position(|(_, offset, lines)| line > *offset && line <= offset + lines)
}

/// The paths an item defines.
fn defined(it: &y::Item) -> Vec<Vec<String>> {
    match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => vec![f.path.clone()],
        y::ItemKind::Inst(i) => vec![i.def.path.clone()],
        y::ItemKind::Record(r) => vec![r.path.clone()],
        y::ItemKind::Sum(s) => vec![s.path.clone()],
        y::ItemKind::Newtype(n) => vec![n.path.clone()],
        y::ItemKind::Trait(t) => vec![t.path.clone()],
        y::ItemKind::Const(c) => vec![c.path.clone()],
        y::ItemKind::Lazy(l) => vec![l.path.clone()],
        y::ItemKind::Test(t) => vec![t.path.clone()],
        y::ItemKind::Impl(_) => Vec::new(),
        y::ItemKind::Extern(x) => x
            .items
            .iter()
            .map(|xi| match xi {
                y::XItem::Fn { name, .. }
                | y::XItem::Type { name, .. }
                | y::XItem::Static { name, .. } => vec![name.clone()],
            })
            .collect(),
    }
}

/// A copy as the root's link makes it: private, a newtype's value too, and without its
/// examples.
fn copy_of(it: &mut y::Item) {
    let newtype = it.attrs.iter().any(|a| a.name == "newtype");
    let vis = match &mut it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => {
            f.contracts
                .retain(|c| !matches!(c, y::Contract::Example(..)));
            Some(&mut f.vis)
        }
        y::ItemKind::Record(r) => {
            if newtype {
                for f in r.fields.iter_mut().filter(|f| f.name == "value") {
                    f.vis = y::Vis::Private;
                }
            }
            Some(&mut r.vis)
        }
        y::ItemKind::Sum(s) => Some(&mut s.vis),
        y::ItemKind::Newtype(n) => Some(&mut n.vis),
        y::ItemKind::Trait(t) => Some(&mut t.vis),
        y::ItemKind::Const(c) => Some(&mut c.vis),
        y::ItemKind::Lazy(l) => Some(&mut l.vis),
        _ => None,
    };
    if let Some(v) = vis {
        *v = y::Vis::Private;
    }
}

/// The renaming and the lines of a run of module `k`: the root's own items lose their module's
/// qualifier and their module's offset, and every other module's line moves to `PULLED` lines
/// down, where a copy's lines are. `seen` gathers each name the walk meets, as written in the
/// unit.
struct Map<'a> {
    starts: &'a [(String, u32, u32)],
    k: usize,
    prefix: &'a [String],
    dotted: String,
    own: &'a HashSet<String>,
    seen: RefCell<Vec<String>>,
    /// The item walked is a module's, whose lines and names move; another's only gives `seen`.
    moves: Cell<bool>,
}

impl Map<'_> {
    fn span(&self, s: &mut Span) {
        if !self.moves.get() || s.is_pulled() || unplaced(*s) {
            return;
        }
        let Some(j) = module_at(self.starts, s.line) else {
            return;
        };
        let offset = self.starts[j].1;
        let down = if j == self.k { 0 } else { PULLED };
        s.line = s.line - offset + down;
        if s.end_line >= offset {
            s.end_line = s.end_line - offset + down;
        }
    }

    /// An item's path is one dotted name, or the module's segments and then the item's.
    fn path(&self, p: &mut Vec<String>) {
        self.seen.borrow_mut().push(p.join("."));
        if !self.moves.get() {
            return;
        }
        let n = self.prefix.len();
        if p.len() > n && p.starts_with(self.prefix) && self.own.contains(&p[n]) {
            p.drain(..n);
        } else if let Some(first) = p.first_mut() {
            self.name(first);
        }
    }

    fn name(&self, s: &mut String) {
        self.seen.borrow_mut().push(s.clone());
        if !self.moves.get() {
            return;
        }
        if let Some(rest) = s.strip_prefix(&self.dotted)
            && self.own.contains(rest.split('.').next().unwrap_or(rest))
        {
            *s = rest.to_owned();
        }
    }

    fn item(&self, it: &mut y::Item) {
        self.span(&mut it.span);
        self.attrs(&mut it.attrs);
        match &mut it.kind {
            y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => self.func(f),
            y::ItemKind::Inst(i) => {
                self.targs(&mut i.args);
                self.func(&mut i.def);
            }
            y::ItemKind::Record(r) => {
                self.path(&mut r.path);
                self.tparams(&mut r.tparams);
                self.fields(&mut r.fields);
            }
            y::ItemKind::Sum(s) => {
                self.path(&mut s.path);
                self.tparams(&mut s.tparams);
                for v in &mut s.variants {
                    if let Some(fs) = &mut v.fields {
                        self.fields(fs);
                    }
                }
            }
            y::ItemKind::Newtype(n) => {
                self.path(&mut n.path);
                self.tparams(&mut n.tparams);
                self.ty(&mut n.ty);
                if let Some(e) = &mut n.pred {
                    self.expr(e);
                }
            }
            y::ItemKind::Trait(t) => {
                self.path(&mut t.path);
                self.tparams(&mut t.tparams);
                t.supers.iter_mut().for_each(|n| self.named(n));
                t.sigs.iter_mut().for_each(|f| self.func(f));
                if let Some(d) = &mut t.derived {
                    d.iter_mut().for_each(|f| self.func(f));
                }
            }
            y::ItemKind::Impl(i) => {
                self.tparams(&mut i.tparams);
                self.named(&mut i.trait_);
                self.ty(&mut i.for_ty);
                i.assoc.iter_mut().for_each(|(_, t)| self.ty(t));
                i.fns.iter_mut().for_each(|f| self.func(f));
            }
            y::ItemKind::Const(c) => {
                self.path(&mut c.path);
                self.ty(&mut c.ty);
                self.constval(&mut c.value);
            }
            y::ItemKind::Lazy(l) => {
                self.path(&mut l.path);
                self.ty(&mut l.ty);
                self.path(&mut l.init);
            }
            y::ItemKind::Test(t) => {
                self.path(&mut t.path);
                self.block(&mut t.body);
            }
            y::ItemKind::Extern(x) => {
                for xi in &mut x.items {
                    match xi {
                        y::XItem::Fn {
                            attrs,
                            name,
                            params,
                            ret,
                            ..
                        } => {
                            self.attrs(attrs);
                            self.name(name);
                            for p in params {
                                match p {
                                    y::XParam::Value { ty, .. } | y::XParam::Count { ty, .. } => {
                                        self.ty(ty)
                                    }
                                    y::XParam::Callback { ty, .. } => self.fn_ty(ty),
                                }
                            }
                            self.ty(ret);
                        }
                        y::XItem::Type { name, drop } => {
                            self.name(name);
                            self.path(drop);
                        }
                        y::XItem::Static { name, ty, .. } => {
                            self.name(name);
                            self.ty(ty);
                        }
                    }
                }
            }
        }
    }

    fn attrs(&self, attrs: &mut [y::Attr]) {
        for a in attrs {
            for arg in a.args.iter_mut().flatten() {
                self.constval(&mut arg.value);
            }
        }
    }

    fn constval(&self, v: &mut y::ConstVal) {
        match v {
            y::ConstVal::Lit(_) => {}
            y::ConstVal::Path { path, fields } => {
                self.path(path);
                for (_, f) in fields.iter_mut().flatten() {
                    self.constval(f);
                }
            }
            y::ConstVal::List(vs) | y::ConstVal::Tuple(vs) => {
                vs.iter_mut().for_each(|v| self.constval(v));
            }
            y::ConstVal::Call(path, args) => {
                self.path(path);
                for a in args {
                    self.constval(&mut a.value);
                }
            }
        }
    }

    fn func(&self, f: &mut y::FnDef) {
        self.path(&mut f.path);
        self.span(&mut f.name_span);
        self.tparams(&mut f.tparams);
        self.params(&mut f.params);
        self.ty(&mut f.ret);
        if let Some(t) = &mut f.fail {
            self.ty(t);
        }
        for c in &mut f.contracts {
            match c {
                y::Contract::Requires(e) | y::Contract::Ensures(e) => self.expr(e),
                y::Contract::Decreases(es) => es.iter_mut().for_each(|e| self.expr(e)),
                y::Contract::Example(e, p) => {
                    self.expr(e);
                    if let Some(p) = p {
                        self.span(&mut p.span);
                    }
                }
                y::Contract::Cost { steps, alloc } => {
                    for e in [steps, alloc].into_iter().flatten() {
                        self.expr(e);
                    }
                }
            }
        }
        if let Some(b) = &mut f.body {
            self.block(b);
        }
    }

    fn tparams(&self, ts: &mut [y::TParam]) {
        for t in ts {
            t.bounds.iter_mut().for_each(|b| self.named(b));
        }
    }

    fn params(&self, ps: &mut [y::Param]) {
        for p in ps {
            match p {
                y::Param::Value { ty, .. } => self.ty(ty),
                y::Param::Cap { ty, .. } => self.named(ty),
            }
        }
    }

    fn fields(&self, fs: &mut [y::Field]) {
        for f in fs {
            self.attrs(&mut f.attrs);
            self.ty(&mut f.ty);
            if let Some(d) = &mut f.default {
                self.constval(d);
            }
        }
    }

    fn named(&self, n: &mut y::Named) {
        self.path(&mut n.path);
        self.targs(&mut n.args);
    }

    fn targs(&self, ts: &mut [y::TArg]) {
        for t in ts {
            if let y::TArg::Type(t) = t {
                self.ty(t);
            }
        }
    }

    fn ty(&self, t: &mut y::Type) {
        match t {
            y::Type::Named(n) | y::Type::Dyn(n) => self.named(n),
            y::Type::Tuple(ts) | y::Type::Union(ts) => ts.iter_mut().for_each(|t| self.ty(t)),
            y::Type::Fn(f) => self.fn_ty(f),
            y::Type::Refined { ty, pred, .. } => {
                self.ty(ty);
                self.expr(pred);
            }
        }
    }

    fn fn_ty(&self, f: &mut y::FnType) {
        f.params.iter_mut().for_each(|(_, t)| self.ty(t));
        self.ty(&mut f.ret);
        if let Some(t) = &mut f.fail {
            self.ty(t);
        }
    }

    /// A block, its tail `if` chains walked without recursion, as `Block` drops them.
    fn block(&self, b: &mut y::Block) {
        let mut b = b;
        loop {
            let Some((last, init)) = b.stmts.split_last_mut() else {
                return;
            };
            init.iter_mut().for_each(|s| self.stmt(s));
            self.span(&mut last.span);
            match &mut last.kind {
                y::StmtKind::If {
                    cond,
                    then,
                    els: Some(next),
                } => {
                    self.atom(cond);
                    self.block(then);
                    b = next;
                }
                kind => {
                    self.stmt_kind(kind);
                    return;
                }
            }
        }
    }

    fn stmt(&self, s: &mut y::Stmt) {
        self.span(&mut s.span);
        self.stmt_kind(&mut s.kind);
    }

    fn stmt_kind(&self, k: &mut y::StmtKind) {
        match k {
            y::StmtKind::Let {
                pat,
                pat_span,
                ty,
                rhs,
                rhs_span,
                ..
            } => {
                self.pat(pat);
                self.span(pat_span);
                self.ty(ty);
                self.rhs(rhs);
                self.span(rhs_span);
            }
            y::StmtKind::Assign {
                place,
                rhs,
                rhs_span,
                ..
            } => {
                self.place(place);
                self.rhs(rhs);
                self.span(rhs_span);
            }
            y::StmtKind::If { cond, then, els } | y::StmtKind::ComptimeIf { cond, then, els } => {
                self.atom(cond);
                self.block(then);
                if let Some(e) = els {
                    self.block(e);
                }
            }
            y::StmtKind::Match { scrutinee, arms } => {
                self.atom(scrutinee);
                for (p, b) in arms {
                    self.pat(p);
                    self.block(b);
                }
            }
            y::StmtKind::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.iter_mut().for_each(|e| self.expr(e));
                decreases.iter_mut().for_each(|e| self.expr(e));
                self.block(body);
            }
            y::StmtKind::Break { value, .. } => {
                if let Some(a) = value {
                    self.atom(a);
                }
            }
            y::StmtKind::Continue { .. } | y::StmtKind::Unreachable | y::StmtKind::Drop(_) => {}
            y::StmtKind::Asm { operands, .. } => {
                for o in operands {
                    if let y::AsmOperand::Reg { value, .. } = o {
                        self.atom(value);
                    }
                }
            }
            y::StmtKind::Jp { params, body, .. } => {
                self.params(params);
                self.block(body);
            }
            y::StmtKind::Jump { args, .. } => args.iter_mut().for_each(|a| self.atom(a)),
            y::StmtKind::Ret(a) | y::StmtKind::Fail(a) | y::StmtKind::Yield(a) => self.atom(a),
            y::StmtKind::Become(c) => self.call(c),
            y::StmtKind::With { handler, body, .. } => {
                self.atom(handler);
                self.block(body);
            }
            y::StmtKind::Deadline { at, body, .. } => {
                self.atom(at);
                self.block(body);
            }
            y::StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| self.block(b)),
            y::StmtKind::ComptimeFor { ty, iter, body, .. } => {
                self.ty(ty);
                self.atom(iter);
                self.block(body);
            }
            y::StmtKind::Assert(e) => self.expr(e),
            y::StmtKind::Unsafe(b) => self.block(b),
            y::StmtKind::Reuse { ctor, .. } => self.ctor(ctor),
            y::StmtKind::Rhs(r) => self.rhs(r),
        }
    }

    fn rhs(&self, r: &mut y::Rhs) {
        match r {
            y::Rhs::Atom(a) => self.atom(a),
            y::Rhs::Call(c) | y::Rhs::Try(c) => self.call(c),
            y::Rhs::Propagate { call, via, .. } => {
                self.call(call);
                if let Some(p) = via {
                    self.path(p);
                }
            }
            y::Rhs::Ctor(c) => self.ctor(c),
            y::Rhs::Proj(p)
            | y::Rhs::Copy(p)
            | y::Rhs::Move(p)
            | y::Rhs::Dyn { place: p, .. }
            | y::Rhs::Widen { place: p, .. } => self.place(p),
            y::Rhs::Closure(c) => {
                c.captures.iter_mut().for_each(|(_, _, s)| self.span(s));
                self.params(&mut c.params);
                self.ty(&mut c.ret);
                if let Some(t) = &mut c.fail {
                    self.ty(t);
                }
                self.block(&mut c.body);
            }
        }
    }

    fn call(&self, c: &mut y::Call) {
        self.path(&mut c.path);
        self.span(&mut c.span);
        self.targs(&mut c.targs);
        for a in &mut c.args {
            match a {
                y::Arg::Value(_, atom, s) => {
                    self.atom(atom);
                    self.span(s);
                }
                y::Arg::Place(p, s) => {
                    self.place(p);
                    self.span(s);
                }
                y::Arg::Cap(_, s) => self.span(s),
            }
        }
    }

    fn ctor(&self, c: &mut y::Ctor) {
        match c {
            y::Ctor::Named {
                path,
                targs,
                fields,
            } => {
                self.path(path);
                self.targs(targs);
                fields.iter_mut().for_each(|(_, a)| self.atom(a));
            }
            y::Ctor::Tuple(atoms) => atoms.iter_mut().for_each(|a| self.atom(a)),
        }
    }

    fn place(&self, p: &mut y::Place) {
        self.name(&mut p.root);
        self.span(&mut p.root_span);
        for pr in &mut p.projs {
            match pr {
                y::Proj::Field(_, s) => self.span(s),
                y::Proj::Index(a) => self.atom(a),
                y::Proj::Entry(a, t) => {
                    self.atom(a);
                    self.ty(t);
                }
            }
        }
    }

    fn pat(&self, p: &mut y::Pat) {
        match p {
            y::Pat::Ctor { path, fields } => {
                self.path(path);
                for (_, p) in fields.iter_mut().flat_map(|(fs, _)| fs.iter_mut()) {
                    self.pat(p);
                }
            }
            y::Pat::Tuple(ps) | y::Pat::Or(ps) => ps.iter_mut().for_each(|p| self.pat(p)),
            y::Pat::Slice { elems, .. } => elems.iter_mut().for_each(|p| self.pat(p)),
            y::Pat::Wild | y::Pat::Lit(_) | y::Pat::Bind(_) | y::Pat::Range(..) => {}
        }
    }

    fn atom(&self, a: &mut y::Atom) {
        match a {
            y::Atom::Name(n, s) => {
                self.name(n);
                self.span(s);
            }
            y::Atom::Lit(_, s) => self.span(s),
        }
    }

    fn expr(&self, e: &mut y::Expr) {
        match e {
            y::Expr::Atom(a) => self.atom(a),
            y::Expr::Call(c) => self.call(c),
        }
    }
}
