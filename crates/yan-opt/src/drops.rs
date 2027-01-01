//! Drop elaboration (R770, 5.3 step 1): after this pass every owned, non-copy local is consumed
//! or dropped exactly once on every path.
//!
//! Ownership comes from the shared owned fact (RFC 0054, [`crate::owned`]): a local is dropped
//! where it is must-owned. Where control flow meets, a local some incoming path owns and the
//! meeting point does not must-own is dropped on that path's edge.
//!
//! Owned locals are `let`/`var` bindings that do not alias another place (`Rhs::Proj` binds a
//! view) and `sink` parameters. Drops go at scope exit in reverse declaration order and before
//! every early exit. A value moved on only some paths is dropped on the branch edge where it is
//! still owned; if its type has a custom `Drop` or is `@linear`, an edge drop could run earlier
//! than 5.4 allows, so the pass writes a drop flag `var _dN: bool` instead (D2.3).
//!
//! A name bound by a `match` pattern or a non-copy projection views a field of its source. Moving
//! the view moves that field only. The source keeps the rest and drops it where it would have
//! dropped whole (4.2, #1628): `drop r except (a.b)` skips the parts that have moved. A part that
//! moved on some paths only gets a flag `var _qN: bool` of its own, and the drop skips it where the
//! flag is clear: `except (a.b if _qN)`. A write to a field that may have moved lists such parts in
//! the same way, `r.a except (a.b) = v`, and makes them whole again (RFC 0119).
//!
//! Not covered yet: a field moved out of a name bound under an `or` pattern or a slice (it still
//! moves the whole source).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::mem;

use yan_check::own;
use yan_core::ast::*;
use yan_diag::Span;

use crate::owned::{Facts, Key, Part as At, addr, owned_params};
use crate::{Error, generated::Names};
use yan_flow::Binding;
/// A point in the scope stack: locals of scope `.0` from index `.1` on, and every deeper scope.
type Pos = (usize, usize);

pub fn elaborate(m: &Module) -> Result<Module, Error> {
    elaborate_in("", m)
}

pub(crate) fn elaborate_in(file: &str, m: &Module) -> Result<Module, Error> {
    let mut with_unnamed = m.clone();
    crate::enums::add_unnamed(&mut with_unnamed.items);
    let m = &with_unnamed;
    let copy = own::ctors(&m.items);
    let obs = own::Observable::new(m);
    let names = Names::new(m);
    let module = Shared {
        m,
        names: &names,
        obs: &obs,
        copy: &copy,
        file,
    };
    let mut out = m.clone();
    let mut joins = yan_core::budget::Work::new(1_000_000);
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => {
                if let Some(b) = &f.body {
                    f.body = Some(settle(&module, &f.params, b, &mut joins)?);
                }
            }
            ItemKind::Impl(i) => {
                for f in &mut i.fns {
                    if let Some(b) = &f.body {
                        f.body = Some(settle(&module, &f.params, b, &mut joins)?);
                    }
                }
            }
            ItemKind::Test(t) => t.body = settle(&module, &[], &t.body, &mut joins)?,
            _ => {}
        }
    }
    Ok(out)
}

/// What the pass reads of the module whose bodies it elaborates.
struct Shared<'a> {
    m: &'a Module,
    names: &'a Names,
    obs: &'a own::Observable,
    copy: &'a own::Ctors,
    file: &'a str,
}

/// Run the pass over one body until the set of flagged locals stops growing.
fn settle(
    module: &Shared,
    params: &[Param],
    body: &Block,
    joins: &mut yan_core::budget::Work,
) -> Result<Block, Error> {
    let (obs, copy) = (module.obs, module.copy);
    let mut reserved = module.names.clone();
    let mut body = crate::joins::split(copy, body, &mut reserved, joins, module.file)?;
    crate::handlers::name(module.m, copy, params, &mut body, &mut reserved);
    let body = &body;
    let captures = yan_core::bindings::capture_types(module.m, params, body);
    let facts = Facts::new(params, body, copy, obs, &captures);
    let mut flags: HashMap<Name, Name> = HashMap::new();
    let mut part_flags: HashMap<Binding, Name> = HashMap::new();
    for _ in 0..8 {
        let mut e = Elab {
            obs,
            copy,
            facts: &facts,
            captures: &captures,
            flags: flags.clone(),
            inouts: inout_params(copy, &facts, params, body),
            need: Vec::new(),
            part_flags: part_flags.clone(),
            need_parts: RefCell::default(),
            moving: Vec::new(),
            tmp: 0,
            names: reserved.clone(),
            resumed: HashMap::new(),
            ends: HashSet::new(),
            unsupported: None,
            cx: Cx::default(),
        };
        let b = e.block(body, owned_params(params));
        if let Some(what) = e.unsupported {
            return Err(Error::Unsupported(what.into()));
        }
        let need_parts = e.need_parts.into_inner();
        if e.need.is_empty() && need_parts.is_empty() {
            return Ok(b);
        }
        for p in need_parts {
            let k = part_flags.len();
            part_flags
                .entry(p)
                .or_insert_with(|| reserved.fresh("_q", k));
        }
        for n in e.need {
            let k = flags.len();
            flags.entry(n).or_insert_with(|| reserved.fresh("_d", k));
        }
    }
    Err(Error::Unsupported("drop flags that do not settle".into()))
}

/// The non-copy `inout` parameters of a body, each with its type and its binding in the owned
/// fact ([`crate::owned::entry_params`]).
fn inout_params(
    copy: &own::Ctors,
    facts: &Facts,
    params: &[Param],
    body: &Block,
) -> HashMap<Name, (Type, Binding)> {
    params
        .iter()
        .filter_map(|p| match p {
            Param::Value {
                conv: Conv::Inout,
                name,
                ty,
                ..
            } if !copy.is_copy(ty) => {
                Some((name.clone(), (ty.clone(), facts.binding(addr(body), name))))
            }
            _ => None,
        })
        .collect()
}

struct Local {
    name: Name,
    ty: Type,
    id: Binding,
}

struct Loop {
    label: Name,
    pos: Pos,
    key: usize,
    broken: bool,
}

struct Jp {
    pos: Pos,
    key: usize,
    /// Address of the body block, and whether it falls through (R764).
    body: usize,
    falls: bool,
    /// The statement of the declaring block that its jumps come from, once one has.
    cont: Option<usize>,
    hoisted: bool,
    /// Join points of the same block its body jumps to.
    calls: Vec<Name>,
}

/// The statement being walked in a scope of the stack.
#[derive(Clone, Copy)]
struct Top {
    stmt: usize,
    is_jp: bool,
    last: bool,
}

#[derive(Default)]
struct Cx {
    scopes: Vec<Vec<Local>>,
    loops: Vec<Loop>,
    jps: HashMap<Name, Jp>,
    /// Per scope, the statement of its block being walked.
    tops: Vec<Top>,
    /// Names bound by projections and `match` patterns, to what they view.
    views: own::Views,
    /// The join points of the `par` branches seen so far whose bodies declare into the branch's
    /// scope (`bindings::branch_jps`).
    branch_jps: HashSet<*const Stmt>,
}

#[derive(Clone, Copy, PartialEq)]
enum Flow {
    Normal,
    Diverged,
}

struct Branch {
    stmts: Vec<Stmt>,
    flow: Flow,
    end: Key,
}

struct Elab<'a> {
    obs: &'a own::Observable,
    copy: &'a own::Ctors,
    facts: &'a Facts,
    /// The types of the body's closure captures, for what a `once` body owns on entry.
    captures: &'a yan_core::bindings::CaptureTypes,
    /// Local to the name of its drop flag.
    flags: HashMap<Name, Name>,
    /// Non-copy `inout` parameters of the body being walked, with their bindings: the callee
    /// owns the value it was handed until it moves it, so overwriting the parameter drops the
    /// old value where it still owns one, and no exit drops it (RFC 0216 D1).
    inouts: HashMap<Name, (Type, Binding)>,
    /// Locals found to need a flag this run.
    need: Vec<Name>,
    /// The flag of a part that moves out of its local on some paths only.
    part_flags: HashMap<Binding, Name>,
    /// Parts found to need a flag this run.
    need_parts: RefCell<Vec<Binding>>,
    /// The parts the statement being walked moves: its own exits drop what it leaves before their
    /// flags are cleared.
    moving: Vec<Binding>,
    tmp: usize,
    names: Names,
    /// Blocks whose end is reached.
    ends: HashSet<usize>,
    /// Statements some jump inside them left for a falling-through join point of their block,
    /// with the names of those join points.
    resumed: HashMap<usize, Vec<Name>>,
    /// Set when the pass would silently drop code (R764 flow it does not model).
    unsupported: Option<&'static str>,
    cx: Cx,
}

fn stmt(kind: StmtKind, span: Span) -> Stmt {
    Stmt { kind, span }
}

fn bool_lit(v: bool, span: Span) -> Rhs {
    Rhs::Atom(Atom::Lit(Literal::Bool(v), span))
}

fn place(root: &str, span: Span) -> Place {
    Place {
        root: root.to_owned(),
        root_span: span,
        projs: Vec::new(),
    }
}

fn set_flag(f: &str, v: bool, at: Span, out: &mut Vec<Stmt>) {
    let kind = StmtKind::Assign {
        moved: Vec::new(),
        place: place(f, at),
        rhs: bool_lit(v, at),
        rhs_span: at,
    };
    out.push(stmt(kind, at));
}

/// `var f: bool = true`.
fn declare_flag(f: &Name, at: Span, out: &mut Vec<Stmt>) {
    let kind = StmtKind::Let {
        mutable: true,
        pat: Pat::Bind(f.clone()),
        pat_span: at,
        ty: Type::Named(Named {
            path: vec!["bool".into()],
            args: Vec::new(),
        }),
        rhs: bool_lit(true, at),
        rhs_span: at,
    };
    out.push(stmt(kind, at));
}

pub(crate) fn rhs_mut(k: &mut StmtKind) -> Option<&mut Rhs> {
    match k {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => Some(rhs),
        _ => None,
    }
}

impl Elab<'_> {
    fn flag_on(&mut self, x: &Name) {
        if !self.flags.contains_key(x) && !self.need.contains(x) {
            self.need.push(x.clone());
        }
    }

    fn local(&self, x: &str) -> Option<&Local> {
        self.cx
            .scopes
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
            .find(|l| l.name == x)
    }

    fn owned(&self, k: Key, x: &str) -> bool {
        self.local(x).is_some_and(|l| self.facts.must(k, l.id))
    }

    fn top(&self) -> Pos {
        (self.cx.scopes.len(), 0)
    }

    /// A new scope holding `owned` (bound by the caller) and the statements of `b`.
    fn block(&mut self, b: &Block, owned: Vec<(Name, Type)>) -> Block {
        self.cx.scopes.push(Vec::new());
        let at = b.stmts.first().map(|s| s.span).unwrap_or_default();
        let mut out = Vec::new();
        let group: Vec<(&Name, &Type)> = owned.iter().map(|(n, t)| (n, t)).collect();
        self.declare_group(&group, addr(b), at, &mut out);
        self.end_temps(Key::Enter(addr(b)), at, &mut out);
        let mut flow = Flow::Normal;
        let top = self.cx.scopes.len() - 1;
        self.cx.tops.truncate(top);
        self.cx.tops.push(Top {
            stmt: 0,
            is_jp: false,
            last: false,
        });
        for (i, s) in b.stmts.iter().enumerate() {
            if flow == Flow::Diverged {
                break;
            }
            self.cx.tops[top] = Top {
                stmt: addr(s),
                is_jp: matches!(s.kind, StmtKind::Jp { .. }),
                last: i + 1 == b.stmts.len(),
            };
            self.end_temps(Key::Before(addr(s)), s.span, &mut out);
            flow = self.stmt(s, &mut out);
            if let Some(jps) = self.resumed.remove(&addr(s)) {
                // R764: what follows `s` runs after the bodies of the join points it jumped to.
                flow = Flow::Normal;
                self.resume(&jps, s, &mut out);
            }
            if flow == Flow::Normal {
                self.end_temps(Key::Ended(addr(s)), s.span, &mut out);
            }
        }
        let end = b.stmts.last().map(|s| s.span).unwrap_or_default();
        let k = addr(b);
        if flow == Flow::Normal {
            self.exit_drops((top, 0), &[], end, Key::End(k), &mut out);
            self.ends.insert(k);
        }
        self.cx.scopes.pop();
        self.cx.tops.truncate(top);
        Block { stmts: out }
    }

    /// The bodies of `jps` end where `after` begins: what they own and it does not is dropped
    /// at their end.
    fn resume(&mut self, jps: &[Name], after: &Stmt, out: &mut [Stmt]) {
        let pos = self.here();
        for name in jps {
            let Some(body) = self.cx.jps.get(name).map(|j| j.body) else {
                continue;
            };
            let mut tail = Vec::new();
            self.edge(
                Key::End(body),
                Key::After(addr(after)),
                pos,
                after.span,
                &mut tail,
            );
            for st in out.iter_mut() {
                if let StmtKind::Jp { name: n, body, .. } = &mut st.kind
                    && n == name
                {
                    body.stmts.append(&mut tail);
                    break;
                }
            }
        }
    }

    /// A `par` branch: what the join points that are part of it bind (`bindings::branch_jps`) is
    /// visible after the `par`, so their bodies declare into the enclosing scope.
    fn branch_block(&mut self, b: &Block) -> Block {
        self.cx.branch_jps.extend(yan_core::bindings::branch_jps(b));
        let mut out = Vec::new();
        self.branch_seq(&b.stmts, &mut out);
        Block { stmts: out }
    }

    /// The statements of a `par` branch or of the body of one of its join points.
    fn branch_seq(&mut self, stmts: &[Stmt], out: &mut Vec<Stmt>) {
        for s in stmts {
            match &s.kind {
                StmtKind::Jp { name, params, body }
                    if self.cx.branch_jps.contains(&std::ptr::from_ref(s)) =>
                {
                    self.cx.jps.insert(
                        name.clone(),
                        Jp {
                            pos: self.here(),
                            key: addr(s),
                            body: addr(body),
                            falls: false,
                            cont: None,
                            hoisted: true,
                            calls: Vec::new(),
                        },
                    );
                    let mut nb = Vec::new();
                    let owned = owned_params(params);
                    let group: Vec<(&Name, &Type)> = owned.iter().map(|(n, t)| (n, t)).collect();
                    self.declare_group(&group, addr(body), s.span, &mut nb);
                    self.end_temps(Key::Enter(addr(body)), s.span, &mut nb);
                    self.branch_seq(&body.stmts, &mut nb);
                    // What the body binds is not yet bound where the branch jumps to it, so
                    // those jumps drop only what the branch bound after the join point.
                    let here = self.here();
                    if let Some(jp) = self.cx.jps.get_mut(name) {
                        jp.pos = here;
                    }
                    out.push(stmt(
                        StmtKind::Jp {
                            name: name.clone(),
                            params: params.to_vec(),
                            body: Block { stmts: nb },
                        },
                        s.span,
                    ));
                }
                _ => {
                    self.end_temps(Key::Before(addr(s)), s.span, out);
                    if self.stmt(s, out) == Flow::Normal {
                        self.end_temps(Key::Ended(addr(s)), s.span, out);
                    }
                }
            }
        }
    }

    /// The drops of the temporaries whose statement ends at `k` (5.3).
    fn end_temps(&self, k: Key, at: Span, out: &mut Vec<Stmt>) {
        let facts = self.facts;
        for t in facts.temps.get(&k).into_iter().flatten() {
            if let Some(l) = self.local(t) {
                self.drop_stmt(l, at, k, out);
            }
            if let Some(f) = self.flags.get(t) {
                set_flag(f, false, at, out);
            }
        }
    }

    fn here(&self) -> Pos {
        (
            self.cx.scopes.len() - 1,
            self.cx.scopes.last().map_or(0, Vec::len),
        )
    }

    fn flow_of(&self, b: &Block) -> Flow {
        match b.stmts.last().map(|s| &s.kind) {
            Some(
                StmtKind::Ret(_)
                | StmtKind::Fail(_)
                | StmtKind::Become(_)
                | StmtKind::Jump { .. }
                | StmtKind::Break { .. }
                | StmtKind::Continue { .. }
                | StmtKind::Unreachable,
            ) => Flow::Diverged,
            _ => Flow::Normal,
        }
    }

    /// Locals declared together, in order. A flag declared after them guards one of their last
    /// names (`yan_check::drop_flags`), so every owned name after a flagged one needs a flag too.
    fn declare_group(
        &mut self,
        group: &[(&Name, &Type)],
        site: usize,
        at: Span,
        out: &mut Vec<Stmt>,
    ) {
        let owned: Vec<&Name> = group
            .iter()
            .filter(|(_, t)| !self.copy.is_copy(t))
            .map(|(n, _)| *n)
            .collect();
        for x in yan_check::flag_suffix(&owned, |n| self.flags.contains_key(n)) {
            self.flag_on(x);
        }
        for (n, t) in group {
            self.declare(n, t, site, at, out);
        }
        for n in owned {
            for f in self.part_flags(self.facts.binding(site, n)) {
                declare_flag(f, at, out);
            }
        }
    }

    /// The flags of the parts of the local `id`.
    fn part_flags(&self, id: Binding) -> impl Iterator<Item = &Name> {
        let parts = self.facts.parts(id).iter();
        parts.filter_map(|(_, b)| self.part_flags.get(b))
    }

    fn declare(&mut self, n: &Name, ty: &Type, site: usize, at: Span, out: &mut Vec<Stmt>) {
        if self.copy.is_copy(ty) {
            return;
        }
        let scope = self.cx.scopes.last_mut().expect("in a scope");
        scope.push(Local {
            name: n.clone(),
            ty: ty.clone(),
            id: self.facts.binding(site, n),
        });
        if let Some(f) = self.flags.get(n) {
            declare_flag(f, at, out);
        }
    }

    /// `x`, whose binding is `id`, as a drop at `k` names it: without the parts that have moved.
    fn dropped(&self, x: &Name, id: Binding, k: Key) -> Dropped {
        let mut except = Vec::new();
        for (path, b) in self.facts.parts(id) {
            let flag = self.part_flags.get(b).filter(|_| !self.moving.contains(b));
            match self.facts.part(k, *b) {
                At::Absent => continue,
                At::Kept if flag.is_none() => continue,
                At::Maybe if flag.is_none() => self.need_parts.borrow_mut().push(*b),
                _ => {}
            }
            except.push(Part {
                path: path.clone(),
                flag: flag.cloned(),
            });
        }
        Dropped {
            name: x.clone(),
            except,
        }
    }

    /// `drop x` of the local `l`, or `if _dN { drop x }` where it is flagged; nothing when it is
    /// not owned at `k`.
    fn drop_stmt(&self, l: &Local, at: Span, k: Key, out: &mut Vec<Stmt>) {
        let drop = stmt(StmtKind::Drop(self.dropped(&l.name, l.id, k)), at);
        match self.flags.get(&l.name) {
            Some(f) => out.push(stmt(
                StmtKind::If {
                    cond: Atom::Name(f.clone(), at),
                    then: Block { stmts: vec![drop] },
                    els: None,
                },
                at,
            )),
            None if self.facts.must(k, l.id) => out.push(drop),
            None => {}
        }
    }

    /// The write `s` to the field `path` of the local `x` names the parts there that have moved, so
    /// that it drops only what is left (RFC 0119). Returns the flags of the parts it fills.
    fn fill(&self, x: &Name, path: Option<Vec<Name>>, s: &mut StmtKind, k: Key) -> Vec<Name> {
        let (StmtKind::Assign { moved, .. }, Some(path), Some(l)) = (s, path, self.local(x)) else {
            return Vec::new();
        };
        *moved = self.dropped(x, l.id, k).except;
        moved.retain(|p| p.path.starts_with(&path));
        let parts = self.facts.parts(l.id).iter();
        let filled = parts.filter(|(p, _)| p.starts_with(&path));
        let flags = filled.filter_map(|(_, b)| self.part_flags.get(b));
        flags.cloned().collect()
    }

    /// The old value of `x` before it is overwritten. An `inout` parameter owns one unless it was
    /// moved; where it was moved on some paths only, the edges into the meet dropped it.
    fn drop_old(&self, x: &Name, at: Span, k: Key, out: &mut Vec<Stmt>) {
        match self.inouts.get(x).filter(|_| self.local(x).is_none()) {
            Some(&(_, id)) if self.facts.must(k, id) => {
                out.push(stmt(StmtKind::Drop(self.dropped(x, id, k)), at));
            }
            Some(_) => {}
            None => {
                if let Some(l) = self.local(x) {
                    self.drop_stmt(l, at, k, out);
                }
            }
        }
    }

    /// Drops for everything declared at or after `pos`, innermost and latest first, except `skip`.
    fn exit_drops(&self, pos: Pos, skip: &[Name], at: Span, k: Key, out: &mut Vec<Stmt>) {
        for (si, scope) in self.cx.scopes.iter().enumerate().rev() {
            if si < pos.0 {
                break;
            }
            let from = if si == pos.0 { pos.1 } else { 0 };
            for l in scope[from..].iter().rev() {
                if !skip.contains(&l.name) {
                    self.drop_stmt(l, at, k, out);
                }
            }
        }
    }

    /// What a function exit drops, in order: the `?` drop list. A flagged local is listed too and
    /// is dropped under its flag.
    fn exit_names(&self, skip: &[Name], k: Key) -> Vec<Dropped> {
        let mut out = Vec::new();
        for scope in self.cx.scopes.iter().rev() {
            for l in scope.iter().rev() {
                let owned = self.flags.contains_key(&l.name) || self.facts.must(k, l.id);
                if owned && !skip.contains(&l.name) {
                    out.push(self.dropped(&l.name, l.id, k));
                }
            }
        }
        out
    }

    /// Control goes from `from` to `to`, where the locals declared before `pos` are in scope. A
    /// local `from` owns and `to` does not must-own is dropped on this edge, or gets a flag when
    /// its drop is observable (5.4): the drop must then wait for the scope's end.
    fn edge(&mut self, from: Key, to: Key, pos: Pos, at: Span, out: &mut Vec<Stmt>) {
        let mut seen = HashSet::new();
        let mut visible: Vec<(Name, Binding, bool)> = Vec::new();
        for (si, scope) in self.cx.scopes.iter().enumerate().rev() {
            if si > pos.0 {
                continue;
            }
            let upto = if si == pos.0 { pos.1 } else { scope.len() };
            for l in scope[..upto.min(scope.len())].iter().rev() {
                if seen.insert(l.name.clone()) {
                    visible.push((l.name.clone(), l.id, self.obs.of(&l.ty)));
                }
            }
        }
        visible.sort_by(|a, b| a.0.cmp(&b.0));
        for (x, id, obs) in visible {
            if self.flags.contains_key(&x) {
                continue;
            }
            if self.facts.must(to, id) {
                continue;
            }
            if self.facts.must(from, id) {
                if obs {
                    self.flag_on(&x);
                } else {
                    out.push(stmt(StmtKind::Drop(self.dropped(&x, id, from)), at));
                }
            } else if obs && self.facts.may(to, id) {
                self.flag_on(&x);
            }
        }
        // An `inout` parameter moved on another path into `to` holds a value no exit reads before
        // it is assigned again (RFC 0216 D2), so this edge drops what it still owns. The pass has
        // no flag for a parameter: an observable drop that would run here is refused.
        let mut inouts: Vec<(&Name, Binding, bool)> = (self.inouts.iter())
            .filter(|(x, _)| self.local(x).is_none())
            .map(|(x, (ty, id))| (x, *id, self.obs.of(ty)))
            .collect();
        inouts.sort_by(|a, b| a.0.cmp(b.0));
        let mut drops = Vec::new();
        for (x, id, obs) in inouts {
            if self.facts.must(to, id) {
                continue;
            }
            let here = self.facts.must(from, id);
            if obs && (here || self.facts.may(to, id)) {
                self.unsupported = Some(
                    "an `inout` parameter moved on some paths only, whose old value has an observable drop",
                );
            } else if here {
                drops.push(stmt(StmtKind::Drop(self.dropped(x, id, from)), at));
            }
        }
        out.extend(drops);
    }

    /// The locals `s` consumes, with a name bound by a `match` pattern standing for the scrutinee
    /// it views where it views all of it.
    fn consumed(&self, s: &StmtKind) -> Vec<Name> {
        own::consumption(s, &self.cx.views).whole
    }

    /// The parts `s` moves out of locals.
    fn moved_parts(&mut self, s: &StmtKind) -> Vec<Binding> {
        let mut out = Vec::new();
        for (root, path) in own::consumption(s, &self.cx.views).partial {
            let Some(l) = self.local(&root) else { continue };
            let id = l.id;
            if self.obs.is_custom_drop(&l.ty) {
                self.unsupported = Some("a field moved out of a type with a custom `Drop`");
            }
            let part = self.facts.parts(id).iter().find(|(p, _)| *p == path);
            out.extend(part.map(|&(_, b)| b));
        }
        out
    }

    /// The flags of what `s` consumes.
    fn consume(&self, s: &StmtKind) -> Vec<Name> {
        let whole = self.consumed(s);
        let whole = whole.iter().filter(|n| self.local(n).is_some());
        let parts = self.moving.iter().filter_map(|b| self.part_flags.get(b));
        let flags = whole.filter_map(|n| self.flags.get(n)).chain(parts);
        flags.cloned().collect()
    }

    fn clear_flags(&self, flags: Vec<Name>, at: Span, out: &mut Vec<Stmt>) {
        for f in flags {
            set_flag(&f, false, at, out);
        }
    }

    /// Elaborates the body of a closure in `orig` into its copy `r`. A `once` body owns its
    /// captures on entry as it owns its `sink` parameters, and drops those it does not consume
    /// (R815, R816, R770).
    fn closure(&mut self, r: &mut Rhs, orig: &Rhs) {
        if let (Rhs::Closure(c), Rhs::Closure(o)) = (r, orig) {
            let mut owned = owned_params(&o.params);
            match own::entry_captures(o, self.captures) {
                Ok(entry) => owned.extend(entry),
                Err(_) => {
                    self.unsupported
                        .get_or_insert("a `once` closure capturing a name of unknown type");
                    return;
                }
            }
            let saved = mem::take(&mut self.cx);
            let moving = mem::take(&mut self.moving);
            let inouts = inout_params(self.copy, self.facts, &o.params, &o.body);
            let outer = mem::replace(&mut self.inouts, inouts);
            c.body = self.block(&o.body, owned);
            self.inouts = outer;
            self.cx = saved;
            self.moving = moving;
        }
    }

    /// `views` are what each block's own pattern binds.
    fn run_branches(
        &mut self,
        blocks: Vec<Option<&Block>>,
        views: &[Vec<(Name, own::View)>],
        fall: Key,
    ) -> Vec<Branch> {
        blocks
            .into_iter()
            .enumerate()
            .map(|(i, b)| match b {
                Some(b) => {
                    let bound = views.get(i).map_or(&[][..], Vec::as_slice);
                    for (n, v) in bound {
                        self.cx.views.insert(n.clone(), v.clone());
                    }
                    let nb = self.block(b, Vec::new());
                    for (n, _) in bound {
                        self.cx.views.remove(n);
                    }
                    Branch {
                        flow: self.flow_of(&nb),
                        stmts: nb.into_stmts(),
                        end: Key::End(addr(b)),
                    }
                }
                None => Branch {
                    stmts: Vec::new(),
                    flow: Flow::Normal,
                    end: fall,
                },
            })
            .collect()
    }

    /// The branches meet at `to`.
    fn join(&mut self, bs: &mut [Branch], to: Key, at: Span) -> Flow {
        if bs.iter().all(|b| b.flow == Flow::Diverged) {
            return Flow::Diverged;
        }
        for b in bs.iter_mut().filter(|b| b.flow == Flow::Normal) {
            self.edge(b.end, to, self.top(), at, &mut b.stmts);
        }
        Flow::Normal
    }

    fn stmt(&mut self, s: &Stmt, out: &mut Vec<Stmt>) -> Flow {
        self.moving = self.moved_parts(&s.kind);
        let flow = self.stmt_inner(s, out);
        self.moving.clear();
        flow
    }

    fn stmt_inner(&mut self, s: &Stmt, out: &mut Vec<Stmt>) -> Flow {
        let at = s.span;
        let key = addr(s);
        let mid = Key::Mid(key);
        let mut new = s.clone();
        let skip = self.consumed(&s.kind);
        if let (Some(rhs), Some(orig)) = (rhs_mut(&mut new.kind), crate::owned::rhs_of(&s.kind)) {
            self.closure(rhs, orig);
            if let Rhs::Propagate { drops, .. } = rhs {
                *drops = self.exit_names(&skip, mid);
            }
        }
        match &s.kind {
            StmtKind::Drop(_) | StmtKind::Reuse { .. } => {
                // checked Yan Core has neither (D2.1); `check` reports it first
                out.push(new);
                Flow::Normal
            }
            StmtKind::Let { pat, ty, rhs, .. } => {
                let flagged = self.consume(&s.kind);
                out.push(new);
                self.clear_flags(flagged, at, out);
                if let (Rhs::Proj(p), Pat::Bind(x)) = (rhs, pat)
                    && !self.copy.is_copy(ty)
                {
                    let v = own::proj_view(&self.cx.views, p);
                    self.cx.views.insert(x.clone(), v);
                } else if let Pat::Bind(x) = pat {
                    self.cx.views.remove(x);
                }
                if !matches!(rhs, Rhs::Proj(_)) {
                    let ds = yan_check::owned_binders(self.copy, pat, ty);
                    self.declare_group(&ds, key, at, out);
                }
                Flow::Normal
            }
            StmtKind::Assign { place: p, rhs, .. } => {
                let mut flagged = self.consume(&s.kind);
                let x = &p.root;
                let inout = self.local(x).is_none() && p.projs.is_empty();
                match self.local(x).map(|l| l.ty.clone()).or_else(|| {
                    inout
                        .then(|| self.inouts.get(x).map(|(t, _)| t.clone()))
                        .flatten()
                }) {
                    Some(ty) if p.projs.is_empty() => {
                        // The old value goes after the right-hand side is evaluated.
                        if matches!(rhs, Rhs::Atom(Atom::Lit(..))) {
                            self.drop_old(x, at, mid, out);
                            out.push(new);
                        } else {
                            self.tmp += 1;
                            let t = self.names.fresh("_o", self.tmp);
                            let StmtKind::Assign {
                                rhs: r, rhs_span, ..
                            } = new.kind
                            else {
                                unreachable!("matched as an assignment")
                            };
                            out.push(stmt(
                                StmtKind::Let {
                                    mutable: false,
                                    pat: Pat::Bind(t.clone()),
                                    pat_span: at,
                                    ty,
                                    rhs: r,
                                    rhs_span,
                                },
                                at,
                            ));
                            self.clear_flags(mem::take(&mut flagged), at, out);
                            self.drop_old(x, at, mid, out);
                            out.push(stmt(
                                StmtKind::Assign {
                                    moved: Vec::new(),
                                    place: p.clone(),
                                    rhs: Rhs::Move(place(&t, at)),
                                    rhs_span,
                                },
                                at,
                            ));
                        }
                        let parts = self.local(x).map(|l| l.id).into_iter();
                        let parts = parts.flat_map(|id| self.part_flags(id));
                        for f in self.flags.get(x).into_iter().chain(parts) {
                            set_flag(f, true, at, out);
                        }
                    }
                    ty => {
                        let written = ty.and(own::field_path(p));
                        let filled = self.fill(x, written, &mut new.kind, mid);
                        out.push(new);
                        flagged.retain(|f| !filled.contains(f));
                        for f in &filled {
                            set_flag(f, true, at, out);
                        }
                    }
                }
                self.clear_flags(flagged, at, out);
                Flow::Normal
            }
            StmtKind::Rhs(_) | StmtKind::Assert(_) | StmtKind::Asm { .. } | StmtKind::Yield(_) => {
                let flagged = self.consume(&s.kind);
                out.push(new);
                self.clear_flags(flagged, at, out);
                Flow::Normal
            }
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                let mut bs = self.run_branches(vec![Some(then), els.as_ref()], &[], Key::Fall(key));
                let flow = self.join(&mut bs, Key::Join(key), at);
                let (e, t) = (bs.pop().expect("two"), bs.pop().expect("two"));
                let els =
                    (els.is_some() || !e.stmts.is_empty()).then_some(Block { stmts: e.stmts });
                let (then, els) = (Block { stmts: t.stmts }, els);
                let comptime = matches!(s.kind, StmtKind::ComptimeIf { .. });
                let cond = cond.clone();
                out.push(stmt(
                    if comptime {
                        StmtKind::ComptimeIf { cond, then, els }
                    } else {
                        StmtKind::If { cond, then, els }
                    },
                    at,
                ));
                flow
            }
            StmtKind::Match { scrutinee, arms } => {
                let mut bound: Vec<Vec<(Name, own::View)>> = vec![Vec::new(); arms.len()];
                if let Atom::Name(x, _) = scrutinee {
                    let base = own::scrutinee_view(&self.cx.views, x);
                    if self.local(&base.root).is_some() {
                        for ((p, _), b) in arms.iter().zip(&mut bound) {
                            *b = own::pat_views(p, self.copy, self.local(x).map(|l| &l.ty), &base);
                        }
                    }
                }
                let mut bs = self.run_branches(
                    arms.iter().map(|(_, b)| Some(b)).collect(),
                    &bound,
                    Key::Fall(key),
                );
                let flow = self.join(&mut bs, Key::Join(key), at);
                let arms = arms
                    .iter()
                    .zip(bs)
                    .map(|((p, _), b)| (p.clone(), Block { stmts: b.stmts }))
                    .collect();
                out.push(stmt(
                    StmtKind::Match {
                        scrutinee: scrutinee.clone(),
                        arms,
                    },
                    at,
                ));
                flow
            }
            StmtKind::Loop {
                label,
                invariants,
                decreases,
                body,
            } => {
                self.enter_loop(key);
                self.cx.loops.push(Loop {
                    label: label.clone(),
                    pos: self.top(),
                    key,
                    broken: false,
                });
                let mut nb = self.block(body, Vec::new());
                if self.flow_of(&nb) == Flow::Normal {
                    self.edge(
                        Key::End(addr(body)),
                        Key::Head(key),
                        self.top(),
                        at,
                        &mut nb.stmts,
                    );
                }
                let lp = self.cx.loops.pop().expect("pushed above");
                out.push(stmt(
                    StmtKind::Loop {
                        label: label.clone(),
                        invariants: invariants.clone(),
                        decreases: decreases.clone(),
                        body: nb,
                    },
                    at,
                ));
                if lp.broken {
                    Flow::Normal
                } else {
                    Flow::Diverged
                }
            }
            StmtKind::ComptimeFor {
                name,
                ty,
                iter,
                body,
            } => {
                self.enter_loop(key);
                let mut nb = self.block(body, Vec::new());
                if self.flow_of(&nb) == Flow::Normal {
                    self.edge(
                        Key::End(addr(body)),
                        Key::Head(key),
                        self.top(),
                        at,
                        &mut nb.stmts,
                    );
                }
                out.push(stmt(
                    StmtKind::ComptimeFor {
                        name: name.clone(),
                        ty: ty.clone(),
                        iter: iter.clone(),
                        body: nb,
                    },
                    at,
                ));
                Flow::Normal
            }
            StmtKind::Break { label, .. } | StmtKind::Continue { label } => {
                let Some(i) = self
                    .cx
                    .loops
                    .iter()
                    .rposition(|l| l.label == *label)
                    .or(self.cx.loops.len().checked_sub(1))
                else {
                    out.push(new);
                    return Flow::Diverged;
                };
                let (pos, lk) = (self.cx.loops[i].pos, self.cx.loops[i].key);
                self.exit_drops(pos, &skip, at, mid, out);
                let to = if matches!(s.kind, StmtKind::Break { .. }) {
                    self.cx.loops[i].broken = true;
                    Key::Join(lk)
                } else {
                    Key::Head(lk)
                };
                self.edge(mid, to, pos, at, out);
                out.push(new);
                Flow::Diverged
            }
            StmtKind::Jp { name, params, body } => {
                self.cx.jps.insert(
                    name.clone(),
                    Jp {
                        pos: self.here(),
                        key,
                        body: addr(body),
                        falls: false,
                        cont: None,
                        hoisted: false,
                        calls: Vec::new(),
                    },
                );
                let nb = self.block(body, owned_params(params));
                if let Some(jp) = self.cx.jps.get_mut(name) {
                    jp.falls = self.ends.contains(&addr(body));
                }
                out.push(stmt(
                    StmtKind::Jp {
                        name: name.clone(),
                        params: params.clone(),
                        body: nb,
                    },
                    at,
                ));
                Flow::Normal
            }
            StmtKind::Jump { name, .. } => {
                self.resume_point(name);
                // A `par` branch's join point body falls through to the jump's statement too,
                // where what the branch declared after the join point is still the branch's: the
                // jump would drop what it still owns under a binding read after the `par`
                // (#3406). What the jump passes on is no longer the branch's.
                if let Some(&Jp {
                    pos: (si, seen),
                    hoisted: true,
                    ..
                }) = self.cx.jps.get(name)
                {
                    let late = (self.cx.scopes.get(si)).is_some_and(|sc| {
                        (sc.iter().skip(seen)).any(|l| {
                            !skip.contains(&l.name)
                                && (self.flags.contains_key(&l.name) || self.owned(mid, &l.name))
                        })
                    });
                    if late {
                        self.unsupported = Some(
                            "owned locals declared between a falling-through join point and its jump",
                        );
                    }
                }
                let jp = self.cx.jps.get(name).map(|j| (j.pos, j.key));
                self.exit_drops(jp.map_or((0, 0), |j| j.0), &skip, at, mid, out);
                let flagged = self.consume(&s.kind);
                if let Some((pos, jk)) = jp {
                    self.edge(mid, Key::Join(jk), pos, at, out);
                }
                self.clear_flags(flagged, at, out);
                out.push(new);
                Flow::Diverged
            }
            StmtKind::Ret(_) | StmtKind::Fail(_) | StmtKind::Become(_) => {
                self.exit_drops((0, 0), &skip, at, mid, out);
                out.push(new);
                Flow::Diverged
            }
            StmtKind::Unreachable => {
                out.push(new);
                Flow::Diverged
            }
            StmtKind::With {
                handler,
                name,
                dyn_,
                body,
            } => {
                let flagged = self.consume(&s.kind);
                let ty = |n: &str| self.local(n).map(|l| &l.ty);
                let held = self.copy.with_local(handler, ty);
                let nb = self.block(body, held);
                let flow = self.flow_of(&nb);
                out.push(stmt(
                    StmtKind::With {
                        name: name.clone(),
                        dyn_: *dyn_,
                        handler: handler.clone(),
                        body: nb,
                    },
                    at,
                ));
                self.clear_flags(flagged, at, out);
                flow
            }
            StmtKind::Deadline {
                at: when,
                body,
                shield,
            } => {
                let nb = self.block(body, Vec::new());
                let flow = self.flow_of(&nb);
                out.push(stmt(
                    StmtKind::Deadline {
                        at: when.clone(),
                        body: nb,
                        shield: *shield,
                    },
                    at,
                ));
                flow
            }
            StmtKind::Unsafe(body) => {
                let nb = self.block(body, Vec::new());
                let flow = self.flow_of(&nb);
                out.push(stmt(StmtKind::Unsafe(nb), at));
                flow
            }
            StmtKind::Par { concurrent, blocks } => {
                let blocks = blocks.iter().map(|b| self.branch_block(b)).collect();
                out.push(stmt(
                    StmtKind::Par {
                        concurrent: *concurrent,
                        blocks,
                    },
                    at,
                ));
                Flow::Normal
            }
        }
    }

    /// A jump to a join point, directly or from the body of a sibling, whose body falls through:
    /// the statement of the declaring block that holds the jump is where control resumes. The
    /// jump of a sibling body is accounted for where its own join point is jumped to. Only one
    /// such statement is modelled per join point (`joins` copies the others), and locals the
    /// block declared after the join point are dead there.
    fn resume_point(&mut self, name: &Name) {
        let Some(jp) = self.cx.jps.get(name).filter(|j| !j.hoisted) else {
            return;
        };
        let (si, seen) = jp.pos;
        let top = self.cx.tops[si];
        if top.is_jp {
            let from = self
                .cx
                .jps
                .iter_mut()
                .find(|(_, j)| j.key == top.stmt && !j.hoisted);
            if let Some((_, from)) = from
                && !from.calls.contains(name)
            {
                from.calls.push(name.clone());
            }
            return;
        }
        let mut reached = vec![name.clone()];
        let mut i = 0;
        while i < reached.len() {
            let calls = self.cx.jps.get(&reached[i]).map(|j| j.calls.clone());
            for c in calls.into_iter().flatten() {
                if !reached.contains(&c) {
                    reached.push(c);
                }
            }
            i += 1;
        }
        let late = self.cx.scopes[si].len() > seen;
        for n in reached {
            let Some(jp) = self.cx.jps.get(&n).filter(|j| j.falls && !j.hoisted) else {
                continue;
            };
            let unsupported = if jp.cont.is_some_and(|c| c != top.stmt) {
                Some("a falling-through join point jumped to from two statements")
            } else if late && !top.last {
                Some("owned locals declared between a falling-through join point and its jump")
            } else {
                None
            };
            if unsupported.is_some() {
                self.unsupported = unsupported;
                return;
            }
            let names = self.resumed.entry(top.stmt).or_default();
            if !names.contains(&n) {
                names.push(n.clone());
            }
            if let Some(jp) = self.cx.jps.get_mut(&n) {
                jp.cont = Some(top.stmt);
            }
        }
    }

    /// A local owned on entry to a loop but not on every way back to its head is dropped where
    /// the loop body loses it, which the entry edge cannot know: it gets a flag.
    fn enter_loop(&mut self, key: usize) {
        let lost: Vec<Name> = self
            .cx
            .scopes
            .iter()
            .flatten()
            .filter(|l| {
                self.facts.must(Key::Mid(key), l.id) && !self.facts.must(Key::Head(key), l.id)
            })
            .map(|l| l.name.clone())
            .collect();
        for x in lost {
            self.flag_on(&x);
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    fn elab(src: &str) -> String {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = crate::unshadow::module(&m.expect("parses"));
        let out = elaborate(&m).expect("elaborates");
        let diags = yan_check::check_optimized("t.yir", &out);
        assert!(diags.is_empty(), "{diags:?}\n{}", yan_core::print(&out));
        yan_core::print(&out)
    }

    fn has(text: &str, lines: &[&str]) {
        let got: Vec<&str> = text.lines().map(str::trim).collect();
        let mut at = 0;
        for l in lines {
            let Some(i) = got[at..].iter().position(|g| g == l) else {
                panic!("`{l}` missing or out of order in\n{text}")
            };
            at += i + 1;
        }
    }

    /// #4354: the call of a `once` literal takes its environment by `sink` (4.6), so its body
    /// owns its captures on entry, typed as the bindings they captured (a `match` binder here):
    /// a `sink` capture moved on one path only drops on the other path's edge, and a `let`
    /// capture it returns moves out. A plain literal's body drops none of its captures.
    #[test]
    fn a_once_body_owns_its_captures() {
        let src = "module t
            record Box { s: Str }
            fn eat(sink s: Str) -> i64 { ret 1 }
            fn f(let c: bool) -> Unit {
                let a: Str = std.text.concat(let \"ab\", let \"cd\")
                let b: Str = std.text.concat(let \"ef\", let \"gh\")
                let o: Box = Box { s: b }
                match o {
                    Box { s: x } => {
                        let g: once Fn() -> Str = once fn [let a sink x let c]() -> Str {
                            if c {
                                let n: i64 = eat(sink x)
                            }
                            ret a
                        }
                        let r: Str = g()
                        let h: Fn() -> i64 = fn [let a]() -> i64 {
                            ret 1
                        }
                        let k: i64 = h()
                    }
                }
                ret ()
            }";
        let t = elab(src);
        let once = &t[t.find("once fn").expect("printed")..t.find("let r: Str").expect("call")];
        has(
            once,
            &[
                "if c {",
                "let n: i64 = eat(sink x)",
                "} else {",
                "drop x",
                "}",
                "ret a",
            ],
        );
        assert!(!once.contains("drop a"), "{once}");
        let plain = &t[t.find("= fn [let a]").expect("plain")..];
        let plain = &plain[..plain.find('}').expect("closed")];
        assert!(!plain.contains("drop"), "{plain}");
    }

    /// RFC 0216 D1 (#4290): an `inout` parameter owns its old value until it moves it. Moved and
    /// filled again, nothing drops at the assignment; moved on one path only, the other path's
    /// edge drops the value before the meet; never moved, the assignment drops it.
    #[test]
    fn an_inout_parameter_drops_its_old_value_only_where_it_owns_one() {
        let src = "module t
            fn eat(sink ys: List[i64]) -> i64 { ret 1 }
            fn f(inout xs: List[i64]) -> i64 {
                let n: i64 = eat(sink xs)
                xs = std.list.new[i64]()
                ret n
            }
            fn g(inout xs: List[i64], let b: bool) -> i64 {
                if b {
                    let n: i64 = eat(sink xs)
                } else {
                    let m: i64 = 2
                }
                xs = std.list.new[i64]()
                ret 0
            }
            fn h(inout xs: List[i64]) -> Unit {
                xs = std.list.new[i64]()
                ret ()
            }";
        let t = elab(src);
        let body = |f: &str| {
            let at = t.find(&format!("fn {f}(")).expect("printed");
            let end = t[at..].find("\n}").map_or(t.len(), |e| at + e);
            t[at..end].lines().map(str::trim).collect::<Vec<_>>()
        };
        assert!(!body("f").contains(&"drop xs"), "{t}");
        has(
            &body("g").join("\n"),
            &["let m: i64 = 2", "drop xs", "}", "xs = move _o1"],
        );
        assert_eq!(
            body("g").iter().filter(|l| **l == "drop xs").count(),
            1,
            "{t}"
        );
        has(&body("h").join("\n"), &["drop xs", "xs = move _o1"]);
    }

    const LOUD: &str = "module t
            record Loud { n: i64 }
            impl Drop for Loud { fn drop(inout self: Loud) -> Unit { ret () } }
            fn make(let n: i64) -> Loud {
                let l: Loud = Loud { n: n }
                ret l
            }
            fn size(let l: Loud) -> i64 { ret 1 }
            fn add(let l: Loud, let n: i64) -> i64 { ret n }
            fn show(let n: i64) -> Unit { ret () }
            fn eat(sink l: Loud) -> i64 { ret 1 }";

    /// 5.3 (#1628): a temporary drops where its statement ends, last made first, and a discarded
    /// value at once.
    #[test]
    fn a_temporary_drops_at_the_end_of_its_statement() {
        let t = elab(&format!(
            "{LOUD}
            fn f() -> Unit {{
                let _t1: Loud = make(let 1)
                let _t2: i64 = size(let _t1)
                let _t3: Loud = make(let 2)
                let _t4: i64 = add(let _t3, let _t2)
                show(let _t4)
                let _w5: Loud = make(let 3)
                show(let 0)
                ret ()
            }}"
        ));
        has(
            &t,
            &[
                "show(let _t4)",
                "drop _t3",
                "drop _t1",
                "let _w5: Loud = make(let 3)",
                "drop _w5",
                "show(let 0)",
            ],
        );
        assert_eq!(t.matches("drop _t1").count(), 1, "{t}");
    }

    /// A statement whose value a join point receives ends in the join point's body, where the
    /// rest of the function is; a condition's temporaries drop before its branches run.
    #[test]
    fn a_temporary_follows_its_statement_through_a_join_point() {
        let t = elab(&format!(
            "{LOUD}
            fn f(let c: bool) -> Unit {{
                let _t1: Loud = make(let 1)
                jp _k2(sink _v3: i64) {{
                    let _t4: i64 = add(let _t1, let _v3)
                    show(let _t4)
                    show(let 0)
                    let _t5: Loud = make(let 2)
                    let _t6: i64 = size(let _t5)
                    let _t7: bool = gt_i64(let _t6, let 0)
                    if _t7 {{
                        show(let 1)
                    }}
                    ret ()
                }}
                if c {{ jump _k2(3) }} else {{ jump _k2(4) }}
            }}"
        ));
        has(
            &t,
            &[
                "show(let _t4)",
                "drop _t1",
                "show(let 0)",
                "let _t7: bool = gt_i64(let _t6, let 0)",
                "drop _t5",
                "if _t7 {",
            ],
        );
        assert_eq!(t.matches("drop _t").count(), 2, "{t}");
    }

    /// A temporary moved on some paths only drops under its flag at the end of the statement, and
    /// the scope's end drops nothing twice.
    #[test]
    fn a_temporary_moved_on_one_path_drops_under_its_flag() {
        let t = elab(&format!(
            "{LOUD}
            fn f(let c: bool) -> Unit {{
                let _t1: Loud = make(let 1)
                if c {{
                    let n: i64 = eat(sink _t1)
                }}
                show(let 0)
                ret ()
            }}"
        ));
        has(
            &t,
            &["if _d0 {", "drop _t1", "}", "_d0 = false", "show(let 0)"],
        );
    }

    #[test]
    fn a_binder_that_hides_a_local_is_its_own_local() {
        // #3653: an inner `let`, a second `let` in one block and a `match` arm binder of a name
        // in scope each own their value; both bindings drop, and the outer one is the one read.
        let src = "module t
            sum Opt { Full { value: Str }, Empty }
            fn size(let s: Str) -> i64 { ret 1 }
            fn f(sink xs: List[List[i64]], let b: bool) -> i64 {
                let cs: Str = \"a\"
                if b {
                    let cs: List[i64] = xs[0]
                    let n: i64 = std.list.len[i64](let cs)
                }
                let cs: Str = \"bc\"
                let m: Opt = Full { value: cs }
                match m {
                    Full { value: cs } => { let k: i64 = size(let cs) }
                    Empty => {}
                }
                let r: i64 = size(let cs)
                ret r
            }";
        let t = elab(src);
        has(
            &t,
            &[
                "let cs: Str = \"a\"",
                "let cs_1: List[i64] = xs[0]",
                "let n: i64 = std.list.len[i64](let cs_1)",
                "let cs_2: Str = \"bc\"",
                "let m: Opt = Full { value: cs_2 }",
                "Full { value: cs_2_1 } => {",
                "let k: i64 = size(let cs_2_1)",
                "let r: i64 = size(let cs_2)",
            ],
        );
    }

    #[test]
    fn cleanup_names_do_not_reuse_source_names() {
        let src = "module t
            @linear
            record Resource { n: i64 }
            fn close(sink r: Resource) -> Unit { ret () }
            fn f(let _d0: bool) -> Unit {
                let r: Resource = Resource { n: 1 }
                if _d0 { close(sink r) }
                ret ()
            }";
        let text = elab(src);
        assert!(text.contains("var _d1: bool = true"), "{text}");
        assert!(text.contains("if _d1 {"), "{text}");
    }

    #[test]
    fn each_flag_of_a_tuple_pattern_guards_its_own_binder() {
        // RFC 0173 D3 review: two owned names declared together, the first moved on one path and
        // the second kept to return. Each flag guards its own name, here, in the check after the
        // optimiser and in `drop_flags`, which the backends read.
        let guard = "module t\nrecord Guard { n: i64 }\nimpl Drop for Guard {\n fn drop(inout self: Guard) -> Unit {\n  ret ()\n }\n}\n\
             fn take(sink g: Guard) -> Unit {\n ret ()\n}\n";
        let tuple = format!(
            "{guard}fn f(let c: bool, sink x: Guard, sink y: Str) -> Str {{\n\
             let (a, b): Tuple(Guard, Str) = (x, y)\n if c {{\n  let u: Unit = take(sink a)\n }}\n ret b\n}}\n"
        );
        let params = format!(
            "{guard}fn f(let c: bool, sink a: Guard, sink b: Str) -> Str {{\n\
             if c {{\n  let u: Unit = take(sink a)\n }}\n ret b\n}}\n"
        );
        for src in [tuple, params] {
            let t = elab(&src);
            has(
                &t,
                &[
                    "var _d0: bool = true",
                    "var _d1: bool = true",
                    "_d0 = false",
                    "if _d0 {",
                    "drop a",
                ],
            );
            let (m, d) = yan_core::parse("t.yir", &t);
            assert!(d.is_empty(), "{d:?}");
            let m = m.expect("parses");
            let f = m
                .items
                .iter()
                .find_map(|it| match &it.kind {
                    ItemKind::Fn(f) if f.path == ["f"] => Some(f),
                    _ => None,
                })
                .expect("f");
            let flags =
                yan_check::drop_flags(&own::ctors(&m.items), &f.params, f.body.as_ref().unwrap());
            assert_eq!(flags.get("a").map(String::as_str), Some("_d0"), "{t}");
            assert_eq!(flags.get("b").map(String::as_str), Some("_d1"), "{t}");
        }
    }

    #[test]
    fn a_declared_ref_record_is_dropped_like_any_record() {
        let t = elab(
            "module t\nrecord Ref[T: Type] { value: T }\nfn f() -> Unit {\n\
             let k: Str = \"k\"\n let r: Ref[Str] = Ref { value: k }\n ret ()\n}\n",
        );
        has(
            &t,
            &["let r: Ref[Str] = Ref { value: k }", "drop r", "ret ()"],
        );
    }

    #[test]
    fn the_rest_of_a_partly_moved_value_drops_where_the_whole_value_would() {
        let t = elab(
            "module t\nfn f(sink p: Tuple(Str, Str)) -> Unit {\n let a: Str = p._0\n let k: Str = \"k\"\n\
             var x: Str = move a\n ret ()\n}\n",
        );
        has(&t, &["drop x", "drop k", "drop p except (_0)"]);
    }

    /// #1628: a field that moves in one branch, and another after it. The local stays whole but for
    /// them, and its one drop skips the first where its flag says that it moved.
    #[test]
    fn a_part_moved_on_some_paths_has_a_flag() {
        let t = elab(
            "module t\nfn eat(sink s: Str) -> i64 { ret 1 }\n\
             fn f(sink p: Tuple(Str, Str, Str), let c: bool) -> Unit {\n\
             if c {\n let a: Str = p._0\n let n: i64 = eat(sink a)\n }\n\
             let b: Str = p._1\n let m: i64 = eat(sink b)\n ret ()\n}\n",
        );
        has(
            &t,
            &[
                "var _q0: bool = true",
                "if c {",
                "let n: i64 = eat(sink a)",
                "_q0 = false",
                "let m: i64 = eat(sink b)",
                "drop p except (_0 if _q0, _1)",
            ],
        );
        assert_eq!(t.matches("drop p").count(), 1, "{t}");
    }

    /// A pattern that rules a part out says nothing of it, so the arms that meet agree and the
    /// part needs no flag.
    #[test]
    fn a_part_of_another_variant_needs_no_flag() {
        let t = elab(
            "module t\nfn eat(sink s: Str) -> i64 { ret 1 }\n\
             fn f(sink o: Tuple(Option[Str], Str)) -> Unit {\n let v: Option[Str] = o._0\n\
             match v {\n Some { value: x } => {\n  let n: i64 = eat(sink x)\n }\n\
             None => {\n }\n }\n ret ()\n}\n",
        );
        assert!(!t.contains("_q0"), "{t}");
        has(&t, &["drop o except (_0.Some.value)", "ret ()"]);
    }

    /// `move p.f` leaves the other fields, as a move through a view does (#1715).
    #[test]
    fn a_direct_part_move_drops_the_other_fields() {
        let t = elab(
            "module t\nfn f(sink p: Tuple(Str, Str)) -> Unit {\n var x: Str = move p._0\n ret ()\n}\n",
        );
        has(&t, &["drop x", "drop p except (_0)"]);
        let t = elab(
            "module t\nfn f(sink p: Tuple(Str, Str)) -> Unit {\n var x: Str = move p._0\n\
             var y: Str = move p._1\n ret ()\n}\n",
        );
        has(&t, &["drop y", "drop x", "drop p except (_0, _1)"]);
    }

    #[test]
    fn scope_exit_in_reverse_order_and_before_ret() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Str {\n var s: Str = \"a\"\n var u: Str = \"b\"\n\
             if c {\n  let k: Str = std.text.concat(let s, let u)\n  ret k\n }\n ret s\n}\n",
        );
        has(
            &t,
            &[
                "let k: Str = std.text.concat(let s, let u)",
                "drop u",
                "drop s",
                "ret k",
            ],
        );
        has(&t, &["}", "drop u", "ret s"]);
    }

    #[test]
    fn assignment_drops_the_old_value_after_the_right_hand_side() {
        let t = elab(
            "module t\nfn f(let a: Str) -> Str {\n var s: Str = \"a\"\n\
             s = std.text.concat(let s, let a)\n ret s\n}\n",
        );
        has(
            &t,
            &[
                "let _o1: Str = std.text.concat(let s, let a)",
                "drop s",
                "s = move _o1",
                "ret s",
            ],
        );
    }

    #[test]
    fn a_conditional_move_drops_on_the_branch_edge() {
        let t = elab(
            "module t\nfn g(sink s: Str, let c: bool) -> Unit {\n if c {\n  let t: Str = move s\n  ret ()\n }\n ret ()\n}\n\
             fn h(sink s: Str, let c: bool) -> Unit {\n if c {\n  let t: Str = move s\n  let n: i64 = 1\n }\n ret ()\n}\n",
        );
        has(
            &t,
            &[
                "let t: Str = move s",
                "drop t",
                "ret ()",
                "}",
                "drop s",
                "ret ()",
            ],
        );
        assert!(!t.contains("_d0"), "{t}");
    }

    #[test]
    fn a_generated_flag_is_fresh_across_the_body() {
        let t = elab(
            "module t\nrecord Guard { n: i64 }\nimpl Drop for Guard {\n fn drop(inout self: Guard) -> Unit {\n  ret ()\n }\n}\n\
             fn take(sink g: Guard) -> Unit {\n ret ()\n}\n\
             fn f(sink g: Guard, let c: bool, let _d0: bool) -> Unit {\n if c {\n  let u: Unit = take(sink g)\n }\n var _d1: bool = true\n ret ()\n}\n",
        );
        has(
            &t,
            &[
                "var _d2: bool = true",
                "_d2 = false",
                "var _d1: bool = true",
                "if _d2 {",
                "drop g",
            ],
        );
    }

    #[test]
    fn a_type_with_a_custom_drop_gets_a_flag() {
        let t = elab(
            "module t\nrecord Guard { n: i64 }\nimpl Drop for Guard {\n fn drop(inout self: Guard) -> Unit {\n  ret ()\n }\n}\n\
             fn take(sink g: Guard) -> Unit {\n ret ()\n}\n\
             fn f(sink g: Guard, let c: bool) -> Unit {\n if c {\n  let u: Unit = take(sink g)\n }\n ret ()\n}\n",
        );
        has(
            &t,
            &[
                "var _d0: bool = true",
                "let u: Unit = take(sink g)",
                "_d0 = false",
                "if _d0 {",
                "drop g",
                "}",
                "ret ()",
            ],
        );
    }

    #[test]
    fn the_body_of_a_with_drops_its_handler_on_every_way_out() {
        let t = elab(
            "module t\n@capability\ntrait Counter {\n fn bump(let self: Self) -> i64\n}\n\
             record Named { name: Str }\nimpl Counter for Named {\n\
             fn bump(let self: Named) -> i64 {\n  ret 1\n }\n}\n\
             fn g(let n: i64) -> i64 fail Str {\n ret n\n}\n\
             fn f(sink h: Named, let c: bool) -> i64 fail Str {\n let late: Str = \"a\"\n\
             with counter = h {\n  let s: Str = \"b\"\n  if c {\n   ret 1\n  }\n\
             let n: i64 = g(let 2)?\n }\n ret 0\n}\n",
        );
        // The handler goes after the locals of the body and before those the function declared
        // earlier, however early its own name was declared.
        has(&t, &["let _w0: Named = h", "with counter = _w0 {"]);
        has(
            &t,
            &["if c {", "drop s", "drop _w0", "drop late", "ret 1", "}"],
        );
        has(&t, &["let n: i64 = g(let 2)? drop s, _w0, late"]);
        has(&t, &["drop s", "drop _w0", "}", "drop late", "ret 0"]);
        assert!(!t.contains("drop h"), "{t}");
    }

    #[test]
    fn propagation_lists_the_owned_locals_for_its_failing_edge() {
        let t = elab(
            "module t\nrecord E { n: i64 }\nfn g(let a: Str) -> i64 fail E {\n ret 1\n}\n\
             fn f(let c: bool) -> i64 fail E {\n let s: Str = \"a\"\n let u: Str = \"b\"\n\
             let x: i64 = g(let s)?\n ret x\n}\n",
        );
        has(&t, &["let x: i64 = g(let s)? drop u, s"]);
        has(&t, &["drop u", "drop s", "ret x"]);
    }

    #[test]
    fn a_result_payload_bound_by_match_is_not_dropped_twice() {
        let t = elab(
            "module t\nrecord Bad { pub code: i64 }\nfn mk(let x: i64) -> Str fail Bad {\n let s: Str = \"a\"\n ret s\n}\n\
             fn f() -> Str {\n let r: Result[Str, Bad] = try mk(let 1)\n\
             match r {\n Ok { value: v } => {\n  ret v\n }\n Err { error: e } => {\n  let z: Str = \"e\"\n  ret z\n }\n }\n}\n",
        );
        has(&t, &["Ok { value: v } => {", "ret v"]);
        has(
            &t,
            &[
                "Err { error: e } => {",
                "let z: Str = \"e\"",
                "drop r",
                "ret z",
            ],
        );
        assert_eq!(t.matches("drop r except (Ok.value)").count(), 1, "{t}");
    }

    #[test]
    fn a_value_whose_payload_a_jump_moves_drops_after_the_meet() {
        let t = elab(
            "module t\nrecord Bad { pub code: i64 }\nfn mk(let x: i64) -> Str fail Bad {\n let s: Str = \"a\"\n ret s\n}\n\
             fn f() -> Unit {\n let r: Result[Str, Bad] = try mk(let 1)\n\
             jp k(let v: Str) {\n  let a: Str = move v\n  ret ()\n }\n\
             match r {\n Ok { value: o } => {\n  jump k(o)\n }\n Err { error: e } => {\n  let z: Str = \"e\"\n  jump k(z)\n }\n }\n}\n",
        );
        assert!(!t.contains("_d0") && !t.contains("_q0"), "{t}");
        has(&t, &["drop a", "drop r except (Ok.value)", "ret ()"]);
        assert_eq!(t.matches("drop r").count(), 1, "{t}");
    }

    #[test]
    fn a_jump_that_owns_a_custom_drop_value_leaves_it_to_a_flag() {
        let t = elab(
            "module t\nrecord Guard { n: i64 }\nimpl Drop for Guard {\n fn drop(inout self: Guard) -> Unit {\n  ret ()\n }\n}\n\
             fn take(sink g: Guard) -> Unit {\n ret ()\n}\n\
             fn f(sink g: Guard, let c: bool) -> Unit {\n jp k() {\n  ret ()\n }\n\
             if c {\n  let u: Unit = take(sink g)\n  jump k()\n }\n jump k()\n}\n",
        );
        has(
            &t,
            &[
                "var _d0: bool = true",
                "jp k() {",
                "if _d0 {",
                "drop g",
                "ret ()",
            ],
        );
        has(
            &t,
            &["let u: Unit = take(sink g)", "_d0 = false", "jump k()"],
        );
    }

    #[test]
    fn code_after_a_jump_to_a_falling_through_join_point_is_kept() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n let s: Str = \"a\"\n jp k() {\n  let w: Str = \"c\"\n }\n\
             if c { jump k() } else { jump k() }\n let x: Str = \"d\"\n ret ()\n}\n",
        );
        has(&t, &["let w: Str = \"c\"", "drop w", "}"]);
        has(&t, &["let x: Str = \"d\"", "drop x", "drop s", "ret ()"]);
        assert_eq!(t.matches("drop s").count(), 1, "{t}");
    }

    #[test]
    fn a_falling_through_body_that_consumes_an_owned_local_leaves_it_gone_after() {
        let t = elab(
            "module t\nfn take(sink p: Str) -> Unit {\n ret ()\n}\n\
             fn f(let c: bool) -> Unit {\n let s: Str = \"a\"\n jp k() {\n  let u: Unit = take(sink s)\n }\n\
             if c { jump k() } else { jump k() }\n let x: Str = \"d\"\n ret ()\n}\n",
        );
        assert_eq!(t.matches("drop s").count(), 0, "{t}");
        assert_eq!(t.matches("drop x").count(), 1, "{t}");
    }

    #[test]
    fn owned_locals_between_a_falling_through_join_point_and_code_after_it_live_on() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n jp k() {\n  let w: Str = \"c\"\n }\n\
             let y: Str = \"b\"\n if c { jump k() } else { jump k() }\n let x: Str = \"d\"\n ret ()\n}\n",
        );
        has(&t, &["let x: Str = \"d\"", "drop x", "drop y", "ret ()"]);
        assert_eq!(t.matches("drop y").count(), 1, "{t}");
        assert_eq!(t.matches("drop w").count(), 1, "{t}");
    }

    #[test]
    fn a_join_point_jumped_to_from_two_statements_is_copied_per_statement() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n let s: Str = \"a\"\n jp k() {\n  let w: Str = \"c\"\n }\n\
             if c { jump k() } else { jump k() }\n let y: Str = \"b\"\n if c { jump k() } else { jump k() }\n let x: Str = \"d\"\n ret ()\n}\n",
        );
        assert_eq!(t.matches("drop w").count(), 2, "{t}");
        assert_eq!(t.matches("drop s").count(), 1, "{t}");
        assert_eq!(t.matches("drop y").count(), 1, "{t}");
        assert_eq!(t.matches("drop x").count(), 1, "{t}");
    }

    #[test]
    fn a_falling_through_join_point_jumped_to_from_a_sibling_resumes_after_the_sibling_jump() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n let s: Str = \"a\"\n jp k() {\n  let w: Str = \"c\"\n }\n\
             jp m() {\n  jump k()\n }\n if c { jump m() } else { jump k() }\n let x: Str = \"d\"\n ret ()\n}\n",
        );
        has(&t, &["let w: Str = \"c\"", "drop w", "}"]);
        assert_eq!(t.matches("drop s").count(), 1, "{t}");
        assert_eq!(t.matches("drop x").count(), 1, "{t}");
    }

    #[test]
    fn the_check_verifies_code_after_a_jump_to_a_falling_through_join_point() {
        let src = "module t\nfn f(let c: bool) -> Unit {\n let s: Str = \"a\"\n jp k() {\n  let w: Str = \"c\"\n  drop w\n }\n\
                   if c { jump k() } else { jump k() }\n let x: Str = \"d\"\n drop s\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let diags = yan_check::check_optimized("t.yir", &m.expect("parses"));
        assert_eq!(diags.len(), 1, "{diags:?}");
    }

    #[test]
    fn a_join_point_that_falls_through_drops_what_its_block_declared_before_it() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n if c {\n  let s: Str = \"a\"\n\
             jp k() {\n   let u: Str = \"b\"\n   jp m() {\n    let w: Str = \"c\"\n   }\n   jump m()\n  }\n\
             let x: Str = \"d\"\n  jump k()\n }\n ret ()\n}\n",
        );
        has(
            &t,
            &[
                "let w: Str = \"c\"",
                "drop w",
                "}",
                "jump m()",
                "drop u",
                "}",
            ],
        );
        has(
            &t,
            &[
                "let x: Str = \"d\"",
                "drop x",
                "jump k()",
                "drop s",
                "}",
                "ret ()",
            ],
        );
        assert_eq!(t.matches("drop s").count(), 1, "{t}");
        assert_eq!(t.matches("drop x").count(), 1, "{t}");
    }

    #[test]
    fn a_par_branch_else_binding_lives_to_the_end_of_the_scope() {
        let t = elab(
            "module t\nrecord Bad { pub code: i64 }\nfn mk(let x: i64) -> Str fail Bad {\n let s: Str = \"a\"\n ret s\n}\n\
             fn f(cap io: Io) -> Unit {\n par {\n  {\n   let _t: Result[Str, Bad] = try mk(let 1)\n   jp k(sink v: Str) {\n    let r: Str = move v\n   }\n   match _t {\n    Ok { value: o } => {\n     jump k(o)\n    }\n    Err { error: _ } => {\n     let z: Str = \"e\"\n     jump k(z)\n    }\n   }\n  }\n }\n std.io.print(cap io, let r)\n ret ()\n}\n",
        );
        has(&t, &["std.io.print(cap io, let r)", "drop r", "ret ()"]);
    }

    #[test]
    fn a_par_branch_matching_its_join_point_parameter_keeps_it_whole_on_every_jump() {
        // `v = (f() else -1) else 7` in a `par` branch (#4276): the copy payload bound from the
        // hoisted join point's parameter moves nothing, so both jumps reach `k6` with `v3` owned.
        let t = elab(
            "module t\nfn f(cap io: Io) -> Unit {\n par {\n  {\n   let o: Option[i64] = Some { value: 5 }\n\
             jp k2(sink v3: Option[i64]) {\n    jp k6(sink v7: i64) {\n     let v: i64 = v7\n    }\n\
             match v3 {\n     Some { value: o8 } => {\n      jump k6(o8)\n     }\n     None => {\n\
             jump k6(7)\n     }\n    }\n   }\n   jump k2(o)\n  }\n }\n std.io.print(cap io, let v)\n ret ()\n}\n",
        );
        assert_eq!(t.matches("drop v3").count(), 1, "{t}");
        assert!(!t.contains("rest v3"), "{t}");
    }

    /// `v = (f() else e -> d) else d` in a `par` branch, with a payload that is not copy
    /// (#4279), as the elaborator writes it: `k6` sits at the top of the body of `k2`.
    const NESTED_ELSE: &str = "module t\nfn f(cap io: Io) -> Unit {\n par {\n  {\n\
         let o: Option[Str] = Some { value: \"five\" }\n   jp k2(sink v3: Option[Str]) {\n\
         jp k6(sink v7: Str) {\n     let v: Str = move v7\n    }\n    match v3 {\n\
         Some { value: o8 } => {\n      jump k6(o8)\n     }\n     None => {\n\
         jump k6(\"none\")\n     }\n    }\n   }\n   jump k2(o)\n  }\n }\n\
         std.io.print(cap io, let v)\n ret ()\n}\n";

    fn count_line(text: &str, line: &str) -> usize {
        text.lines().filter(|l| l.trim() == line).count()
    }

    #[test]
    fn a_par_branch_nested_else_binding_lives_to_the_end_of_the_scope() {
        // On main `drop v` ended the body of `k6`, and `v` was read after the `par`: the
        // interpreter read a cleared register, `--ub` reported ub(8) and native code read freed
        // memory. The check walks `k6` as part of the branch too, so it accepts the drop after
        // the read and nothing else.
        let t = elab(NESTED_ELSE);
        has(&t, &["std.io.print(cap io, let v)", "drop v", "ret ()"]);
        assert_eq!(count_line(&t, "drop v"), 1, "{t}");
    }

    #[test]
    fn three_nested_else_join_points_of_a_par_branch_all_declare_into_its_scope() {
        let t = elab(
            "module t\nfn f(cap io: Io) -> Unit {\n par {\n  {\n\
             let o: Option[Option[Str]] = None\n   jp k2(sink v3: Option[Option[Str]]) {\n\
             jp k6(sink v7: Option[Str]) {\n     jp k10(sink v11: Str) {\n\
             let v: Str = move v11\n     }\n     match v7 {\n      Some { value: o12 } => {\n\
             jump k10(o12)\n      }\n      None => {\n       jump k10(\"b\")\n      }\n     }\n\
             }\n    match v3 {\n     Some { value: o8 } => {\n      jump k6(o8)\n     }\n\
             None => {\n      let n: Option[Str] = Some { value: \"a\" }\n      jump k6(n)\n\
             }\n    }\n   }\n   jump k2(o)\n  }\n }\n std.io.print(cap io, let v)\n ret ()\n}\n",
        );
        has(&t, &["std.io.print(cap io, let v)", "drop v", "ret ()"]);
        assert_eq!(count_line(&t, "drop v"), 1, "{t}");
    }

    #[test]
    fn a_join_point_in_an_arm_of_a_par_branch_keeps_its_own_scope() {
        // Only the join points at the top of the branch, or of such a body, are part of it: one
        // in a `match` arm of the branch is a scope of its own and drops what it binds there.
        let t = elab(
            "module t\nfn f(cap io: Io, let c: bool) -> Unit {\n par {\n  {\n   if c {\n\
             let o: Option[Str] = None\n    jp k2(sink v3: Option[Str]) {\n\
             jp k6(sink v7: Str) {\n      let u: Str = move v7\n      std.io.print(cap io, let u)\n\
             }\n     match v3 {\n      Some { value: o8 } => {\n       jump k6(o8)\n      }\n\
             None => {\n       jump k6(\"none\")\n      }\n     }\n    }\n    jump k2(o)\n   }\n\
             }\n }\n ret ()\n}\n",
        );
        has(&t, &["std.io.print(cap io, let u)", "drop u", "}"]);
        assert_eq!(count_line(&t, "drop u"), 1, "{t}");
    }

    #[test]
    fn the_check_walks_a_nested_join_point_of_a_par_branch_as_part_of_it() {
        // The elaborated program, with `v` dropped in the body of `k6` as well: before #4279 the
        // check saw a `v` local to `k6`, and an unknown name after the `par`, and accepted it.
        let good = elab(NESTED_ELSE);
        let twice = good.replacen(
            "let v: Str = move v7\n",
            "let v: Str = move v7\n            drop v\n",
            1,
        );
        assert_ne!(twice, good);
        let diags = check(&twice);
        assert_eq!(diags.len(), 1, "{diags:?}\n{twice}");
        assert!(
            diags[0]
                .message
                .contains("`v` was already consumed or dropped"),
            "{diags:?}"
        );
        // Not dropped after the `par`: the leak is where the function leaves, not where `k6` ends.
        let leak: String = good
            .lines()
            .filter(|l| l.trim() != "drop v")
            .map(|l| format!("{l}\n"))
            .collect();
        let diags = check(&leak);
        assert_eq!(diags.len(), 1, "{diags:?}\n{leak}");
        assert!(
            diags[0].message.contains("`v` is not consumed or dropped") && diags[0].span.line > 20,
            "{diags:?}\n{leak}"
        );
    }

    #[test]
    fn a_copy_field_bound_by_a_pattern_passes_to_a_jump_without_moving_the_scrutinee() {
        let t = elab(
            "module t\nsum Sh { A { x: i64 }, B { x: i64, y: i64 } }\nfn f(let c: bool, let a: i64) -> i64 {\n let s: Sh = B { x: a, y: a }\n var r: i64 = 0\n match s {\n  A { x: p } => {\n   r = p\n  }\n  B { x: q, y: w } => {\n   jp k(let v: i64) {\n    r = v\n   }\n   if c {\n    jump k(w)\n   } else {\n    jump k(q)\n   }\n  }\n }\n ret r\n}\n",
        );
        assert_eq!(t.matches("drop s").count(), 1, "{t}");
    }

    #[test]
    fn break_and_continue_drop_the_loop_body_locals() {
        let t = elab(
            "module t\nfn f(let c: bool) -> Unit {\n loop 'a {\n  let s: Str = \"x\"\n  if c {\n   break 'a\n  }\n  continue 'a\n }\n ret ()\n}\n",
        );
        has(&t, &["drop s", "break 'a"]);
        has(&t, &["drop s", "continue 'a"]);
    }

    #[test]
    fn the_check_rejects_a_missing_and_a_repeated_drop() {
        let bad = |src: &str| {
            let (m, d) = yan_core::parse("t.yir", src);
            assert!(d.is_empty(), "{d:?}");
            yan_check::check_optimized("t.yir", &m.expect("parses"))
        };
        let leak = bad("module t\nfn f() -> Unit {\n let s: Str = \"a\"\n ret ()\n}\n");
        assert_eq!(leak.len(), 1, "{leak:?}");
        let twice =
            bad("module t\nfn f() -> Unit {\n let s: Str = \"a\"\n drop s\n drop s\n ret ()\n}\n");
        assert_eq!(twice.len(), 1, "{twice:?}");
        assert!(
            bad("module t\nfn f() -> Unit {\n let s: Str = \"a\"\n drop s\n ret ()\n}\n")
                .is_empty()
        );
    }

    fn check(src: &str) -> Vec<yan_diag::Diagnostic> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        yan_check::check_optimized("t.yir", &m.expect("parses"))
    }

    #[test]
    fn the_check_needs_each_part_that_moved_in_the_drop() {
        let bad = |body: &str| {
            check(&format!(
                "module t\nfn f(sink p: Tuple(Str, Str), let c: bool) -> Unit {{\n let a: Str = p._0\n let b: Str = p._1\n{body} ret ()\n}}\n"
            ))
        };
        let both = " var x: Str = move a\n var y: Str = move b\n drop y\n drop x\n drop p except (_0, _1)\n";
        assert!(bad(both).is_empty());
        for (what, body) in [
            ("missing", " var x: Str = move a\n drop x\n drop p\n"),
            (
                "never moved",
                " var x: Str = move a\n drop x\n drop p except (_0, _1)\n",
            ),
            (
                "moved twice",
                " var x: Str = move a\n var y: Str = move a\n drop y\n drop x\n drop p except (_0)\n",
            ),
            (
                "moved after the drop",
                " drop p\n var x: Str = move a\n drop x\n",
            ),
            ("leak", " var x: Str = move a\n drop x\n"),
            (
                "moved on one path",
                " if c {\n  var x: Str = move a\n  drop x\n }\n drop p except (_0)\n",
            ),
        ] {
            let got = bad(body);
            assert_eq!(got.len(), 1, "{what}: {got:?}");
        }
        let flagged = |set: &str, flag: &str| {
            bad(&format!(
                " var q: bool = true\n if c {{\n  var x: Str = move a\n{set}  drop x\n }}\n drop p except (_0{flag})\n"
            ))
        };
        assert!(flagged("  q = false\n", " if q").is_empty());
        assert_eq!(flagged("", " if q").len(), 1);
    }

    /// Two locals of one name, each with a flag for the same part.
    #[test]
    fn the_check_tells_locals_of_one_name_apart() {
        let two = |second: &str| {
            let one = |flag: &str, listed: &str| {
                format!(
                    " if c {{\n  let p: Tuple(Str, Str) = mk()\n  let a: Str = p._0\n  var {flag}: bool = true\n  if d {{\n   var x: Str = move a\n   {flag} = false\n   drop x\n  }}\n  drop p except (_0 if {listed})\n }}\n"
                )
            };
            check(&format!(
                "module t\nfn mk() -> Tuple(Str, Str) {{\n let t: Tuple(Str, Str) = (\"a\", \"b\")\n ret t\n}}\nfn f(let c: bool, let d: bool) -> Unit {{\n{}{} ret ()\n}}\n",
                one("q", "q"),
                one("r", second)
            ))
        };
        let good = two("r");
        assert!(good.is_empty(), "{good:?}");
        assert!(!two("q").is_empty());
    }

    #[test]
    fn the_check_takes_each_field_a_record_pattern_binds() {
        let bad = |body: &str| {
            check(&format!(
                "module t\nrecord P {{ pub a: Str, pub b: Str }}\nfn f(sink p: P) -> Unit {{\n match p {{\n  P {{ a: x, b: y }} => {{\n{body}  }}\n }}\n ret ()\n}}\n"
            ))
        };
        assert!(
            bad("   var u: Str = move x\n   var v: Str = move y\n   drop v\n   drop u\n   drop p except (a, b)\n")
                .is_empty()
        );
        assert!(!bad("   var u: Str = move x\n   drop u\n   drop p\n").is_empty());
    }

    /// A drop ahead of the `ret` that moves a part lists it, and only then.
    #[test]
    fn the_check_takes_a_part_that_leaves_with_the_exit() {
        let of = |b: &str| {
            check(&format!(
                "module t\nsum S {{ A {{ a: Str, n: Str }}, B {{ b: Str }} }}\nfn f(sink p: S) -> Str {{\n match p {{\n  A {{ a: x, n: y }} => {{\n   var u: Str = move x\n   drop p except (A.a)\n   ret u\n  }}\n  B {{ b: z }} => {{\n   {b}\n  }}\n }}\n}}\n"
            ))
        };
        let good = of("drop p except (B.b)\n   ret z");
        assert!(good.is_empty(), "{good:?}");
        let kept = of("let w: Str = \"w\"\n   drop p except (B.b)\n   ret w");
        assert_eq!(kept.len(), 1, "{kept:?}");
    }
}
