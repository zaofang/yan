//! The owned fact for drop elaboration (RFC 0054 D3, stage 4): each body, and each closure body
//! in it, lowered to a `yan-flow` graph and solved once before `drops` rewrites it.
//!
//! The graph mirrors the rewrite's walk: an owned local is a [`Binding`] defined where it is
//! declared, a consumption is a move of the local (or of the local a view stands for), and a
//! whole-value assignment redefines it. Each part some statement moves out of a local is a binding
//! of its own, defined with the local and moved by itself; where the local goes, or its value is a
//! variant without the part, the part is vacated, which agrees with either answer. The rewrite asks for ownership at [`Key`]s, which are
//! addresses of the body's statements and blocks; both walks see the same tree.

use std::collections::{HashMap, HashSet};

use crate::temps::Ends;
use yan_check::own;
use yan_core::ast::*;
use yan_flow::{Binding, Cfg, Event, Node, Owned, Point, Site};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Key {
    /// After a statement's own consumption, before what it defines.
    Mid(usize),
    /// The end of a block, where the bodies of its join points that fall through have rejoined.
    End(usize),
    /// After a statement some jump inside it left for a falling-through join point of its block.
    After(usize),
    /// Where the arms of an `if` or `match`, the `break`s of a loop, or the jumps to a join point
    /// meet.
    Join(usize),
    Head(usize),
    /// The edge an `if` without `else` takes when its condition is false.
    Fall(usize),
    /// Where temporaries drop (`temps`): before a statement, after it, or as a block starts.
    Before(usize),
    Ended(usize),
    Enter(usize),
}

pub(crate) fn addr<T>(x: &T) -> usize {
    x as *const T as usize
}

pub(crate) fn owned_params(params: &[Param]) -> Vec<(Name, Type)> {
    params
        .iter()
        .filter_map(|p| match p {
            Param::Value {
                conv: Conv::Sink,
                name,
                ty,
                ..
            } => Some((name.clone(), ty.clone())),
            _ => None,
        })
        .collect()
}

/// What a function or closure body owns on entry: its `sink` parameters, then its `inout` ones.
/// The callee owns what an `inout` parameter was handed until it moves it, and a whole
/// assignment gives it a value again (RFC 0216 D1); it hands that value back, so drop
/// elaboration never drops one at an exit.
pub(crate) fn entry_params(params: &[Param]) -> Vec<(Name, Type)> {
    let mut out = owned_params(params);
    out.extend(params.iter().filter_map(|p| match p {
        Param::Value {
            conv: Conv::Inout,
            name,
            ty,
            ..
        } => Some((name.clone(), ty.clone())),
        _ => None,
    }));
    out
}

pub(crate) fn rhs_of(k: &StmtKind) -> Option<&Rhs> {
    match k {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => Some(rhs),
        _ => None,
    }
}

#[derive(Default)]
pub(crate) struct Facts {
    at: HashMap<Key, Owned>,
    /// The first binding no body has used.
    next: u32,
    decls: HashMap<(usize, Name), Binding>,
    /// The parts that move out of a local, each with its binding.
    parts: HashMap<Binding, Parts>,
    pub(crate) temps: Ends,
}

/// Paths below a local, each with its binding, in order.
pub(crate) type Parts = Vec<(Vec<Name>, Binding)>;

/// What is known of a part where its local drops.
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Part {
    /// It moved, on every path that leaves the local holding it.
    Moved,
    Kept,
    /// The local holds no value with this part.
    Absent,
    /// It moved on some paths.
    Maybe,
}

impl Facts {
    /// `captures` types the captures a `once` closure body owns on entry (`own::entry_captures`);
    /// drop elaboration refuses one whose type is not known, so none is assumed here.
    pub(crate) fn new(
        params: &[Param],
        body: &Block,
        copy: &own::Ctors,
        obs: &own::Observable,
        captures: &yan_core::bindings::CaptureTypes,
    ) -> Self {
        let mut facts = Facts {
            temps: crate::temps::ends(body, copy, obs),
            ..Facts::default()
        };
        let mut bodies = vec![(entry_params(params), body)];
        while let Some((owned, b)) = bodies.pop() {
            let next = facts.next;
            // The parts a local loses are known only once the body is walked, so walk it twice
            // where there are any.
            let mut l = Lower::new(next, copy, &facts.temps, HashMap::new());
            l.block(b, &owned);
            if !l.lost.is_empty() {
                let lost = std::mem::take(&mut l.lost);
                l = Lower::new(next, copy, &facts.temps, lost);
                l.block(b, &owned);
            }
            facts.next = l.next;
            let end = l.cur;
            l.cfg.edge(end, l.exit);
            let sol = l.cfg.solve();
            for (k, p) in l.points {
                if let Some(o) = sol.owned_at(p) {
                    facts.at.insert(k, o);
                }
            }
            facts.decls.extend(l.decls);
            facts.parts.extend(l.parts);
            bodies.extend(l.closures.into_iter().map(|c| {
                let mut owned = entry_params(&c.params);
                owned.extend(own::entry_captures(c, captures).unwrap_or_default());
                (owned, &c.body)
            }));
        }
        facts
    }

    pub(crate) fn binding(&self, site: usize, name: &Name) -> Binding {
        self.decls[&(site, name.clone())]
    }

    pub(crate) fn parts(&self, root: Binding) -> &[(Vec<Name>, Binding)] {
        self.parts.get(&root).map_or(&[], Vec::as_slice)
    }

    pub(crate) fn part(&self, k: Key, part: Binding) -> Part {
        match (self.must(k, part), self.may(k, part)) {
            (true, true) => Part::Kept,
            (true, false) => Part::Absent,
            (false, true) => Part::Maybe,
            (false, false) => Part::Moved,
        }
    }

    pub(crate) fn must(&self, k: Key, b: Binding) -> bool {
        self.at.get(&k).is_some_and(|o| o.must.contains(&b))
    }

    pub(crate) fn may(&self, k: Key, b: Binding) -> bool {
        self.at.get(&k).is_some_and(|o| o.may.contains(&b))
    }
}

/// A join point name with the node and position it shadows.
type Shadowed<'a> = (&'a Name, Option<Node>, Option<(usize, usize)>);

struct Lower<'a> {
    copy: &'a own::Ctors,
    cfg: Cfg,
    cur: Node,
    exit: Node,
    failed: Node,
    next: u32,
    scopes: Vec<Vec<(Name, Binding)>>,
    /// Names bound by a non-copy projection or a `match` pattern, to what they view.
    views: own::Views,
    /// Declared types of owned locals, to resolve generic payloads in patterns.
    tys: HashMap<Name, Type>,
    /// Label, head and exit of each enclosing loop.
    loops: Vec<(Name, Node, Node)>,
    jps: HashMap<Name, Node>,
    /// Scope index and local count where each join point of an enclosing block was declared.
    jp_pos: HashMap<Name, (usize, usize)>,
    /// The join points of the `par` branches seen so far whose bodies declare into the branch's
    /// scope (`bindings::branch_jps`).
    branch_jps: HashSet<*const Stmt>,
    /// Every jump's target, in lowering order.
    hits: Vec<Node>,
    moves: u32,
    points: Vec<(Key, Point)>,
    decls: HashMap<(usize, Name), Binding>,
    /// The declaration of each local.
    sites: HashMap<Binding, (usize, Name)>,
    parts: HashMap<Binding, Parts>,
    /// The paths that move out of the local of a declaration, as this walk finds them.
    lost: HashMap<(usize, Name), Vec<Vec<Name>>>,
    /// The same, as an earlier walk found them.
    known: HashMap<(usize, Name), Vec<Vec<Name>>>,
    closures: Vec<&'a Closure>,
    temps: &'a Ends,
}

impl<'a> Lower<'a> {
    fn new(
        next: u32,
        copy: &'a own::Ctors,
        temps: &'a Ends,
        known: HashMap<(usize, Name), Vec<Vec<Name>>>,
    ) -> Self {
        let mut cfg = Cfg::new();
        let cur = cfg.node();
        let exit = cfg.node();
        let failed = cfg.node();
        Lower {
            copy,
            tys: HashMap::new(),
            cfg,
            cur,
            exit,
            failed,
            next,
            scopes: Vec::new(),
            views: HashMap::new(),
            sites: HashMap::new(),
            parts: HashMap::new(),
            lost: HashMap::new(),
            known,
            loops: Vec::new(),
            jps: HashMap::new(),
            jp_pos: HashMap::new(),
            branch_jps: HashSet::new(),
            hits: Vec::new(),
            moves: 0,
            points: Vec::new(),
            decls: HashMap::new(),
            closures: Vec::new(),
            temps,
        }
    }

    /// The temporaries that drop at `k`, if this body still owns them.
    fn end_temps(&mut self, k: Key) {
        let Some(names) = self.temps.get(&k) else {
            return;
        };
        self.mark(k);
        for n in names {
            if let Some(b) = self.local(n) {
                self.moved(b);
            }
        }
    }

    fn define(&mut self, binding: Binding) {
        let parts = self.parts_of(binding);
        for binding in std::iter::once(binding).chain(parts.into_iter().map(|(_, b)| b)) {
            let owned = true;
            self.cfg.push(self.cur, Event::Def { binding, owned });
        }
    }

    fn parts_of(&self, b: Binding) -> Parts {
        self.parts.get(&b).cloned().unwrap_or_default()
    }

    fn mark(&mut self, k: Key) {
        self.points.push((k, self.cfg.end(self.cur)));
    }

    fn branch(&mut self, from: Node) -> Node {
        let n = self.cfg.node();
        self.cfg.edge(from, n);
        n
    }

    /// Control leaves for `to`; what follows is unreachable until a join.
    fn jump(&mut self, to: Option<Node>) {
        if let Some(to) = to {
            self.cfg.edge(self.cur, to);
        }
        self.cur = self.cfg.node();
    }

    fn local(&self, x: &str) -> Option<Binding> {
        self.scopes
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
            .find(|(n, _)| n == x)
            .map(|&(_, b)| b)
    }

    fn declare(&mut self, site: usize, n: &Name) {
        let key = (site, n.clone());
        let known = self.known.get(&key).cloned().unwrap_or_default();
        let mut fresh = || {
            self.next += 1;
            Binding(self.next - 1)
        };
        let b = fresh();
        let parts: Parts = known.into_iter().map(|path| (path, fresh())).collect();
        if !parts.is_empty() {
            self.parts.insert(b, parts);
        }
        self.sites.insert(b, key.clone());
        self.decls.insert(key, b);
        self.scopes
            .last_mut()
            .expect("in a scope")
            .push((n.clone(), b));
        self.define(b);
    }

    /// The value of the local `binding` leaves it, with whatever parts it still had.
    fn moved(&mut self, binding: Binding) {
        self.push_move(binding);
        for (_, binding) in self.parts_of(binding) {
            self.cfg.push(self.cur, Event::Vacate { binding });
        }
    }

    fn push_move(&mut self, binding: Binding) {
        let site = Site(self.moves);
        self.moves += 1;
        self.cfg.push(self.cur, Event::Move { binding, site });
    }

    /// The part at `path` moves out of the local `root`, with whatever parts it still had.
    fn part_moved(&mut self, root: Binding, path: &[Name]) {
        let lost = self.lost.entry(self.sites[&root].clone()).or_default();
        if !lost.iter().any(|p| p == path) {
            lost.push(path.to_vec());
            lost.sort();
        }
        for (p, binding) in self.parts_of(root) {
            if p == path {
                self.push_move(binding);
            } else if p.starts_with(path) {
                self.cfg.push(self.cur, Event::Vacate { binding });
            }
        }
    }

    fn consume(&mut self, k: &StmtKind) {
        let c = own::consumption(k, &self.views);
        for (root, path) in &c.partial {
            if let Some(b) = self.local(root) {
                self.part_moved(b, path);
            }
        }
        for root in &c.whole {
            if let Some(b) = self.local(root) {
                self.moved(b);
            }
        }
    }

    fn block(&mut self, b: &'a Block, owned: &[(Name, Type)]) {
        self.scopes.push(Vec::new());
        self.declare_owned(addr(b), owned);
        self.end_temps(Key::Enter(addr(b)));
        self.seq(b);
        self.scopes.pop();
    }

    /// Declare the owned locals a block binds on entry (its `sink` parameters) at `site`, with
    /// their types: a `match` on one reads its payload types from them (#4276).
    fn declare_owned(&mut self, site: usize, owned: &[(Name, Type)]) {
        for (n, ty) in owned {
            if !self.copy.is_copy(ty) {
                self.tys.insert(n.clone(), ty.clone());
                self.declare(site, n);
            }
        }
    }

    /// A join point's body is entered only by its jumps; when it falls through it continues
    /// after the statement of the declaring block that jumped (R764), so what its body owns is
    /// the meet of its jumps and what follows that statement meets the body's end. A jump
    /// leaves the locals the block declared after the join point. The body of a join point that
    /// is part of a `par` branch (`bindings::branch_jps`) declares into the enclosing scope.
    fn seq(&mut self, b: &'a Block) {
        let declared: Vec<Shadowed> = b
            .stmts
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Jp { name, .. } => {
                    let n = self.cfg.node();
                    Some((
                        name,
                        self.jps.insert(name.clone(), n),
                        self.jp_pos.remove(name),
                    ))
                }
                _ => None,
            })
            .collect();
        // Entry node, end node and jump targets of each join point body.
        let mut bodies: Vec<(Node, Node, Vec<Node>)> = Vec::new();
        // The node after each statement that jumped, with the targets it jumped to.
        let mut conts: Vec<(Node, Vec<Node>)> = Vec::new();
        for s in &b.stmts {
            let h0 = self.hits.len();
            let StmtKind::Jp { name, params, body } = &s.kind else {
                self.end_temps(Key::Before(addr(s)));
                self.stmt(s);
                if self.hits.len() > h0 {
                    self.mark(Key::After(addr(s)));
                    conts.push((self.cur, self.hits[h0..].to_vec()));
                }
                self.end_temps(Key::Ended(addr(s)));
                continue;
            };
            let hoisted = self.branch_jps.contains(&std::ptr::from_ref(s));
            let from = self.cur;
            let resume = self.branch(from);
            let entry = self.jps[name];
            if !hoisted {
                let si = self.scopes.len() - 1;
                self.jp_pos
                    .insert(name.clone(), (si, self.scopes[si].len()));
            }
            self.cur = entry;
            self.mark(Key::Join(addr(s)));
            if hoisted {
                self.declare_owned(addr(body), &owned_params(params));
                self.end_temps(Key::Enter(addr(body)));
                self.seq(body);
            } else {
                self.block(body, &owned_params(params));
            }
            bodies.push((entry, self.cur, self.hits[h0..].to_vec()));
            self.cur = resume;
        }
        for (after, hit) in conts {
            // A body that jumps to a sibling continues after the same statement.
            let mut reach: HashSet<Node> = hit.into_iter().collect();
            loop {
                let n = reach.len();
                for (entry, _, inner) in &bodies {
                    if reach.contains(entry) {
                        reach.extend(inner);
                    }
                }
                if reach.len() == n {
                    break;
                }
            }
            for (entry, last, _) in &bodies {
                if reach.contains(entry) {
                    self.cfg.edge(*last, after);
                }
            }
        }
        self.mark(Key::End(addr(b)));
        for (name, prev, pos) in declared {
            match prev {
                Some(n) => self.jps.insert(name.clone(), n),
                None => self.jps.remove(name),
            };
            match pos {
                Some(p) => self.jp_pos.insert(name.clone(), p),
                None => self.jp_pos.remove(name),
            };
        }
    }

    /// `views` are what each block's own pattern binds, and `absent` the parts it rules out.
    fn arms(
        &mut self,
        s: &Stmt,
        blocks: &[&'a Block],
        views: &[Vec<(Name, own::View)>],
        absent: &[Vec<Binding>],
        fall: bool,
    ) {
        let from = self.cur;
        let join = self.cfg.node();
        for (i, b) in blocks.iter().enumerate() {
            self.cur = self.branch(from);
            for &binding in absent.get(i).into_iter().flatten() {
                self.cfg.push(self.cur, Event::Vacate { binding });
            }
            let bound = views.get(i).map_or(&[][..], Vec::as_slice);
            for (n, v) in bound {
                self.views.insert(n.clone(), v.clone());
            }
            self.block(b, &[]);
            for (n, _) in bound {
                self.views.remove(n);
            }
            self.cfg.edge(self.cur, join);
        }
        if fall {
            self.points.push((Key::Fall(addr(s)), self.cfg.end(from)));
            self.cfg.edge(from, join);
        }
        self.cur = join;
        self.mark(Key::Join(addr(s)));
    }

    fn stmt(&mut self, s: &'a Stmt) {
        let key = addr(s);
        self.consume(&s.kind);
        self.mark(Key::Mid(key));
        if let Some(r) = rhs_of(&s.kind) {
            match r {
                Rhs::Propagate { .. } => {
                    self.cfg.edge(self.cur, self.failed);
                    self.cur = self.branch(self.cur);
                }
                Rhs::Closure(c) => self.closures.push(c),
                _ => {}
            }
        }
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                if let (Rhs::Proj(p), Pat::Bind(x)) = (rhs, pat)
                    && !self.copy.is_copy(ty)
                {
                    let v = own::proj_view(&self.views, p);
                    self.views.insert(x.clone(), v);
                } else if let Pat::Bind(x) = pat {
                    self.views.remove(x);
                }
                if !matches!(rhs, Rhs::Proj(_)) {
                    for (n, t) in yan_check::owned_binders(self.copy, pat, ty) {
                        self.tys.insert(n.clone(), t.clone());
                        self.declare(key, n);
                    }
                }
            }
            StmtKind::Assign { place, .. } => {
                if place.projs.is_empty()
                    && let Some(b) = self.local(&place.root)
                {
                    self.define(b);
                } else if let Some(path) = own::field_path(place)
                    && let Some(b) = self.local(&place.root)
                {
                    // What the field held is replaced with every part of it (RFC 0119).
                    for (p, binding) in self.parts_of(b) {
                        if p.starts_with(&path) {
                            let owned = true;
                            self.cfg.push(self.cur, Event::Def { binding, owned });
                        }
                    }
                }
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                let blocks: Vec<&Block> = std::iter::once(then).chain(els).collect();
                self.arms(s, &blocks, &[], &[], els.is_none());
            }
            StmtKind::Match { scrutinee, arms } => {
                let mut bound: Vec<Vec<(Name, own::View)>> = vec![Vec::new(); arms.len()];
                let mut absent: Vec<Vec<Binding>> = Vec::new();
                if let Atom::Name(x, _) = scrutinee {
                    let base = own::scrutinee_view(&self.views, x);
                    if let Some(root) = self.local(&base.root) {
                        let parts = self.parts_of(root);
                        let below = |p: &Pat| {
                            let ruled = |path: &Vec<Name>| {
                                (path.strip_prefix(&base.path[..]))
                                    .is_some_and(|path| own::rules_out(p, self.copy, path))
                            };
                            let parts = parts.iter().filter(|(path, _)| ruled(path));
                            parts.map(|&(_, b)| b).collect()
                        };
                        absent = arms.iter().map(|(p, _)| below(p)).collect();
                        for ((p, _), b) in arms.iter().zip(&mut bound) {
                            *b = own::pat_views(p, self.copy, self.tys.get(x), &base);
                        }
                    }
                }
                let blocks: Vec<&Block> = arms.iter().map(|(_, b)| b).collect();
                self.arms(s, &blocks, &bound, &absent, false);
            }
            StmtKind::Loop { label, body, .. } => {
                let head = self.branch(self.cur);
                let exit = self.cfg.node();
                self.cur = head;
                self.mark(Key::Head(key));
                self.loops.push((label.clone(), head, exit));
                self.block(body, &[]);
                self.cfg.edge(self.cur, head);
                self.loops.pop();
                self.cur = exit;
                self.mark(Key::Join(key));
            }
            StmtKind::ComptimeFor { body, .. } => {
                let head = self.branch(self.cur);
                self.cur = head;
                self.mark(Key::Head(key));
                self.cur = self.branch(head);
                self.block(body, &[]);
                self.cfg.edge(self.cur, head);
                self.cur = self.branch(head);
            }
            StmtKind::Break { label, .. } | StmtKind::Continue { label } => {
                let target = self
                    .loops
                    .iter()
                    .rposition(|l| l.0 == *label)
                    .or(self.loops.len().checked_sub(1))
                    .map(|i| {
                        let (_, head, exit) = self.loops[i];
                        if matches!(s.kind, StmtKind::Break { .. }) {
                            exit
                        } else {
                            head
                        }
                    });
                self.jump(target);
            }
            StmtKind::Jump { name, .. } => {
                let target = self.jps.get(name).copied();
                if let Some(n) = target {
                    self.hits.push(n);
                }
                if let Some(&(si, seen)) = self.jp_pos.get(name) {
                    let gone: Vec<Binding> =
                        self.scopes[si][seen..].iter().map(|&(_, b)| b).collect();
                    for binding in gone {
                        self.cfg.push(self.cur, Event::Drop { binding });
                        for (_, binding) in self.parts_of(binding) {
                            self.cfg.push(self.cur, Event::Vacate { binding });
                        }
                    }
                }
                self.jump(target);
            }
            StmtKind::Ret(_) | StmtKind::Become(_) => self.jump(Some(self.exit)),
            StmtKind::Fail(_) => self.jump(Some(self.failed)),
            StmtKind::Unreachable => self.jump(None),
            StmtKind::With { handler, body, .. } => {
                let held = self.copy.with_local(handler, |n| self.tys.get(n));
                self.block(body, &held);
            }
            StmtKind::Deadline { body, .. } | StmtKind::Unsafe(body) => self.block(body, &[]),
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    self.branch_jps.extend(yan_core::bindings::branch_jps(b));
                    self.seq(b);
                }
            }
            StmtKind::Rhs(_)
            | StmtKind::Assert(_)
            | StmtKind::Asm { .. }
            | StmtKind::Yield(_)
            | StmtKind::Drop(_)
            | StmtKind::Reuse { .. }
            | StmtKind::Jp { .. } => {}
        }
    }
}
