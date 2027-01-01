//! Post-optimization check (RFC 0028 D2, D3): every owned, non-copy local is consumed or dropped
//! exactly once on every path, and the drop-flag pattern of 5.3 is well formed.
//!
//! A local is `Live` until consumed or dropped, `Gone` after, `Both` where paths disagree. A
//! flagged local (a `var _dN: bool = true` right after its declaration) stays `Live` when moved,
//! provided `_dN = false` follows; only `if _dN { drop x }`, or an exit that moves it, makes it
//! `Gone`. A run of flags after locals declared together guards their last names (`drop_flags`).
//!
//! A part moved out of a local is `Gone` in the same way, under the local's name and the part's
//! path. A drop lists the parts that are gone, a part that is gone on some paths with its flag.

use std::collections::{HashMap, HashSet};
use std::mem;
use std::rc::Rc;

use yan_core::ast::*;
use yan_diag::{Diagnostic, Span};

use crate::flags::{
    closure_drop_flags, drop_flags, flag_set, is_flag_init, owned_binders, owned_params,
};
use crate::own::{self, field_path};

const CODE: &str = "I001";

#[derive(Clone, Copy, PartialEq, Debug)]
enum S {
    Live,
    Gone,
    Both,
    /// A part of a value that is gone, or of a variant the value is not: it meets any state as
    /// that state.
    Void,
}

type St = HashMap<Name, S>;
type Pos = (usize, usize);

/// The state key of the part of `root` at `path`.
fn part_key(root: &str, path: &[Name]) -> Name {
    format!("{root}.{}", path.join("."))
}

/// The state of the part `k` in `st`: that of a part nothing moved, when it has none of its own.
fn part(st: &St, k: &str) -> S {
    let root = k.split_once('.').map_or(k, |(r, _)| r);
    let whole = || match st.get(root) {
        Some(S::Gone) => S::Void,
        _ => S::Live,
    };
    st.get(k).copied().unwrap_or_else(whole)
}

fn join(a: S, b: S) -> S {
    match (a, b) {
        (S::Void, x) | (x, S::Void) => x,
        _ if a == b => a,
        _ => S::Both,
    }
}

struct Local {
    name: Name,
    flag: Option<Name>,
}

/// A join point's body is entered only by its jumps: the first jump fixes the state it expects
/// (`entry`) and every other jump must match it. A body no jump reaches starts from `decl`.
#[derive(Clone)]
struct Jp {
    pos: Pos,
    decl: St,
    entry: Option<St>,
}

struct Loop {
    label: Name,
    pos: Pos,
    entry: St,
    brk: Option<St>,
}

#[derive(Default)]
struct V<'m> {
    m: Option<&'m Module>,
    /// The variant each `reuse` finds in its local.
    known: Rc<crate::known::Variants>,
    scopes: Vec<Vec<Local>>,
    /// `None` after a statement that does not continue.
    st: Option<St>,
    loops: Vec<Loop>,
    jps: HashMap<Name, Jp>,
    /// Each drop flag of the body to the local it guards, as [`drop_flags`] reads them.
    guards: HashMap<Name, Name>,
    /// Names bound by projections and `match` patterns, to what they view.
    views: own::Views,
    /// The parts that the drops of the body list, each with the flags that guard it: one at most
    /// for each local of that name.
    parts: HashMap<Name, Vec<Name>>,
    /// The locals that start out true and whose scope is open: the drop flags are among them.
    flags: Vec<Name>,
    /// Parts a drop listed as moved ahead of the exit that moves them.
    leaving: Vec<Name>,
    copy: own::Ctors,
    /// Declared types of the locals and parameters, to resolve generic payloads in patterns.
    tys: HashMap<Name, Type>,
    /// The types of the module's closure captures, for what a `once` body owns on entry.
    captures: Rc<yan_core::bindings::CaptureTypes>,
    /// The join points of the `par` branches seen so far whose bodies declare into the branch's
    /// scope (`bindings::branch_jps`).
    branch_jps: HashSet<*const Stmt>,
    diags: Vec<Diagnostic>,
    file: String,
    item: String,
}

/// Check optimized Yan Core. Empty when it holds.
pub fn check_optimized(file: &str, m: &Module) -> Vec<Diagnostic> {
    let mut v = V {
        file: file.to_owned(),
        m: Some(m),
        known: Rc::new(crate::known::variants(m)),
        copy: own::ctors(&m.items),
        captures: Rc::new(yan_core::bindings::module_capture_types(m)),
        ..V::default()
    };
    for it in &m.items {
        match &it.kind {
            ItemKind::Fn(f) | ItemKind::Inst(Inst { def: f, .. }) => v.func(&m.path, f),
            ItemKind::Impl(i) => i.fns.iter().for_each(|f| v.func(&m.path, f)),
            ItemKind::Test(t) => {
                v.item = format!("{}.{}", m.path.join("."), t.path.join("."));
                let flags = drop_flags(&v.copy, &[], &t.body);
                v.run(&[], &[], HashMap::new(), &t.body, flags);
            }
            _ => {}
        }
    }
    v.diags
}

fn param_tys(ps: &[Param]) -> HashMap<Name, Type> {
    ps.iter()
        .filter_map(|p| match p {
            Param::Value { name, ty, .. } => Some((name.clone(), ty.clone())),
            Param::Cap { .. } => None,
        })
        .collect()
}

/// Whether the run of flag assignments that starts `next` sets `f` to `v`.
fn sets_flag(next: &[Stmt], f: &str, v: bool) -> bool {
    (next.iter().map_while(flag_set)).any(|(g, b)| g == f && b == v)
}

fn jp_name(s: &Stmt) -> Option<&Name> {
    match &s.kind {
        StmtKind::Jp { name, .. } => Some(name),
        _ => None,
    }
}

impl<'m> V<'m> {
    fn func(&mut self, path: &Path, f: &FnDef) {
        self.item = format!("{}.{}", path.join("."), f.path.join("."));
        if let Some(b) = &f.body {
            let flags = drop_flags(&self.copy, &f.params, b);
            self.run(&f.params, &[], param_tys(&f.params), b, flags);
        }
    }

    fn err(&mut self, at: Span, msg: String) {
        let d = Diagnostic::error(CODE, &self.file, at, "", msg).with_item(&self.item);
        self.diags.push(d);
    }

    /// `tys` seeds the declared types: a function's parameters, or a closure's and its captures'.
    /// The body owns its owned parameters and `entry` on entry, and `flags` are its drop flags.
    fn run(
        &mut self,
        params: &[Param],
        entry: &[(Name, Type)],
        tys: HashMap<Name, Type>,
        b: &Block,
        flags: HashMap<Name, Name>,
    ) {
        let saved = mem::take(self);
        self.copy = saved.copy.clone();
        self.captures = Rc::clone(&saved.captures);
        (self.m, self.known) = (saved.m, Rc::clone(&saved.known));
        self.guards = flags.into_iter().map(|(x, f)| (f, x)).collect();
        listed(b, &mut self.parts);
        let mut owned: Vec<Name> = owned_params(&self.copy, params)
            .into_iter()
            .cloned()
            .collect();
        owned.extend(
            (entry.iter())
                .filter(|(_, t)| !self.copy.is_copy(t))
                .map(|(n, _)| n.clone()),
        );
        self.file = saved.file.clone();
        self.item = saved.item.clone();
        self.tys = tys;
        self.st = Some(St::new());
        self.block(b, &owned);
        let mut diags = saved.diags;
        diags.append(&mut self.diags);
        *self = V { diags, ..saved };
    }

    fn consumed(&self, k: &StmtKind) -> Vec<Name> {
        own::consumption(k, &self.views).whole
    }

    /// The parts `k` moves out of a local, which keeps the rest. A flagged part stays `Live`: its
    /// flag, cleared right after, says that it moved, unless `k` leaves with it (`exits`).
    fn move_parts(&mut self, k: &StmtKind, next: &[Stmt], at: Span, exits: bool) {
        for (root, path) in own::consumption(k, &self.views).partial {
            let key = part_key(&root, &path);
            let Some(whole) = self.st.as_ref().and_then(|st| st.get(&root)).copied() else {
                continue;
            };
            let left = self.leaving.iter().position(|l| *l == key);
            if let Some(i) = left {
                self.leaving.swap_remove(i);
            }
            let flag = self.part_flag(&key);
            let st = self.st.as_mut().expect("reachable");
            let bad = match (whole, part(st, &key)) {
                _ if left.is_some() => None,
                (S::Gone, _) | (_, S::Gone) => Some("I001.twice"),
                (_, S::Both) => Some("I001.maybe"),
                _ => None,
            };
            if flag.is_none() {
                st.insert(key.clone(), S::Gone);
            }
            // It took what was below it along.
            let below = format!("{key}.");
            for k in self.parts_of(&root) {
                if k.starts_with(&below) {
                    self.st.as_mut().expect("reachable").insert(k, S::Void);
                }
            }
            if let Some(bad) = bad {
                self.err(at, yan_diag::message(bad, &[("name", &key)]));
            }
            // A write that puts a value back at once leaves the flag set.
            let filled = matches!(k, StmtKind::Assign { place, .. } if place.root == root
                && field_path(place).is_some_and(|p| path.starts_with(&p)));
            let kept = exits || filled;
            if let Some(f) = flag.filter(|f| !kept && !sets_flag(next, f, false)) {
                let msg = yan_diag::message("I001.flag_clear", &[("flag", &f), ("name", &key)]);
                self.err(at, msg);
            }
        }
    }

    /// The parts of `root` that some drop lists or that were moved.
    fn parts_of(&self, root: &str) -> Vec<Name> {
        let own = |k: &&Name| k.split_once('.').is_some_and(|(r, _)| r == root);
        let known = self.st.iter().flat_map(HashMap::keys);
        let mut out: Vec<Name> = known
            .chain(self.parts.keys())
            .filter(own)
            .cloned()
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// `d`, dropped in the state `st`, lists each part that is gone and each flagged one under its
    /// flag, and no other. A part that is there may leave with the exit that follows the drop.
    fn check_parts(&mut self, d: &Dropped, st: &St, at: Span) {
        let ks = self.parts_of(&d.name);
        self.check_listed(&d.name, &d.except, ks, st, at);
    }

    /// [`Self::check_parts`] of the parts `ks` of `root`, where `parts` are listed.
    fn check_listed(&mut self, root: &str, parts: &[Part], ks: Vec<Name>, st: &St, at: Span) {
        let listed: HashMap<Name, &Option<Name>> = (parts.iter())
            .map(|p| (part_key(root, &p.path), &p.flag))
            .collect();
        for k in ks {
            let flag = self.part_flag(&k);
            let listed = listed.get(&k);
            match (part(st, &k), listed) {
                (S::Gone, Some(None)) | (S::Void, _) => continue,
                (S::Live, None) if flag.is_none() => continue,
                (S::Live, Some(f)) if f.is_some() && **f == flag => continue,
                (S::Live, Some(None)) => {
                    self.leaving.push(k);
                    continue;
                }
                _ => {}
            }
            let how = match listed {
                None => "still there",
                Some(None) => "moved",
                Some(Some(_)) => "moved where its flag is clear",
            };
            let msg =
                yan_diag::message("I001.part", &[("name", root), ("part", &*k), ("how", how)]);
            self.err(at, msg);
        }
    }

    /// No exit moved what the drops before it said it would.
    fn check_leaving(&mut self, at: Span) {
        for k in mem::take(&mut self.leaving) {
            let root = k.split_once('.').map_or(&*k, |(r, _)| r);
            let msg = yan_diag::message(
                "I001.part",
                &[("name", root), ("part", &*k), ("how", "moved")],
            );
            self.err(at, msg);
        }
    }

    /// The write to the field `path` of `root` lists the parts there that have moved, and makes
    /// them whole. `gone` are the parts the write itself moves.
    fn fill(
        &mut self,
        root: &str,
        path: &[Name],
        moved: &[Part],
        gone: &[(Name, Vec<Name>)],
        next: &[Stmt],
        at: Span,
    ) {
        let Some(mut st) = self.st.clone().filter(|st| st.contains_key(root)) else {
            return;
        };
        st.extend(gone.iter().map(|(r, p)| (part_key(r, p), S::Gone)));
        let at_or_below = |k: &Name| {
            let below = k.strip_prefix(&part_key(root, path));
            below.is_some_and(|k| k.is_empty() || k.starts_with('.'))
        };
        let (below, others): (Vec<Name>, Vec<Name>) =
            (self.parts_of(root).into_iter()).partition(at_or_below);
        self.check_listed(root, moved, below.clone(), &st, at);
        for k in below {
            self.filled(k, next, at);
        }
        // What the field is a part of must be there.
        let gone = |k: &&Name| {
            part_key(root, path).starts_with(&format!("{k}."))
                && matches!(part(&st, k), S::Gone | S::Both)
        };
        if let Some(k) = others.iter().find(gone) {
            self.err(at, yan_diag::message("I001.twice", &[("name", k)]));
        }
    }

    /// The part `k` holds a new value, and its flag says so.
    fn filled(&mut self, k: Name, next: &[Stmt], at: Span) {
        if let Some(f) = self.part_flag(&k)
            && !sets_flag(next, &f, true)
        {
            self.err(
                at,
                yan_diag::message("I001.flag_set", &[("flag", &*f), ("name", &*k)]),
            );
        }
        self.st.as_mut().expect("reachable").insert(k, S::Live);
    }

    /// `root` holds nothing, so none of its parts is there.
    fn void_parts(&mut self, root: &str) {
        let ks = self.parts_of(root);
        if let Some(st) = &mut self.st {
            st.extend(ks.into_iter().map(|k| (k, S::Void)));
        }
    }

    /// The flag of the part `k` of the local that has its name here.
    fn part_flag(&self, k: &str) -> Option<Name> {
        let own = self.parts.get(k)?;
        (self.flags.iter().rev()).find(|f| own.contains(f)).cloned()
    }

    fn flag_of(&self, x: &str) -> Option<Name> {
        self.scopes
            .iter()
            .flatten()
            .find(|l| l.name == x)
            .and_then(|l| l.flag.clone())
    }

    fn declare(&mut self, n: &Name) {
        self.scopes.last_mut().expect("in a scope").push(Local {
            name: n.clone(),
            flag: None,
        });
        if let Some(st) = &mut self.st {
            st.insert(n.clone(), S::Live);
        }
    }

    fn block(&mut self, b: &Block, owned: &[Name]) {
        self.scopes.push(Vec::new());
        let flags = self.flags.len();
        owned.iter().for_each(|n| self.declare(n));
        let (pending, prev) = self.seq(&b.stmts, true);
        self.jp_bodies(pending);
        self.restore_jps(prev);
        let end = b.stmts.last().map(|s| s.span).unwrap_or_default();
        if self.st.is_some() {
            let top = self.scopes.len() - 1;
            self.require_gone((top, 0), end, &yan_diag::message("post.end_scope", &[]));
        }
        self.flags.truncate(flags);
        for l in self.scopes.pop().unwrap_or_default() {
            if let Some(st) = &mut self.st {
                st.remove(&l.name);
                let prefix = format!("{}.", l.name);
                st.retain(|k, _| !k.starts_with(&prefix));
            }
        }
    }

    /// Walk `stmts` up to the first that does not continue. A join point is registered, and its
    /// body is left to [`Self::jp_bodies`], once its jumps have been seen. Also returns the join
    /// points these shadow.
    fn seq<'b>(
        &mut self,
        stmts: &'b [Stmt],
        resume: bool,
    ) -> (Vec<&'b Stmt>, Vec<(Name, Option<Jp>)>) {
        let mut pending = Vec::new();
        let mut prev = Vec::new();
        for (i, s) in stmts.iter().enumerate() {
            let Some(st) = &self.st else { break };
            if let StmtKind::Jp { name, .. } = &s.kind {
                let jp = Jp {
                    pos: (
                        self.scopes.len() - 1,
                        self.scopes.last().map_or(0, Vec::len),
                    ),
                    decl: st.clone(),
                    entry: None,
                };
                prev.push((name.clone(), self.jps.insert(name.clone(), jp)));
                pending.push(s);
            } else {
                let reached: HashSet<Name> = pending
                    .iter()
                    .filter_map(|p| jp_name(p))
                    .filter(|n| self.jps[*n].entry.is_some())
                    .cloned()
                    .collect();
                self.stmt(s, &stmts[i + 1..]);
                if resume && self.st.is_none() {
                    self.resume(&mut pending, &reached);
                }
            }
        }
        (pending, prev)
    }

    /// R764: a statement that every path leaves by a jump continues, when the body of a join
    /// point it jumped to falls through, from the state that body ends in. The bodies the
    /// statement reached are walked now; the first to fall through decides the state.
    fn resume(&mut self, pending: &mut Vec<&Stmt>, before: &HashSet<Name>) {
        let mut cont = None;
        while let Some(i) = pending.iter().position(|s| {
            jp_name(s).is_some_and(|n| !before.contains(n) && self.jps[n].entry.is_some())
        }) {
            let s = pending.remove(i);
            self.walk_jp(s);
            if cont.is_none() {
                cont = self.st.take();
            }
            self.st = None;
        }
        self.st = cont;
    }

    /// The body of a join point as a scope of its own, from the state its jumps expect.
    fn walk_jp(&mut self, s: &Stmt) {
        let StmtKind::Jp { name, params, body } = &s.kind else {
            unreachable!("only join points are pending");
        };
        let jp = self.jps[name].clone();
        self.st = Some(jp.entry.unwrap_or(jp.decl));
        let owned: Vec<Name> = owned_params(&self.copy, params)
            .into_iter()
            .cloned()
            .collect();
        self.tys.extend(param_tys(params));
        // The body sees only what was declared before the join point.
        let after = self.scopes[jp.pos.0].split_off(jp.pos.1);
        self.block(body, &owned);
        // The jump left them: they stay gone where the body ends.
        if let Some(st) = &mut self.st {
            for l in &after {
                st.insert(l.name.clone(), S::Gone);
            }
        }
        self.scopes[jp.pos.0].extend(after);
    }

    fn restore_jps(&mut self, prev: Vec<(Name, Option<Jp>)>) {
        for (name, jp) in prev.into_iter().rev() {
            match jp {
                Some(jp) => self.jps.insert(name, jp),
                None => self.jps.remove(&name),
            };
        }
    }

    /// Walk the bodies of `pending`, each from the state its jumps expect, reached ones first
    /// since a body may jump to another. A body is a scope of its own and the state afterwards
    /// is the one before, unless it is part of a `par` branch (`bindings::branch_jps`): then it
    /// declares into the enclosing scope, its own join points are part of the branch too, and
    /// the state afterwards is its end.
    fn jp_bodies(&mut self, mut pending: Vec<&Stmt>) {
        let rest = self.st.take();
        let mut end = None;
        while !pending.is_empty() {
            let i = pending
                .iter()
                .position(|s| matches!(&s.kind, StmtKind::Jp { name, .. } if self.jps[name].entry.is_some()))
                .unwrap_or(0);
            let s = pending.remove(i);
            if !self.branch_jps.contains(&std::ptr::from_ref(s)) {
                self.walk_jp(s);
                continue;
            }
            let StmtKind::Jp { name, params, body } = &s.kind else {
                unreachable!("only join points are pending");
            };
            let jp = self.jps[name].clone();
            self.st = Some(jp.entry.unwrap_or(jp.decl));
            let owned: Vec<Name> = owned_params(&self.copy, params)
                .into_iter()
                .cloned()
                .collect();
            self.tys.extend(param_tys(params));
            // The body sees only what was declared before the join point.
            let _after = self.scopes[jp.pos.0].split_off(jp.pos.1);
            owned.iter().for_each(|n| self.declare(n));
            let (inner, prev) = self.seq(&body.stmts, false);
            self.jp_bodies(inner);
            self.restore_jps(prev);
            end = Some(self.st.take());
        }
        self.st = end.unwrap_or(rest);
    }

    /// Everything declared at or after `pos` is gone.
    fn require_gone(&mut self, pos: Pos, at: Span, where_: &str) {
        let Some(st) = self.st.clone() else { return };
        let mut bad = Vec::new();
        for (si, scope) in self.scopes.iter().enumerate() {
            if si < pos.0 {
                continue;
            }
            let from = if si == pos.0 { pos.1 } else { 0 };
            for l in &scope[from..] {
                if st.get(&l.name) != Some(&S::Gone) {
                    bad.push(l.name.clone());
                }
            }
        }
        for n in bad {
            self.err(
                at,
                yan_diag::message("I001.leak", &[("name", &n), ("where", where_)]),
            );
        }
    }

    /// The failing edge of `?`: sink arguments are consumed by the call, the drop list drops the
    /// rest (a flagged local under its flag), and nothing may stay owned.
    fn failing_edge(&mut self, r: &Rhs, k: &StmtKind, at: Span) {
        let Rhs::Propagate { drops, .. } = r else {
            return;
        };
        let Some(mut st) = self.st.clone() else {
            return;
        };
        for n in &self.consumed(k) {
            if let Some(s) = st.get_mut(n) {
                *s = S::Gone;
            }
        }
        for (root, path) in own::consumption(k, &self.views).partial {
            st.insert(part_key(&root, &path), S::Gone);
        }
        for d in drops {
            self.check_parts(d, &st, at);
            let n = &d.name;
            match st.get(n).copied() {
                None => self.err(at, yan_diag::message("I001.drop_list", &[("name", n)])),
                Some(S::Live) => {
                    st.insert(n.clone(), S::Gone);
                }
                Some(_) if self.flag_of(n).is_some() => {}
                Some(_) => self.err(at, yan_diag::message("I001.twice", &[("name", n)])),
            }
        }
        let saved = self.st.replace(st);
        self.require_gone((0, 0), at, &yan_diag::message("post.failing_edge", &[]));
        self.st = saved;
    }

    fn consume(&mut self, k: &StmtKind, next: &[Stmt], at: Span, exits: bool) {
        self.move_parts(k, next, at, exits);
        if let (StmtKind::Drop(d), Some(st)) = (k, self.st.clone()) {
            self.check_parts(d, &st, at);
        }
        for n in &self.consumed(k) {
            let Some(s) = self.st.as_ref().and_then(|st| st.get(n)).copied() else {
                continue;
            };
            if !matches!(k, StmtKind::Drop(_)) {
                let st = self.st.clone().expect("reachable");
                let gone = |k: &Name| matches!(part(&st, k), S::Gone | S::Both);
                if let Some(k) = self.parts_of(n).into_iter().find(gone) {
                    self.err(at, yan_diag::message("I001.twice", &[("name", &k)]));
                }
            }
            self.void_parts(n);
            if let Some(f) = self.flag_of(n) {
                if matches!(k, StmtKind::Drop(_)) {
                    self.err(
                        at,
                        yan_diag::message("I001.flag", &[("name", n), ("flag", &f)]),
                    );
                } else if exits {
                    // The value leaves with the function: nothing is left for the flag to guard.
                    if let Some(st) = &mut self.st {
                        st.insert(n.clone(), S::Gone);
                    }
                } else if !sets_flag(next, &f, false) {
                    self.err(
                        at,
                        yan_diag::message("I001.flag_clear", &[("flag", &f), ("name", n)]),
                    );
                }
                continue;
            }
            if s != S::Live {
                let key = if s == S::Gone {
                    "I001.twice"
                } else {
                    "I001.maybe"
                };
                self.err(at, yan_diag::message(key, &[("name", n)]));
            }
            if let Some(st) = &mut self.st {
                st.insert(n.clone(), S::Gone);
            }
        }
    }

    /// `reuse l as V{..}` (5.3): `l` is live and every owning field of the variant it is known to
    /// hold has moved, so that only its blocks are left. It holds the new value after.
    fn reuse(&mut self, s: &Stmt, l: &Name, next: &[Stmt]) {
        let at = s.span;
        self.consume(&s.kind, next, at, false);
        let known = self.known.get(&std::ptr::from_ref(s)).cloned();
        let Some((v, owning)) = known.and_then(|v| Some((v.clone(), self.owning(l, &v)?))) else {
            return self.err(at, yan_diag::message("I001.reuse_variant", &[("name", l)]));
        };
        let st = self.st.clone().expect("reachable");
        if st.get(l) != Some(&S::Live) || self.flag_of(l).is_some() {
            self.err(at, yan_diag::message("I001.maybe", &[("name", l)]));
        }
        for f in owning {
            let k = part_key(l, &[v.clone(), f]);
            if self.part_flag(&k).is_some() || !matches!(part(&st, &k), S::Gone | S::Void) {
                let message =
                    yan_diag::message("I001.part", &[("name", l), ("part", &*k), ("how", "moved")]);
                self.err(at, message);
            }
        }
        for k in self.parts_of(l) {
            self.filled(k, next, at);
        }
        self.st
            .as_mut()
            .expect("reachable")
            .insert(l.clone(), S::Live);
    }

    /// The fields of variant `v` of local `l` that own something.
    fn owning(&self, l: &Name, v: &Name) -> Option<Vec<Name>> {
        let Type::Named(n) = self.tys.get(l)? else {
            return None;
        };
        let fs = yan_core::bindings::variant_fields(self.m?, n, v)?;
        let owning = fs.into_iter().filter(|(_, t)| !self.copy.is_copy(t));
        Some(owning.map(|(f, _)| f).collect())
    }

    fn closure(&mut self, r: &Rhs, at: Span) {
        if let Rhs::Closure(c) = r {
            let mut tys: HashMap<Name, Type> = c
                .captures
                .iter()
                .filter_map(|(_, n, _)| Some((n.clone(), self.tys.get(n)?.clone())))
                .collect();
            tys.extend(param_tys(&c.params));
            // A `once` body owns its captures on entry (R815, R816); their types come from
            // where the literal stands, which drop elaboration had to know too.
            let entry = match own::entry_captures(c, &self.captures) {
                Ok(entry) => entry,
                Err(n) => {
                    let msg = yan_diag::message("I001.capture_type", &[("name", &n)]);
                    self.err(at, msg);
                    return;
                }
            };
            let flags = closure_drop_flags(&self.copy, c, &entry);
            self.run(&c.params, &entry, tys, &c.body, flags);
        }
    }

    fn branches<'b>(&mut self, bs: impl IntoIterator<Item = Option<&'b Block>>) {
        let pre = self.st.clone().expect("reachable");
        let mut ends: Vec<St> = Vec::new();
        for b in bs {
            self.st = Some(pre.clone());
            if let Some(b) = b {
                self.block(b, &[]);
            }
            if let Some(st) = self.st.take() {
                ends.push(st);
            }
        }
        self.st = merge(&pre, ends);
    }

    fn same(&mut self, want: &St, at: Span, what: &str) {
        let Some(st) = self.st.clone() else { return };
        let mut names: Vec<&Name> = want.keys().chain(st.keys()).collect();
        names.sort();
        names.dedup();
        for n in names {
            let fits = match n.split_once('.') {
                Some((r, _)) if want.contains_key(r) => {
                    let w = part(want, n);
                    join(part(&st, n), w) == w
                }
                Some(_) => true,
                None => want.get(n).is_none_or(|w| st.get(n) == Some(w)),
            };
            if !fits {
                self.err(
                    at,
                    yan_diag::message("I001.state", &[("name", n), ("what", what)]),
                );
            }
        }
    }

    /// `want` with the state here of each part it says is no part of its value.
    fn met(&self, mut want: St) -> St {
        for (k, s) in self.st.iter().flatten().filter(|(k, _)| k.contains('.')) {
            if part(&want, k) == S::Void {
                want.insert(k.clone(), *s);
            }
        }
        want
    }

    fn restrict(&self, within: &St) -> St {
        let st = self.st.iter().flatten();
        st.filter(|(k, _)| within.contains_key(k.split_once('.').map_or(k.as_str(), |(r, _)| r)))
            .map(|(k, s)| (k.clone(), *s))
            .collect()
    }

    fn stmt(&mut self, s: &Stmt, next: &[Stmt]) {
        self.stmt_inner(s, next);
        let cleanup = match &s.kind {
            StmtKind::Drop(_) => true,
            StmtKind::If { cond, then, .. } => self.guarded(cond, then).is_some(),
            _ => flag_set(s).is_some(),
        };
        if !cleanup {
            self.check_leaving(s.span);
        }
    }

    fn stmt_inner(&mut self, s: &Stmt, next: &[Stmt]) {
        let at = s.span;
        if let StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) =
            &s.kind
        {
            self.failing_edge(rhs, &s.kind, at);
        }
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                if let Pat::Bind(x) = pat {
                    self.tys.insert(x.clone(), ty.clone());
                    if matches!(rhs, Rhs::Atom(Atom::Lit(Literal::Bool(true), _))) {
                        self.flags.push(x.clone());
                    }
                }
                if let Some(f) = is_flag_init(s)
                    && let Some(x) = self.guards.get(f).cloned()
                {
                    if let Some(l) = self
                        .scopes
                        .last_mut()
                        .and_then(|sc| sc.iter_mut().find(|l| l.name == x))
                    {
                        l.flag = Some(f.clone());
                    }
                    return;
                }
                self.closure(rhs, at);
                self.consume(&s.kind, next, at, false);
                if let (Rhs::Proj(p), Pat::Bind(x)) = (rhs, pat)
                    && !self.copy.is_copy(ty)
                {
                    let v = own::proj_view(&self.views, p);
                    self.views.insert(x.clone(), v);
                } else if let Pat::Bind(x) = pat {
                    self.views.remove(x);
                }
                if !matches!(rhs, Rhs::Proj(_)) {
                    for (n, _) in owned_binders(&self.copy, pat, ty) {
                        self.declare(n);
                    }
                }
            }
            StmtKind::Assign {
                place, moved, rhs, ..
            } => {
                self.closure(rhs, at);
                self.consume(&s.kind, next, at, false);
                let x = &place.root;
                if let Some(path) = field_path(place).filter(|p| !p.is_empty()) {
                    let gone = own::consumption(&s.kind, &self.views).partial;
                    self.fill(x, &path, moved, &gone, next, at);
                }
                if place.projs.is_empty()
                    && let Some(old) = self.st.as_ref().and_then(|st| st.get(x)).copied()
                {
                    if old != S::Gone {
                        self.err(at, yan_diag::message("I001.overwrite", &[("name", x)]));
                    }
                    // The new value is whole.
                    for k in self.parts_of(x) {
                        self.filled(k, next, at);
                    }
                    if let Some(f) = self.flag_of(x) {
                        if !sets_flag(next, &f, true) {
                            self.err(
                                at,
                                yan_diag::message("I001.flag_set", &[("flag", &f), ("name", x)]),
                            );
                        }
                        // the flag, not the state, tracks a flagged local; it is armed again
                        self.st
                            .as_mut()
                            .expect("reachable")
                            .insert(x.clone(), S::Live);
                    } else {
                        self.st
                            .as_mut()
                            .expect("reachable")
                            .insert(x.clone(), S::Live);
                    }
                }
            }
            StmtKind::Rhs(rhs) => {
                self.closure(rhs, at);
                self.consume(&s.kind, next, at, false);
            }
            StmtKind::Yield(_) => self.consume(&s.kind, next, at, false),
            StmtKind::Drop(_) => self.consume(&s.kind, next, at, false),
            StmtKind::Reuse { name, .. } => self.reuse(s, name, next),
            StmtKind::If {
                cond,
                then,
                els: None,
            } if self.guarded(cond, then).is_some() => {
                let d = self.guarded(cond, then).expect("checked");
                let st = self.st.clone().expect("reachable");
                self.check_parts(&d, &st, at);
                self.void_parts(&d.name);
                if let Some(st) = &mut self.st {
                    st.insert(d.name, S::Gone);
                }
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.branches([Some(then), els.as_ref()]);
            }
            StmtKind::Match { scrutinee, arms } => {
                let mut base = None;
                if let Atom::Name(x, _) = scrutinee {
                    let v = own::scrutinee_view(&self.views, x);
                    if self.st.as_ref().is_some_and(|st| st.contains_key(&v.root)) {
                        base = Some(v);
                    }
                }
                let pre = self.st.clone().expect("reachable");
                let mut ends = Vec::new();
                for (p, b) in arms {
                    self.st = Some(pre.clone());
                    if let Some(v) = &base {
                        self.rule_out(p, v);
                    }
                    let ty = match scrutinee {
                        Atom::Name(x, _) => self.tys.get(x),
                        Atom::Lit(..) => None,
                    };
                    let bound = base
                        .as_ref()
                        .map(|v| own::pat_views(p, &self.copy, ty, v))
                        .unwrap_or_default();
                    for (n, v) in &bound {
                        self.views.insert(n.clone(), v.clone());
                    }
                    self.block(b, &[]);
                    for (n, _) in &bound {
                        self.views.remove(n);
                    }
                    if let Some(st) = self.st.take() {
                        ends.push(st);
                    }
                }
                self.st = merge(&pre, ends);
            }
            StmtKind::Loop { label, body, .. } => {
                let entry = self.st.clone().expect("reachable");
                self.loops.push(Loop {
                    label: label.clone(),
                    pos: (self.scopes.len(), 0),
                    entry: entry.clone(),
                    brk: None,
                });
                self.block(body, &[]);
                if self.st.is_some() {
                    let lp = self.restrict(&entry);
                    self.st = Some(lp);
                    self.same(
                        &entry,
                        at,
                        &yan_diag::message("post.next_loop_iteration", &[]),
                    );
                }
                let lp = self.loops.pop().expect("pushed above");
                self.st = lp.brk;
            }
            StmtKind::ComptimeFor { body, .. } => {
                let entry = self.st.clone().expect("reachable");
                self.block(body, &[]);
                if self.st.is_some() {
                    self.st = Some(self.restrict(&entry));
                    self.same(&entry, at, &yan_diag::message("post.next_iteration", &[]));
                }
                self.st = Some(entry);
            }
            StmtKind::Break { label, .. } | StmtKind::Continue { label } => {
                let Some(i) = self
                    .loops
                    .iter()
                    .rposition(|l| l.label == *label)
                    .or(self.loops.len().checked_sub(1))
                else {
                    self.st = None;
                    return;
                };
                self.consume(&s.kind, next, at, true);
                let (pos, entry) = (self.loops[i].pos, self.loops[i].entry.clone());
                self.require_gone(pos, at, &yan_diag::message("post.before_leaving_loop", &[]));
                self.st = Some(self.restrict(&entry));
                if matches!(s.kind, StmtKind::Break { .. }) {
                    match self.loops[i].brk.clone() {
                        None => self.loops[i].brk = self.st.clone(),
                        Some(t) => {
                            let t = self.met(t);
                            self.same(&t, at, &yan_diag::message("post.other_breaks", &[]));
                            self.loops[i].brk = Some(t);
                        }
                    }
                } else {
                    self.same(
                        &entry,
                        at,
                        &yan_diag::message("post.next_loop_iteration", &[]),
                    );
                }
                self.st = None;
            }
            StmtKind::Jp { .. } => unreachable!("join points are walked by `seq`"),
            StmtKind::Jump { name, .. } => {
                self.consume(&s.kind, next, at, true);
                if let Some(jp) = self.jps.get(name).cloned() {
                    self.require_gone(jp.pos, at, &yan_diag::message("post.before_jump", &[]));
                    match jp.entry {
                        Some(want) => {
                            self.st = Some(self.restrict(&want));
                            let want = self.met(want);
                            self.same(&want, at, &yan_diag::message("post.join_point", &[]));
                            self.jps.get_mut(name).expect("found").entry = Some(want);
                        }
                        None => {
                            let entry = self.restrict(&jp.decl);
                            self.jps.get_mut(name).expect("found").entry = Some(entry);
                        }
                    }
                }
                self.st = None;
            }
            StmtKind::Ret(_) | StmtKind::Fail(_) | StmtKind::Become(_) => {
                self.consume(&s.kind, next, at, true);
                self.require_gone(
                    (0, 0),
                    at,
                    &yan_diag::message("post.before_leaving_function", &[]),
                );
                self.st = None;
            }
            StmtKind::Unreachable => self.st = None,
            StmtKind::With { handler, body, .. } => {
                self.consume(&s.kind, next, at, false);
                let held = self.copy.with_local(handler, |n| self.tys.get(n));
                let held: Vec<Name> = held.into_iter().map(|(n, _)| n).collect();
                self.block(body, &held);
                // The name outside the body is the one the `with` took.
                if let Some(st) = &mut self.st {
                    st.extend(held.into_iter().map(|n| (n, S::Gone)));
                }
            }
            StmtKind::Deadline { body, .. } | StmtKind::Unsafe(body) => {
                self.consume(&s.kind, next, at, false);
                self.block(body, &[]);
            }
            // Branch bindings stay visible after the `par`: they belong to the enclosing scope.
            // The join points that are part of a branch (`r = f() else x`, nested in a nested
            // `else`) declare their bodies into the enclosing scope too, and the code after the
            // `par` continues from the end of the bodies.
            StmtKind::Par { blocks, .. } => blocks.iter().for_each(|b| {
                self.branch_jps.extend(yan_core::bindings::branch_jps(b));
                let (pending, prev) = self.seq(&b.stmts, false);
                self.jp_bodies(pending);
                self.restore_jps(prev);
            }),
            StmtKind::Assert(_) | StmtKind::Asm { .. } => {}
        }
    }

    /// The parts of what `v` views that a value matching `p` does not have.
    fn rule_out(&mut self, p: &Pat, v: &own::View) {
        let base = part_key(&v.root, &v.path);
        let base = base.trim_end_matches('.');
        for k in self.parts_of(&v.root) {
            let Some(path) = k.strip_prefix(base).and_then(|k| k.strip_prefix('.')) else {
                continue;
            };
            let path: Vec<Name> = path.split('.').map(Into::into).collect();
            if own::rules_out(p, &self.copy, &path)
                && let Some(st) = &mut self.st
            {
                st.insert(k, S::Void);
            }
        }
    }

    /// `if _dN { drop x }` for the flag of `x`.
    fn guarded(&self, cond: &Atom, then: &Block) -> Option<Dropped> {
        let (
            Atom::Name(f, _),
            [
                Stmt {
                    kind: StmtKind::Drop(x),
                    ..
                },
            ],
        ) = (cond, &then.stmts[..])
        else {
            return None;
        };
        (self.flag_of(&x.name).as_deref() == Some(f)).then(|| x.clone())
    }
}

/// The parts that the drops in `b` list. A closure's body has its own.
fn listed(b: &Block, out: &mut HashMap<Name, Vec<Name>>) {
    let mut note = |d: &Dropped| {
        for p in &d.except {
            let flags = out.entry(part_key(&d.name, &p.path)).or_default();
            if let Some(f) = p.flag.as_ref().filter(|f| !flags.contains(f)) {
                flags.push(f.clone());
            }
        }
    };
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Drop(d) => note(d),
            StmtKind::Assign { place, moved, .. } if !moved.is_empty() => note(&Dropped {
                name: place.root.clone(),
                except: moved.clone(),
            }),
            _ => {}
        }
        match &s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                if let Rhs::Propagate { drops, .. } = rhs {
                    drops.iter().for_each(&mut note);
                }
            }
            _ => {}
        }
    }
    let inner = b.stmts.iter().flat_map(yan_core::bindings::children);
    inner.for_each(|b| listed(b, out));
}

fn merge(pre: &St, ends: Vec<St>) -> Option<St> {
    let mut it = ends.iter();
    let first = it.next()?;
    let part_of_pre = |k: &&Name| k.split_once('.').is_some_and(|(r, _)| pre.contains_key(r));
    let parts: HashSet<&Name> = (ends.iter().flat_map(HashMap::keys))
        .filter(part_of_pre)
        .collect();
    let whole = pre.keys().filter(|k| !k.contains('.')).filter_map(|k| {
        let v = it.clone().fold(*first.get(k)?, |a, e| join(a, e[k]));
        Some((k.clone(), v))
    });
    let parts = parts.into_iter().map(|k| {
        let states = ends.iter().map(|e| part(e, k));
        (k.clone(), states.reduce(join).expect("an end"))
    });
    Some(whole.chain(parts).collect())
}
