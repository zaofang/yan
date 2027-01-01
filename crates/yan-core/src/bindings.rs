//! The types of the names a pattern binds, from the type of the value it matches. A trait
//! method dispatches on the declared type of its first argument, so the passes that resolve
//! one statically (instantiating generic impls, the interpreter) follow pattern bindings here.

use crate::ast::*;
use crate::subst;
use std::collections::{HashMap, HashSet};

/// Where a pattern stands, which decides what a bare name in it means.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// The whole pattern of a `let`: a name there always binds, so `let A: S = s` declares a
    /// local `A` even where a variant is named `A`, as the checker binds it.
    Let,
    /// A `match` arm's pattern, or a part of any pattern: a name of a variant there, with fields
    /// or without, tests for that variant and binds nothing (R1558, [`names_variant`]).
    Test,
}

impl Site {
    /// Whether a bare name at this site binds, where `variant` says whether it names a variant
    /// ([`names_variant`]). The one rule every pass that renames or types binders follows.
    pub fn binds(self, variant: impl FnOnce() -> bool) -> bool {
        self == Site::Let || !variant()
    }
}

/// How a walk of patterns reads a bare name at [`Site::Test`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reading {
    /// Yan Core's (R1558): a name the prelude or the module declares a variant by, with fields
    /// or without, names that variant ([`names_variant`]).
    Core,
    /// Elaboration's output before it renames each binder spelled like a variant ([`binders`]):
    /// it writes a test for a variant with fields as `B { .. }`, and a bare name for a variant
    /// only where that is a variant without fields of the type the name meets, so any other bare
    /// name there is a binder the surface wrote (#4492).
    Lowered,
}

/// Calls `out` with each name `p` binds and its type, when the matched value has type `t` and
/// `p` stands at `site`. A refinement binds as its base type does, and its binder keeps it.
pub fn bind<'p>(
    m: &Module,
    p: &'p Pat,
    t: &Type,
    site: Site,
    out: &mut dyn FnMut(&'p Name, &Type),
) {
    bind_as(m, p, t, site, Reading::Core, out)
}

fn bind_as<'p>(
    m: &Module,
    p: &'p Pat,
    t: &Type,
    site: Site,
    read: Reading,
    out: &mut dyn FnMut(&'p Name, &Type),
) {
    let part = Site::Test;
    match (p, t) {
        (Pat::Bind(n), _) => {
            let variant = || match read {
                Reading::Core => names_variant(m, n),
                Reading::Lowered => matches!(t, Type::Named(sum) if is_unit(m, sum, n)),
            };
            if site.binds(variant) {
                out(n, t)
            }
        }
        (_, Type::Refined { ty, .. }) => bind_as(m, p, ty, site, read, out),
        (Pat::Tuple(ps), Type::Tuple(ts)) => ps
            .iter()
            .zip(ts)
            .for_each(|(p, t)| bind_as(m, p, t, part, read, out)),
        (Pat::Or(ps), _) => ps.iter().for_each(|p| bind_as(m, p, t, part, read, out)),
        (Pat::Slice { elems, rest }, Type::Named(n)) => {
            if let Some(TArg::Type(e)) = n.args.first() {
                elems.iter().for_each(|p| bind_as(m, p, e, part, read, out));
            }
            if let Some(Some(r)) = rest {
                out(r, t);
            }
        }
        (
            Pat::Ctor {
                path,
                fields: Some((fs, _)),
            },
            Type::Named(n),
        ) => {
            let ctor = path.last().expect("paths are non-empty");
            for (f, sub) in fs {
                if let Some(ft) = field(m, n, ctor, f) {
                    bind_as(m, sub, &ft, part, read, out);
                }
            }
        }
        _ => {}
    }
}

/// Whether `name` is a variant without fields of the sum type `n`.
fn is_unit(m: &Module, n: &Named, name: &str) -> bool {
    match item(m, n) {
        Some(ItemKind::Sum(s)) => (s.variants.iter()).any(|v| v.name == name && is_unit_variant(v)),
        _ => false,
    }
}

/// Whether `v` is a variant without fields, which a bare name constructs as a value.
pub fn is_unit_variant(v: &Variant) -> bool {
    v.fields.as_deref().is_none_or(<[Field]>::is_empty)
}

/// The names of the variants the prelude and `items` declare, with fields or without.
fn variant_names(items: &[Item]) -> impl Iterator<Item = &Name> {
    (crate::prelude::items().iter().chain(items))
        .filter_map(|it| match &it.kind {
            ItemKind::Sum(s) => Some(&s.variants),
            _ => None,
        })
        .flatten()
        .map(|v| &v.name)
}

/// Whether the bare name `n` in a pattern of `m` names a variant: one the prelude or `m`
/// declares by that name, with fields or without. At [`Site::Test`] such a name tests for that
/// variant, whatever its fields, and binds nothing (R1558); `B { .. }` is the same test written
/// with its fields. [`variants`] is the same fact as a set, for a pass that asks it often.
pub fn names_variant(m: &Module, n: &str) -> bool {
    variant_names(&m.items).any(|v| v == n)
}

/// The names of the variants the prelude and `items` declare, with fields or without, for a pass
/// that reads a pattern without its type: at [`Site::Test`] a bare name among them tests for
/// that variant and binds nothing ([`names_variant`], R1558).
pub fn variants(items: &[Item]) -> HashSet<Name> {
    variant_names(items).cloned().collect()
}

/// The names of the variants without fields that the prelude and `items` declare: a bare name
/// among them, read as a value, is that variant.
pub fn units(items: &[Item]) -> HashSet<Name> {
    (crate::prelude::items().iter().chain(items))
        .filter_map(|it| match &it.kind {
            ItemKind::Sum(s) => Some(s.variants.iter().filter(|v| is_unit_variant(v))),
            _ => None,
        })
        .flatten()
        .map(|v| v.name.clone())
        .collect()
}

/// The record or sum `n` names: the one declared at its whole path, else one whose last segment
/// is its last, as a name the module refers to unqualified.
pub(crate) fn item<'m>(m: &'m Module, n: &Named) -> Option<&'m ItemKind> {
    let head = n.path.last()?;
    let path = |k: &'m ItemKind| match k {
        ItemKind::Record(r) => Some(&r.path),
        ItemKind::Sum(s) => Some(&s.path),
        _ => None,
    };
    let items = || (crate::prelude::items().iter().chain(&m.items)).map(|it| &it.kind);
    (items().find(|k| path(k) == Some(&n.path)))
        .or_else(|| items().find(|k| path(k).and_then(|p| p.last()) == Some(head)))
}

/// The type of field `f` of constructor `ctor` in a value of type `n`.
pub(crate) fn field(m: &Module, n: &Named, ctor: &str, f: &str) -> Option<Type> {
    let (tparams, fields) = match item(m, n)? {
        ItemKind::Record(r) => (&r.tparams, &r.fields),
        ItemKind::Sum(s) => {
            let v = s.variants.iter().find(|v| v.name == ctor)?;
            (&s.tparams, v.fields.as_ref()?)
        }
        _ => return None,
    };
    let field = fields.iter().find(|x| x.name == f)?;
    Some(subst::apply(&field.ty, tparams, &n.args))
}

/// The fields of variant `v` of a value of type `n`, with their types there.
pub fn variant_fields(m: &Module, n: &Named, v: &str) -> Option<Vec<(Name, Type)>> {
    let ItemKind::Sum(s) = item(m, n)? else {
        return None;
    };
    let v = s.variants.iter().find(|x| x.name == v)?;
    let fields = v.fields.iter().flatten();
    let at = |f: &Field| subst::apply(&f.ty, &s.tparams, &n.args);
    Some(fields.map(|f| (f.name.clone(), at(f))).collect())
}

/// The join points a block jumps to that no block within it declares (`Block.jumpsOut`).
fn jumps_out(b: &Block) -> Vec<&str> {
    let mut out = Vec::new();
    for s in &b.stmts {
        let inner: Vec<&Block> = match &s.kind {
            StmtKind::Jump { name, .. } => {
                out.push(name.as_str());
                continue;
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).collect()
            }
            StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
            StmtKind::Loop { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => vec![body],
            StmtKind::Par { blocks, .. } => blocks.iter().collect(),
            _ => Vec::new(),
        };
        out.extend(inner.into_iter().flat_map(jumps_out));
    }
    let declared: Vec<&str> = (b.stmts.iter())
        .filter_map(|s| match &s.kind {
            StmtKind::Jp { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    out.retain(|k| !declared.contains(k));
    out
}

/// A `par` whose branches jump to no join point outside them exports what its branches bind
/// to the enclosing block (`parExports`), so their bindings are no boundary.
pub fn par_exports(blocks: &[Block]) -> bool {
    blocks.iter().all(|b| jumps_out(b).is_empty())
}

/// The join points of the `par` branch `b` whose bodies are part of the branch rather than
/// scopes of their own: those at the top of the branch and, recursively, those at the top of
/// such a body, that the branch runs on every path by which it completes (`ran`). A binding the
/// surface writes at the top of a branch (`v = f() else d`) lands in the body of a join point
/// there that every arm jumps to, and a nested `else` (`v = (f() else e -> d) else d`) puts
/// that join point at the top of another (#4279). What these bodies bind is what the branch
/// binds: owned to the end of the enclosing block, and visible after the `par` as `jp_exports`
/// says (9.2), so the ownership fact (`yan-opt` `owned`), the drop pass, its check (`yan-check`
/// `post`), the join point rewrite (`yan-opt` `joins`) and `unshadow` declare these bodies into
/// the enclosing scope. A join point at the top that the branch may complete without running
/// (`if c { jump k() } else { }`), and one anywhere else in the branch (in an arm, a loop or
/// any other nested block), keeps a scope of its own: what it binds ends with its body (#3406).
/// A branch with a body that jumps to a join point it does not declare is not followed; there
/// every join point at the top is part of the branch. Identified by address.
pub fn branch_jps(b: &Block) -> HashSet<*const Stmt> {
    let mut all = HashSet::new();
    let mut closed = true;
    walk_branch_jps(b, &mut |s, body| {
        all.insert(std::ptr::from_ref(s));
        closed &= jumps_out(body).is_empty();
    });
    if !closed {
        return all;
    }
    (ran(b).into_iter().flatten())
        .filter(|s| all.contains(s))
        .collect()
}

fn walk_branch_jps<'b>(b: &'b Block, out: &mut dyn FnMut(&'b Stmt, &'b Block)) {
    let mut todo = vec![b];
    while let Some(b) = todo.pop() {
        for s in &b.stmts {
            if let StmtKind::Jp { body, .. } = &s.kind {
                out(s, body);
                todo.push(body);
            }
        }
    }
}

/// The bindings of a `par`'s join point bodies that are visible after the `par` (9.2): for each
/// `let` at the top of a body that is part of a branch (`branch_jps`), the names it binds that
/// nothing else in the `par` binds. The branch runs that `let` on every path by which it
/// completes, so the name has one binding there, one type and one value whatever the schedule
/// and whichever arm jumped. Every other binding a join point body makes ends with the body, as
/// a block's do (3.5): before the jump, after it and after the block it is out of scope
/// (#3406). Each pass that scopes names (`yan-check` and its loan analysis, the interpreter,
/// `yan-opt` `unshadow`) asks this; native lowering reads `unshadow`'s output. Empty for a
/// `par` that exports nothing (`par_exports`). Identified by address.
pub fn jp_exports(m: &Module, blocks: &[Block]) -> HashMap<*const Stmt, Vec<Name>> {
    (exports(m, blocks).into_iter())
        .map(|(s, ns)| (s, ns.into_iter().map(|(n, _)| n).collect()))
        .collect()
}

/// The names `jp_exports` makes visible after the `par`, with their types.
pub fn jp_export_types(m: &Module, blocks: &[Block]) -> Vec<(Name, Type)> {
    exports(m, blocks).into_values().flatten().collect()
}

fn exports(m: &Module, blocks: &[Block]) -> HashMap<*const Stmt, Vec<(Name, Type)>> {
    let mut out = HashMap::new();
    if !par_exports(blocks) {
        return out;
    }
    let mut count: HashMap<Name, usize> = HashMap::new();
    blocks.iter().for_each(|b| count_binders(m, b, &mut count));
    for b in blocks {
        let jps = branch_jps(b);
        let mut tops = Vec::new();
        walk_branch_jps(b, &mut |s, body| {
            if jps.contains(&std::ptr::from_ref(s)) {
                tops.extend(&body.stmts);
            }
        });
        for s in tops {
            let StmtKind::Let { pat, ty, .. } = &s.kind else {
                continue;
            };
            let mut names = Vec::new();
            bind(m, pat, ty, Site::Let, &mut |n, t| {
                if count.get(n) == Some(&1) {
                    names.push((n.clone(), t.clone()))
                }
            });
            if !names.is_empty() {
                out.insert(std::ptr::from_ref(s), names);
            }
        }
    }
    out
}

/// Counts the `let`s and join point parameters that bind each name anywhere in `b`, closure
/// bodies aside.
fn count_binders(m: &Module, b: &Block, out: &mut HashMap<Name, usize>) {
    for s in &b.stmts {
        match &s.kind {
            StmtKind::Let { pat, ty, .. } => bind(m, pat, ty, Site::Let, &mut |n, _| {
                *out.entry(n.clone()).or_default() += 1
            }),
            StmtKind::Jp { params, .. } => {
                for p in params {
                    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
                    *out.entry(name.clone()).or_default() += 1;
                }
            }
            _ => {}
        }
        children(s)
            .into_iter()
            .for_each(|c| count_binders(m, c, out));
    }
}

/// The join points that `s`, a statement of a block, jumps to and that no block within it
/// declares, sorted: a join point of the block among them that falls through continues after
/// `s` (R764).
pub fn jump_targets(s: &Stmt) -> Vec<&str> {
    let mut targets: Vec<&str> = children(s).into_iter().flat_map(jumps_out).collect();
    if let StmtKind::Jump { name, .. } = &s.kind {
        targets.push(name);
    }
    targets.sort_unstable();
    targets.dedup();
    targets
}

/// The blocks nested directly in `s`.
pub fn children(s: &Stmt) -> Vec<&Block> {
    match &s.kind {
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            std::iter::once(then).chain(els).collect()
        }
        StmtKind::Match { arms, .. } => arms.iter().map(|(_, b)| b).collect(),
        StmtKind::Loop { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::Deadline { body, .. }
        | StmtKind::Unsafe(body) => vec![body],
        StmtKind::Par { blocks, .. } => blocks.iter().collect(),
        _ => Vec::new(),
    }
}

/// The join points `b` declares, and recursively those at the top of their bodies, whose
/// bodies run on every path by which `b` completes: by falling off its end, or by a jump to a
/// join point it declares whose body falls through to the statement after the jump (R764).
/// `None` when `b` cannot complete. A body's jump to a join point it does not declare is not
/// followed (`branch_jps` checks there is none).
fn ran(b: &Block) -> Option<HashSet<*const Stmt>> {
    let bodies: HashMap<&str, (&Stmt, &Block)> = (b.stmts.iter())
        .filter_map(|s| match &s.kind {
            StmtKind::Jp { name, body, .. } => Some((name.as_str(), (s, body))),
            _ => None,
        })
        .collect();
    let mut cur = Some(HashSet::new());
    for s in &b.stmts {
        if matches!(s.kind, StmtKind::Jp { .. }) {
            continue;
        }
        let Some(now) = cur.take() else {
            // Reached only through a join point, which `ran` follows from the jump.
            continue;
        };
        let mut paths: Vec<HashSet<*const Stmt>> = Vec::new();
        if falls(s) {
            paths.push(now.clone());
        }
        for k in jump_targets(s) {
            if let Some(&(jp, body)) = bodies.get(k)
                && let Some(r) = ran(body)
            {
                let mut p = now.clone();
                p.insert(std::ptr::from_ref(jp));
                p.extend(r);
                paths.push(p);
            }
        }
        cur = paths.into_iter().reduce(|mut a, p| {
            a.retain(|k| p.contains(k));
            a
        });
    }
    cur
}

/// Whether `s` may complete normally, so that the statement after it runs next. Conservative:
/// only statements that leave on every path say no.
fn falls(s: &Stmt) -> bool {
    let block = |b: &Block| {
        b.stmts
            .iter()
            .any(|s| matches!(s.kind, StmtKind::Jp { .. }))
            || b.stmts.last().is_none_or(falls)
    };
    match &s.kind {
        StmtKind::Jump { .. }
        | StmtKind::Ret(_)
        | StmtKind::Fail(_)
        | StmtKind::Become(_)
        | StmtKind::Unreachable
        | StmtKind::Break { .. }
        | StmtKind::Continue { .. } => false,
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            els.as_ref().is_none_or(|e| block(then) || block(e))
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|(_, b)| block(b)),
        _ => true,
    }
}

/// The type of each capture of each closure literal, by the literal's address, in capture order:
/// the type of the binding the captured name refers to where the literal stands (a parameter, a
/// `let`, a pattern binder, a join point, `comptime for` or closure parameter, a name a `par`
/// exports, or a capture of an enclosing literal), `None` where none is declared. The passes
/// that decide what a `once` closure's body owns on entry read its captures' types here
/// (`yan_check::own::entry_captures`), as the literal does not write them.
pub type CaptureTypes = HashMap<*const Closure, Vec<Option<Type>>>;

/// [`CaptureTypes`] of the closure literals in a body with parameters `params`, at any depth.
pub fn capture_types(m: &Module, params: &[Param], body: &Block) -> CaptureTypes {
    walk(m, params, body, None).out
}

/// The type of the name that each `with` in a body with parameters `params` binds as its handler,
/// by the statement's address.
pub fn handler_types(m: &Module, params: &[Param], body: &Block) -> HashMap<*const Stmt, Type> {
    walk(m, params, body, None).handlers
}

/// Each name a body with parameters `params` binds, by address and with its name, in walk order: a `let`'s and a
/// `match` arm's pattern binders, and a join point's, `comptime for`'s and closure literal's
/// parameters. The body is elaboration's output before it renames each binder spelled like a
/// variant (`yan_elab`'s `variant_locals`), so a pattern's bare name is read with the type of
/// the value it meets ([`Reading::Lowered`]): one that names a variant without fields of that
/// type binds nothing at [`Site::Test`], and any other binds, as the surface wrote it. The parameters `params`
/// are not among them. An arm of a `match` whose scrutinee has no declared type, a literal or a
/// name the body does not bind, binds nothing here.
pub fn binders(m: &Module, params: &[Param], body: &Block) -> Vec<(*const Name, Name)> {
    walk(m, params, body, Some(Vec::new()))
        .binders
        .unwrap_or_default()
}

fn walk<'m>(
    m: &'m Module,
    params: &[Param],
    body: &Block,
    binders: Option<Vec<(*const Name, Name)>>,
) -> Captures<'m> {
    let read = match binders {
        Some(_) => Reading::Lowered,
        None => Reading::Core,
    };
    let mut w = Captures {
        m,
        scopes: vec![param_types(params)],
        out: HashMap::new(),
        handlers: HashMap::new(),
        binders,
        read,
    };
    w.block(body);
    w
}

/// [`CaptureTypes`] of every closure literal in the bodies of `m`'s functions, instances,
/// methods and tests.
pub fn module_capture_types(m: &Module) -> CaptureTypes {
    let mut out = HashMap::new();
    for it in &m.items {
        match &it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) | ItemKind::Inst(Inst { def: f, .. }) => {
                if let Some(b) = &f.body {
                    out.extend(capture_types(m, &f.params, b));
                }
            }
            ItemKind::Impl(i) => {
                for f in &i.fns {
                    if let Some(b) = &f.body {
                        out.extend(capture_types(m, &f.params, b));
                    }
                }
            }
            ItemKind::Test(t) => out.extend(capture_types(m, &[], &t.body)),
            _ => {}
        }
    }
    out
}

fn param_types(params: &[Param]) -> HashMap<Name, Type> {
    params
        .iter()
        .filter_map(|p| match p {
            Param::Value { name, ty, .. } => Some((name.clone(), ty.clone())),
            Param::Cap { .. } => None,
        })
        .collect()
}

/// Records binder `n` where [`binders`] asks for them.
fn met(binders: &mut Option<Vec<(*const Name, Name)>>, n: &Name) {
    if let Some(b) = binders {
        b.push((std::ptr::from_ref(n), n.clone()));
    }
}

struct Captures<'m> {
    m: &'m Module,
    scopes: Vec<HashMap<Name, Type>>,
    out: CaptureTypes,
    handlers: HashMap<*const Stmt, Type>,
    /// The binders the walk has met, by address, when [`binders`] asks for them.
    binders: Option<Vec<(*const Name, Name)>>,
    /// How a bare name in a pattern reads: as elaboration wrote it for [`binders`], else as
    /// Yan Core reads it.
    read: Reading,
}

impl Captures<'_> {
    fn ty(&self, n: &str) -> Option<Type> {
        self.scopes.iter().rev().find_map(|s| s.get(n)).cloned()
    }

    fn block(&mut self, b: &Block) {
        self.within(HashMap::new(), b);
    }

    /// `b` as a scope of its own that starts with `bound`.
    fn within(&mut self, bound: HashMap<Name, Type>, b: &Block) {
        self.scopes.push(bound);
        b.stmts.iter().for_each(|s| self.stmt(s));
        self.scopes.pop();
    }

    fn stmt(&mut self, s: &Stmt) {
        if let StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) =
            &s.kind
            && let Rhs::Closure(c) = rhs
        {
            self.closure(c);
        }
        let m = self.m;
        match &s.kind {
            StmtKind::Let { pat, ty, .. } => {
                let scope = self.scopes.last_mut().expect("in a scope");
                let binders = &mut self.binders;
                bind_as(m, pat, ty, Site::Let, self.read, &mut |n, t| {
                    scope.insert(n.clone(), t.clone());
                    met(binders, n);
                });
            }
            StmtKind::Match { scrutinee, arms } => {
                let ty = match scrutinee {
                    Atom::Name(n, _) => self.ty(n),
                    Atom::Lit(..) => None,
                };
                for (p, b) in arms {
                    let mut bound = HashMap::new();
                    if let Some(t) = &ty {
                        let binders = &mut self.binders;
                        bind_as(m, p, t, Site::Test, self.read, &mut |n, t| {
                            bound.insert(n.clone(), t.clone());
                            met(binders, n);
                        });
                    }
                    self.within(bound, b);
                }
            }
            StmtKind::Jp { params, body, .. } => {
                self.param_binders(params);
                self.within(param_types(params), body)
            }
            StmtKind::ComptimeFor { name, ty, body, .. } => {
                met(&mut self.binders, name);
                self.within(HashMap::from([(name.clone(), ty.clone())]), body)
            }
            StmtKind::Par { blocks, .. } => {
                blocks.iter().for_each(|b| self.block(b));
                let exported = jp_export_types(m, blocks);
                (self.scopes.last_mut().expect("in a scope")).extend(exported);
            }
            StmtKind::With { handler, body, .. } => {
                if let Atom::Name(n, _) = handler
                    && let Some(t) = self.ty(n)
                {
                    self.handlers.insert(std::ptr::from_ref(s), t);
                }
                self.block(body);
            }
            _ => children(s).into_iter().for_each(|b| self.block(b)),
        }
    }

    /// The value parameters `ps` of a join point or closure literal, as binders.
    fn param_binders(&mut self, ps: &[Param]) {
        for p in ps {
            if let Param::Value { name, .. } = p {
                met(&mut self.binders, name);
            }
        }
    }

    /// A closure's body sees its parameters and its captures, typed where the literal stands.
    fn closure(&mut self, c: &Closure) {
        let tys: Vec<Option<Type>> = c.captures.iter().map(|(_, n, _)| self.ty(n)).collect();
        let mut bound = param_types(&c.params);
        for ((_, n, _), t) in c.captures.iter().zip(&tys) {
            if let Some(t) = t {
                bound.entry(n.clone()).or_insert_with(|| t.clone());
            }
        }
        self.out.insert(std::ptr::from_ref(c), tys);
        self.param_binders(&c.params);
        let outer = std::mem::replace(&mut self.scopes, vec![bound]);
        self.block(&c.body);
        self.scopes = outer;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_variant_without_fields_binds_nothing() {
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nsum S { A, B { x: i64 } }\nfn f() -> Unit {\n    ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let s = Type::Named(Named {
            path: vec!["S".into()],
            args: Vec::new(),
        });
        let names = |p: &Pat| {
            let mut out = Vec::new();
            bind(&m, p, &s, Site::Test, &mut |n, _| out.push(n.clone()));
            out
        };
        assert!(names(&Pat::Bind("A".into())).is_empty());
        assert_eq!(names(&Pat::Bind("a".into())), ["a"]);
        // `B` has a field, and a bare `B` still names it (R1558, #4522).
        assert!(names(&Pat::Bind("B".into())).is_empty());
        // So does a variant of the prelude, with fields or without.
        assert!(names(&Pat::Bind("Some".into())).is_empty());
        assert!(names(&Pat::Bind("None".into())).is_empty());
        assert!(names_variant(&m, "B") && names_variant(&m, "Ok") && !names_variant(&m, "a"));
        assert_eq!(variants(&m.items).contains("B"), names_variant(&m, "B"));
    }

    #[test]
    fn elaboration_output_reads_a_bare_name_by_the_type_it_meets() {
        // Before elaboration renames them, a surface binder spelled like a variant is a bare
        // name: `B` here, which has fields, and `A` in a field of another type (#4492).
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nsum S { A, B { x: i64 } }\nsum T { P { s: i64 } }\n\
             fn f(let s: S, let t: T) -> Unit {\n    match s {\n        B => {}\n        A => {}\n    }\n\
             \x20   match t {\n        P { s: A } => {}\n    }\n    ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let ItemKind::Fn(f) = &m.items[2].kind else {
            unreachable!()
        };
        let found: Vec<Name> = (binders(&m, &f.params, f.body.as_ref().unwrap()).into_iter())
            .map(|(_, n)| n)
            .collect();
        assert_eq!(found, ["B", "A"]);
    }

    #[test]
    fn a_branch_holds_the_join_points_at_its_top_and_at_the_top_of_their_bodies() {
        // `k2` and `k6` (a nested `else`, #4279) are part of the branch; `k9`, in an arm, is not.
        let (m, d) = crate::parse(
            "t.yir",
            "module t\nfn f(let c: bool) -> Unit {\n par {\n  {\n   jp k2(let a: i64) {\n\
             jp k6(let b: i64) {\n     let v: i64 = b\n    }\n    if c {\n\
             jp k9() {\n      let w: i64 = a\n     }\n     jump k9()\n    }\n    jump k6(a)\n\
             }\n   jump k2(1)\n  }\n }\n ret ()\n}\n",
        );
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let body = f.body.as_ref().expect("a body");
        let StmtKind::Par { blocks, .. } = &body.stmts[0].kind else {
            panic!("a par")
        };
        let jps = branch_jps(&blocks[0]);
        let StmtKind::Jp { body: k2, .. } = &blocks[0].stmts[0].kind else {
            panic!("k2")
        };
        assert_eq!(jps.len(), 2);
        assert!(jps.contains(&std::ptr::from_ref(&blocks[0].stmts[0])));
        assert!(jps.contains(&std::ptr::from_ref(&k2.stmts[0])));
    }

    /// The module `src` parses to.
    fn module_of(src: &str) -> Module {
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        m.expect("parses")
    }

    fn par_blocks(m: &Module) -> &[Block] {
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let body = f.body.as_ref().expect("a body");
        let StmtKind::Par { blocks, .. } = &body.stmts[0].kind else {
            panic!("a par")
        };
        blocks
    }

    #[test]
    fn a_branch_exports_what_its_join_point_bodies_bind_on_every_path_and_nowhere_else() {
        // `k` runs whichever arm is taken, so `a` is exported; `m` runs on one path only, so its
        // `b` is not and `m` is no part of the branch; `p` is bound twice in the `par` (#3406).
        let m = module_of(
            "module t\nfn f(let c: bool) -> Unit {\n par {\n  {\n   jp k(let x: i64) {\n\
             let a: i64 = x\n    let p: i64 = x\n   }\n   jp m() {\n    let b: i64 = 1\n   }\n\
             if c {\n    jump k(1)\n   } else {\n    jump k(2)\n   }\n   if c {\n    jump m()\n\
             }\n  }\n  {\n   let p: i64 = 3\n  }\n }\n ret ()\n}\n",
        );
        let blocks = par_blocks(&m);
        let jps = branch_jps(&blocks[0]);
        assert_eq!(jps.len(), 1);
        assert!(jps.contains(&std::ptr::from_ref(&blocks[0].stmts[0])));
        let StmtKind::Jp { body: k, .. } = &blocks[0].stmts[0].kind else {
            panic!("k")
        };
        let exports = jp_exports(&m, blocks);
        assert_eq!(exports.len(), 1, "{exports:?}");
        assert_eq!(exports[&std::ptr::from_ref(&k.stmts[0])], ["a"]);
    }

    #[test]
    fn a_par_whose_branch_jumps_out_exports_no_join_point_binding() {
        let m = module_of(
            "module t\nfn f() -> Unit {\n jp out() {\n  ret ()\n }\n par {\n  {\n\
             jp k() {\n    let a: i64 = 1\n   }\n   jump k()\n   jump out()\n  }\n }\n\
             ret ()\n}\n",
        );
        let ItemKind::Fn(f) = &m.items[0].kind else {
            panic!("a function")
        };
        let StmtKind::Par { blocks, .. } = &f.body.as_ref().expect("a body").stmts[1].kind else {
            panic!("a par")
        };
        assert!(jp_exports(&m, blocks).is_empty());
    }

    #[test]
    fn a_let_binds_its_name_even_where_a_variant_has_it() {
        let (m, d) = crate::parse("t.yir", "module t\nsum S { A, B }\n");
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let s = Type::Named(Named {
            path: vec!["S".into()],
            args: Vec::new(),
        });
        let names = |p: &Pat, site| {
            let mut out = Vec::new();
            bind(&m, p, &s, site, &mut |n, t| {
                out.push((n.clone(), t.clone()))
            });
            out
        };
        assert_eq!(
            names(&Pat::Bind("A".into()), Site::Let),
            [("A".into(), s.clone())]
        );
        assert!(names(&Pat::Bind("A".into()), Site::Test).is_empty());
        // Only the whole pattern of a `let` is a binder whatever its name: a part tests.
        let pair = Type::Tuple(vec![s.clone(), s.clone()]);
        let mut out = Vec::new();
        let p = Pat::Tuple(vec![Pat::Bind("A".into()), Pat::Bind("x".into())]);
        bind(&m, &p, &pair, Site::Let, &mut |n, _| out.push(n.clone()));
        assert_eq!(out, ["x"]);
    }
}
