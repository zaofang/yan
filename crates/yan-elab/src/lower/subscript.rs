//! Subscripts (4.4, R457): `x[k]` on a type with `impl Index[K]` is the inlined body of its `sub at`.
//!
//! A read in an expression becomes the select expression of the yielded places. An assignment
//! target, an augmented assignment or an `&` argument repeats the statement at each `yield`, so the
//! code after the `yield` runs when that statement ends.

use super::*;
use j::{ExprKind as E, StmtKind as K};

const ZERO: u8 = 1;
const ONE: u8 = 2;
const MANY: u8 = 4;

/// E422: the body of `at` must yield exactly once on every path, reported at its name.
pub(crate) fn check_yields(at: &j::FuncDef, cx: &mut Cx) {
    let Some(body) = &at.body else { return };
    if yields(&body.stmts) != ONE {
        cx.err(
            "E422",
            at.name_span,
            &at.name,
            yan_diag::message("E422", &[]),
        );
    }
}

fn add(a: u8, b: u8) -> u8 {
    let mut out = 0;
    for x in [ZERO, ONE, MANY] {
        for y in [ZERO, ONE, MANY] {
            if a & x != 0 && b & y != 0 {
                out |= match (x, y) {
                    (ZERO, n) | (n, ZERO) => n,
                    _ => MANY,
                };
            }
        }
    }
    out
}

fn yields(stmts: &[j::Stmt]) -> u8 {
    stmts.iter().fold(ZERO, |acc, s| add(acc, yields_of(s)))
}

fn yields_of(s: &j::Stmt) -> u8 {
    match &s.kind {
        K::Yield(_) => ONE,
        K::If { arms, els } => {
            let mut m = els.as_ref().map_or(ZERO, |b| yields(&b.stmts));
            for (_, b) in arms {
                m |= yields(&b.stmts);
            }
            m
        }
        K::Match { cases, .. } => cases.iter().fold(0, |m, c| m | yields(&c.body.stmts)),
        K::While { body, .. } | K::For { body, .. } => {
            if yields(body) == ZERO {
                ZERO
            } else {
                ZERO | MANY
            }
        }
        _ => ZERO,
    }
}

fn replace_first(e: &mut j::Expr, want: &mut dyn FnMut(&j::Expr) -> bool, with: &j::Expr) -> bool {
    if want(e) {
        *e = with.clone();
        return true;
    }
    let mut done = false;
    j::children_mut(e, &mut |c| {
        if !done {
            done = replace_first(c, &mut *want, with);
        }
    });
    done
}

/// Each free name of `e` that `map` keys replaced by its value; a name a comprehension, closure
/// or fallback binds is not free under it.
pub(super) fn subst(e: &mut j::Expr, map: &HashMap<String, j::Expr>) {
    if let E::Name(n) = &e.kind
        && let Some(by) = map.get(n)
    {
        *e = by.clone();
        return;
    }
    j::children_scoped_mut(e, &mut |c, bound| {
        if bound.iter().any(|b| map.contains_key(b)) {
            let mut inner = map.clone();
            bound.iter().for_each(|b| _ = inner.remove(b));
            subst(c, &inner);
        } else {
            subst(c, map);
        }
    });
}

fn exprs_mut(s: &mut j::Stmt) -> Vec<&mut j::Expr> {
    match &mut s.kind {
        K::Expr(e) | K::Become(e) | K::Fail(e) | K::Assert(e) | K::Yield(e) => vec![e],
        K::Return(e) => e.iter_mut().collect(),
        K::Assign { target, value, .. } | K::AugAssign { target, value, .. } => vec![target, value],
        K::Bind { value, .. } => vec![value],
        K::Ghost { value, .. } => vec![value],
        K::If { arms, .. } => arms.iter_mut().map(|(c, _)| c).collect(),
        K::While { cond, .. } | K::StageIf { cond, .. } => vec![cond],
        K::For { iter, .. } | K::StageFor { iter, .. } => vec![iter],
        K::Match { scrutinee, cases } => std::iter::once(scrutinee)
            .chain(cases.iter_mut().filter_map(|c| c.guard.as_mut()))
            .collect(),
        K::With { kind, .. } => match kind {
            j::WithKind::Bind(_, e)
            | j::WithKind::Deadline(e)
            | j::WithKind::Timeout(e)
            | j::WithKind::Shield(e)
            | j::WithKind::Supervisor(e) => vec![e],
        },
        _ => Vec::new(),
    }
}

fn blocks_mut(s: &mut j::Stmt) -> Vec<&mut Vec<j::Stmt>> {
    match &mut s.kind {
        K::If { arms, els } => arms
            .iter_mut()
            .map(|(_, b)| &mut b.stmts)
            .chain(els.iter_mut().map(|b| &mut b.stmts))
            .collect(),
        K::Match { cases, .. } => cases.iter_mut().map(|c| &mut c.body_mut().stmts).collect(),
        K::While { body, .. }
        | K::For { body, .. }
        | K::StageFor { body, .. }
        | K::Unsafe(body) => vec![body],
        K::StageIf { then, els, .. } => std::iter::once(then).chain(els).collect(),
        K::With { body, .. } => vec![&mut body.stmts],
        _ => Vec::new(),
    }
}

/// Each name that `stmts` and their nested blocks bind, where `binders` gives a case's.
fn binds(stmts: &[j::Stmt], binders: &dyn Fn(&j::Pat) -> Vec<String>, out: &mut Vec<String>) {
    for s in stmts {
        match &s.kind {
            K::Bind { target, .. } | K::StageFor { target, .. } => out.push(target.clone()),
            K::Assign { target, .. } => targets(target, out),
            K::Ghost { name, .. } => out.push(name.clone()),
            K::For { target, .. } => out.extend(target.iter().cloned()),
            K::Match { cases, .. } => out.extend(cases.iter().flat_map(|c| binders(&c.pat))),
            _ => {}
        }
        let mut s = s.clone();
        for b in blocks_mut(&mut s) {
            binds(b, binders, out);
        }
    }
}

/// The names an assignment to `e` gives a value.
fn targets(e: &j::Expr, out: &mut Vec<String>) {
    match &e.kind {
        E::Name(n) => out.push(n.clone()),
        E::Tuple(es) => es.iter().for_each(|e| targets(e, out)),
        _ => {}
    }
}

fn rename(stmts: &mut [j::Stmt], map: &HashMap<String, j::Expr>) {
    let new = |n: &mut String| {
        if let Some(E::Name(to)) = map.get(n).map(|e| &e.kind) {
            n.clone_from(to);
        }
    };
    for s in stmts {
        match &mut s.kind {
            K::Bind { target, .. } | K::StageFor { target, .. } => new(target),
            K::Ghost { name, .. } => new(name),
            K::For { target, .. } => target.iter_mut().for_each(new),
            K::Match { cases, .. } => cases.iter_mut().for_each(|c| rename_pat(&mut c.pat, &new)),
            _ => {}
        }
        exprs_mut(s).into_iter().for_each(|e| subst(e, map));
        blocks_mut(s).into_iter().for_each(|b| rename(b, map));
    }
}

fn rename_pat(p: &mut j::Pat, new: &dyn Fn(&mut String)) {
    match p {
        j::Pat::Tuple(ps) => ps.iter_mut().for_each(|p| rename_pat(p, new)),
        j::Pat::As(p, n) => {
            new(n);
            rename_pat(p, new);
        }
        j::Pat::Path { path, args: None } if path.len() == 1 => new(&mut path[0]),
        j::Pat::Path {
            args: Some(args), ..
        } => args.iter_mut().for_each(|(_, p)| rename_pat(p, new)),
        j::Pat::Path { .. } | j::Pat::Wild | j::Pat::Lit(_) => {}
    }
}

/// Each name a closure, comprehension or fallback in `stmts` binds renamed `__subb{n}_<name>`, so
/// an argument substituted under it cannot be captured.
fn rebind_all(stmts: &mut [j::Stmt], n: u32) {
    for s in stmts {
        exprs_mut(s).into_iter().for_each(|e| rebind(e, n));
        blocks_mut(s).into_iter().for_each(|b| rebind_all(b, n));
    }
}

fn rebind(e: &mut j::Expr, n: u32) {
    let span = e.span;
    let fresh = |names: &mut [String]| -> HashMap<String, j::Expr> {
        names
            .iter_mut()
            .map(|b| {
                let to = format!("__subb{n}_{b}");
                let by = j::Expr {
                    kind: E::Name(to.clone()),
                    span,
                    paren: false,
                };
                (std::mem::replace(b, to), by)
            })
            .collect()
    };
    match &mut e.kind {
        E::Lambda(params, body) => {
            let m = fresh(params);
            subst(body, &m);
        }
        E::Comp {
            elem,
            value,
            cond,
            target,
            ..
        } => {
            let m = fresh(target);
            subst(elem, &m);
            value.iter_mut().for_each(|v| subst(v, &m));
            cond.iter_mut().for_each(|c| subst(c, &m));
        }
        E::Fallback(_, fb) => {
            if let j::Fallback::Bind(b, x) = &mut **fb {
                let m = fresh(std::slice::from_mut(b));
                subst(x, &m);
            }
        }
        _ => {}
    }
    j::children_mut(e, &mut |c| rebind(c, n));
}

/// Whether `s` holds `used` where it runs later, per item or only on failure: a closure's body,
/// a comprehension's element, value or condition, or a fallback's handler. Statements hoisted
/// before `s` for such a use would run at the wrong time, or read the wrong names.
fn deferred(s: &j::Stmt, used: &j::Expr) -> bool {
    let has = |x: &j::Expr| {
        let mut hit = false;
        walk(x, &mut |y| hit |= y == used);
        hit
    };
    let mut hit = false;
    for e in stmt_exprs(s) {
        walk(e, &mut |x| {
            hit |= match &x.kind {
                E::Lambda(_, b) => has(b),
                E::Comp {
                    elem, value, cond, ..
                } => {
                    has(elem)
                        || value.as_deref().is_some_and(has)
                        || cond.as_deref().is_some_and(has)
                }
                E::Fallback(_, fb) => match &**fb {
                    j::Fallback::Value(x) | j::Fallback::Fail(x) | j::Fallback::Bind(_, x) => {
                        has(x)
                    }
                    j::Fallback::Return(xs) => xs.iter().any(has),
                    _ => false,
                },
                _ => false,
            }
        });
    }
    hit
}

/// Whether a closure, comprehension or fallback handler around `used` in `s` binds one of `names`.
fn bound_at(s: &j::Stmt, used: &j::Expr, names: &[String]) -> bool {
    let mut hit = false;
    for e in stmt_exprs(s) {
        super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
            hit |= x == used && names.iter().any(|n| bound.contains(&n.as_str()));
        });
    }
    hit
}

/// Every name read in `e` that no closure, comprehension or fallback handler inside `e` binds.
fn names_in(e: &j::Expr, out: &mut Vec<String>) {
    super::subexprs::walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
        if let E::Name(n) = &x.kind
            && !bound.contains(&n.as_str())
        {
            out.push(n.clone());
        }
    });
}

/// Every name read in `stmts` and their nested blocks.
fn names_in_stmts(stmts: &[j::Stmt], out: &mut Vec<String>) {
    for s in stmts {
        let mut s = s.clone();
        exprs_mut(&mut s).into_iter().for_each(|e| names_in(e, out));
        for b in blocks_mut(&mut s) {
            names_in_stmts(b, out);
        }
    }
}

/// Each `yield p` replaced by the statements `k(p)`.
fn weave(stmts: Vec<j::Stmt>, k: &mut dyn FnMut(j::Expr) -> Vec<j::Stmt>) -> Vec<j::Stmt> {
    let mut out = Vec::new();
    for mut s in stmts {
        if let K::Yield(p) = s.kind {
            out.extend(k(p));
            continue;
        }
        for b in blocks_mut(&mut s) {
            *b = weave(mem::take(b), k);
        }
        out.push(s);
    }
    out
}

/// The place of each expression in `stmts` and their nested blocks that can be a subscript's use.
fn uses_in(stmts: &[j::Stmt], out: &mut HashSet<Span>) {
    for s in stmts {
        let mut s = s.clone();
        for e in exprs_mut(&mut s) {
            walk(e, &mut |x| {
                if matches!(x.kind, E::Index(..) | E::Call(..)) {
                    out.insert(x.span);
                }
            });
        }
        blocks_mut(&mut s).into_iter().for_each(|b| uses_in(b, out));
    }
}

fn root(e: &j::Expr) -> Option<&str> {
    match &e.kind {
        E::Name(n) => Some(n),
        E::Attr(b, ..) | E::Index(b, _) => root(b),
        _ => None,
    }
}

fn yielded(stmts: &[j::Stmt], out: &mut Vec<j::Expr>) {
    for s in stmts {
        if let K::Yield(e) = &s.kind {
            out.push(e.clone());
        }
        for b in blocks_mut(&mut s.clone()) {
            yielded(b, out);
        }
    }
}

fn is_place(e: &j::Expr) -> bool {
    match &e.kind {
        E::Name(_) => true,
        E::Attr(b, ..) | E::Index(b, _) => is_place(b),
        _ => false,
    }
}

/// The body as one expression when it only selects among yields.
fn select(stmts: &[j::Stmt]) -> Option<j::Expr> {
    match stmts {
        [
            j::Stmt {
                kind: K::Yield(e), ..
            },
        ] => Some(e.clone()),
        [
            j::Stmt {
                kind:
                    K::If {
                        arms,
                        els: Some(els),
                    },
                ..
            },
        ] => {
            let mut acc = select(&els.stmts)?;
            for (c, b) in arms.iter().rev() {
                let then = select(&b.stmts)?;
                acc = j::Expr {
                    span: then.span,
                    paren: false,
                    kind: E::Cond {
                        then: Box::new(then),
                        cond: Box::new(c.clone()),
                        els: Box::new(acc),
                    },
                };
            }
            Some(acc)
        }
        _ => None,
    }
}

/// A subscript whose body stands in place of a use.
pub(super) struct Inlined {
    /// It, after each subscript whose body holds the use of the next, by name and place.
    chain: Vec<(String, Span)>,
    /// Where its body has an expression that can be a subscript's use.
    uses: HashSet<Span>,
}

/// A subscript use: the definition, its `self` operand and its remaining arguments.
struct Use {
    def: j::FuncDef,
    base: j::Expr,
    args: Vec<j::Arg>,
}

impl Lower<'_, '_, '_> {
    /// `x[k]` on a type with `impl Index[K]` (R457), or `x.name(args)` naming a free `sub` (R1006).
    fn sub_use(&self, e: &j::Expr) -> Option<Use> {
        match &e.kind {
            E::Index(b, k) => {
                let t = self.ty_of_local(b)?;
                let def = self.g.subs.get(&t.to_string())?.clone();
                Some(Use {
                    def,
                    base: (**b).clone(),
                    args: vec![j::Arg {
                        name: None,
                        kind: j::ArgKind::Expr((**k).clone()),
                        span: k.span,
                    }],
                })
            }
            E::Call(f, args) => {
                let E::Attr(b, name, _) = &f.kind else {
                    return None;
                };
                let def = self.g.free_subs.get(name)?.clone();
                Some(Use {
                    def,
                    base: (**b).clone(),
                    args: args.clone(),
                })
            }
            _ => None,
        }
    }

    /// The first subscript use on the spine of an assignment target.
    fn spine_use(&self, e: &j::Expr) -> Option<j::Expr> {
        match &e.kind {
            E::Index(b, _) => self
                .sub_use(e)
                .map(|_| e.clone())
                .or_else(|| self.spine_use(b)),
            E::Attr(b, ..) => self.spine_use(b),
            E::Call(..) => self.sub_use(e).map(|_| e.clone()),
            _ => None,
        }
    }

    /// `s` with its first subscript use inlined, or `None` when it has none.
    pub(super) fn inline_sub(&mut self, s: &j::Stmt) -> Option<R<(Vec<j::Stmt>, Inlined)>> {
        if self.g.subs.is_empty() && self.g.free_subs.is_empty() {
            return None;
        }
        let mut s2 = s.clone();
        let mut site = None;
        if let K::Assign { target, .. } | K::AugAssign { target, .. } = &s2.kind {
            site = self.spine_use(target).map(|u| (true, u));
        }
        if site.is_none() {
            for e in stmt_exprs(s) {
                walk(e, &mut |x| {
                    if site.is_some() {
                        return;
                    }
                    if let E::Call(_, args) = &x.kind {
                        for a in args {
                            if let j::ArgKind::Ref(r) = &a.kind
                                && let Some(u) = self.spine_use(r)
                            {
                                site = Some((true, u));
                                break;
                            }
                        }
                    }
                });
            }
        }
        if site.is_none() {
            for e in stmt_exprs(s) {
                walk(e, &mut |x| {
                    if site.is_none() && self.sub_use(x).is_some() {
                        site = Some((false, x.clone()));
                    }
                });
            }
        }
        let (write, used) = site?;
        let at = self.sub_use(&used).expect("a subscript use").def;
        let sub = self.inlined_at(&at, &used);
        let (last, before) = sub.chain.split_last().expect("holds `at`");
        if before.contains(last) {
            // Its body holds a use of it, so there is no end to what the use stands for (R1635).
            let (item, msg) = (
                self.item.clone(),
                yan_diag::message("E431", &[("name", &at.name)]),
            );
            if !(self.cx.diags.iter()).any(|d| d.code == "E431" && d.span == at.name_span) {
                self.cx.err("E431", at.name_span, &item, msg);
            }
            // What the statement gives a value has one, of no known type, so no later read of it
            // is an error too.
            let mut names = Vec::new();
            binds(std::slice::from_ref(s), &|_| Vec::new(), &mut names);
            for n in names {
                if !self.locals.contains_key(&n) {
                    self.declare(&n, Ty::Err);
                }
            }
            return Some(Ok((Vec::new(), sub)));
        }
        Some(self.inline(&mut s2, write, &used).map(|out| (out, sub)))
    }

    /// `at` at its use `used`, which the body of a subscript around it holds or the code that the
    /// function has as written.
    fn inlined_at(&self, at: &j::FuncDef, used: &j::Expr) -> Inlined {
        let mut chain = (self.inlined.iter().rev())
            .find(|i| i.uses.contains(&used.span))
            .map_or_else(Vec::new, |i| i.chain.clone());
        chain.push((at.name.clone(), at.name_span));
        let mut uses = HashSet::new();
        if let Some(b) = &at.body {
            uses_in(&b.stmts, &mut uses);
        }
        Inlined { chain, uses }
    }

    /// Whether `e` is a place, where a use of a subscript is the one it yields.
    fn is_sub_place(&self, e: &j::Expr) -> bool {
        match &e.kind {
            E::Name(_) => true,
            E::Attr(b, ..) | E::Index(b, _) => self.is_sub_place(b),
            E::Call(..) => self.sub_use(e).is_some_and(|u| self.is_sub_place(&u.base)),
            _ => false,
        }
    }

    fn inline(&mut self, s: &mut j::Stmt, write: bool, used: &j::Expr) -> R<Vec<j::Stmt>> {
        let Use {
            def: at,
            base,
            args,
        } = self.sub_use(used).expect("a subscript use");
        if let E::Index(b, _) = &used.kind
            && let Some(t) = self.ty_of_local(b)
            && self.g.deprecated.contains(&format!("{t}.at"))
        {
            let (item, name) = (self.item.clone(), format!("{t}.at"));
            let msg = yan_diag::message("W815", &[("name", &name)]);
            self.cx.warn("W815", used.span, &item, msg);
        }
        let n = self.g.sub_n.get() + 1;
        self.g.sub_n.set(n);
        let Some(body) = &at.body else {
            return unsupported(yan_diag::message("E017.subscript_without_body", &[]));
        };
        let params: Vec<(&str, bool)> = at
            .params
            .iter()
            .filter_map(|p| match p {
                j::Param::Value { name, conv, .. } => {
                    Some((name.as_str(), matches!(conv, Some(j::Conv::Var))))
                }
                _ => None,
            })
            .collect();
        let Some((&(selfp, _), keyps)) = params.split_first() else {
            return unsupported(yan_diag::message("E017.subscript_without_self", &[]));
        };
        // Positional arguments fill the parameters after `self` in order; keywords name one.
        let mut slots: Vec<Option<(&j::Expr, bool)>> = vec![None; keyps.len()];
        let mut next = 0;
        let mut bad = false;
        for a in &args {
            let (x, by_ref) = match &a.kind {
                j::ArgKind::Expr(x) => (x, false),
                j::ArgKind::Ref(x) => (x, true),
                _ => return unsupported(yan_diag::message("E017.become_argument_subscript", &[])),
            };
            let i = match &a.name {
                Some(n) => keyps.iter().position(|(k, _)| k == n),
                None => {
                    next += 1;
                    (next <= keyps.len()).then(|| next - 1)
                }
            };
            match i {
                Some(i) if slots[i].is_none() => slots[i] = Some((x, by_ref)),
                _ => bad = true,
            }
        }
        if bad || slots.iter().any(Option::is_none) {
            self.err(
                "E202",
                used.span,
                yan_diag::message(
                    "E202.expected_arguments_2",
                    &[("keyps", &keyps.len().to_string())],
                ),
            );
            return Ok(Vec::new());
        }
        let mut keys = Vec::new();
        for ((name, inout), slot) in keyps.iter().zip(slots) {
            let (x, by_ref) = slot.expect("checked above");
            match (inout, by_ref) {
                (true, false) => {
                    self.err("E404", x.span, yan_diag::message("E404", &[("name", name)]))
                }
                (false, true) => {
                    self.err("E405", x.span, yan_diag::message("E405", &[("name", name)]))
                }
                _ if by_ref && !is_place(x) => {
                    self.err("E405", x.span, yan_diag::message("E405.place", &[]))
                }
                _ => {}
            }
            keys.push((x, by_ref));
        }
        if self
            .cx
            .diags
            .iter()
            .any(|d| d.code == "E404" || d.code == "E405")
        {
            return Ok(Vec::new());
        }

        let mut out = Vec::new();
        let mut map = HashMap::from([(selfp.to_string(), base)]);
        for ((keyp, _), (key, by_ref)) in keyps.iter().zip(keys) {
            let key = if by_ref || matches!(key.kind, E::Name(_) | E::Lit(_)) {
                key.clone()
            } else {
                let name = format!("__sub{n}_{keyp}");
                out.push(j::Stmt {
                    kind: K::Bind {
                        mutable: false,
                        target: name.clone(),
                        target_span: key.span,
                        ty: None,
                        value: key.clone(),
                    },
                    span: s.span,
                });
                j::Expr {
                    kind: E::Name(name),
                    span: key.span,
                    paren: false,
                }
            };
            map.insert(keyp.to_string(), key);
        }
        let mut locals = Vec::new();
        let tests = self.pattern_tests();
        binds(
            &body.stmts,
            &|p| super::narrow::untyped_binders(p, &tests),
            &mut locals,
        );
        locals.retain(|l| l != selfp && !keyps.iter().any(|(k, _)| k == l));
        // A binder around the use must not take a name the inlined code reads: the receiver's
        // (its type chose the subscript, and the subscript's `self` type constrains it) or a
        // definition-scope name the body reads. Parameters and body locals are renamed.
        let mut free = Vec::new();
        names_in_stmts(&body.stmts, &mut free);
        free.retain(|x| x != selfp && !keyps.iter().any(|(k, _)| k == x) && !locals.contains(x));
        names_in(&map[selfp], &mut free);
        if bound_at(s, used, &free) {
            return unsupported(yan_diag::message("E017.subscript_name_bound", &[]));
        }
        for l in locals {
            let name = format!("__sub{n}_{l}");
            map.insert(
                l,
                j::Expr {
                    kind: E::Name(name),
                    span: used.span,
                    paren: false,
                },
            );
        }
        if write {
            let mut ys = Vec::new();
            yielded(&body.stmts, &mut ys);
            let mut failed = false;
            for y in ys.iter().filter(|y| is_place(y) && root(y) != Some(selfp)) {
                failed = true;
                self.cx.err(
                    "E423",
                    y.span,
                    &self.item.clone(),
                    yan_diag::message("E423.yielded_place_reachable", &[]),
                );
            }
            if failed {
                return Ok(out);
            }
        }
        let mut stmts = body.stmts.clone();
        rebind_all(&mut stmts, n);
        rename(&mut stmts, &map);

        let split = if write {
            0
        } else {
            stmts.iter().take_while(|x| yields_of(x) == ZERO).count()
        };
        let read = if write { None } else { select(&stmts[split..]) };
        if (write || read.is_none() || split > 0 || !out.is_empty()) && deferred(s, used) {
            return unsupported(yan_diag::message("E017.subscript_deferred", &[]));
        }
        if let Some(sel) = read {
            out.extend(stmts.drain(..split));
            for e in exprs_mut(s) {
                if replace_first(e, &mut |x| x == used, &sel) {
                    break;
                }
            }
            out.push(s.clone());
            return Ok(out);
        }
        if matches!(s.kind, K::Bind { .. }) && !stmts.iter().any(|x| matches!(x.kind, K::Yield(_)))
        {
            return unsupported(yan_diag::message("E017.subscript_yielding_branch", &[]));
        }
        let proto = s.clone();
        let item = self.item.clone();
        out.extend(weave(stmts, &mut |p| {
            if !self.is_sub_place(&p) {
                self.cx
                    .err("E423", p.span, &item, yan_diag::message("E423", &[]));
                return Vec::new();
            }
            let mut copy = proto.clone();
            for e in exprs_mut(&mut copy) {
                if replace_first(e, &mut |x| x == used, &p) {
                    break;
                }
            }
            vec![copy]
        }));
        Ok(out)
    }
}
