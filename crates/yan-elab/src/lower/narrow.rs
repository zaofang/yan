use super::str_index::{found, sentinel};
use super::subexprs::walk_scoped;
use super::*;
use crate::bounds::pat_names;

impl Lower<'_, '_, '_> {
    /// A condition: a `bool`, or under the lenient reader a value tested by its type (N15).
    pub(super) fn cond(&mut self, e: &j::Expr) -> R<Atom> {
        let (a, t) = self.atom(e, Some(&Ty::Bool))?;
        let index = matches!(t, Ty::Coll("StrIndex", _));
        if matches!(t, Ty::Bool | Ty::Err | Ty::Never) || self.cx.strict {
            self.expect(&t, &Ty::Bool, e.span);
            if index {
                self.str_index_note();
            }
            return Ok(a);
        }
        if matches!(t, Ty::List(_)) {
            self.sites.insert(e.span, Site::List);
        }
        let Some((test, how)) = self.truth(a, &t, e.span)? else {
            self.expect(&t, &Ty::Bool, e.span);
            if index {
                self.str_index_note();
            }
            return Ok(Atom::Lit(Literal::Bool(false), e.span));
        };
        let item = self.item.clone();
        self.cx.note(
            "N15",
            e.span,
            &item,
            yan_diag::message("N15", &[("t", &self.ty_text(&t).to_string()), ("how", how)]),
        );
        Ok(test)
    }

    /// The truth test of `a: t` that N15 writes out, and how it is spelled.
    pub(super) fn truth(&mut self, a: Atom, t: &Ty, at: Span) -> R<Option<(Atom, &'static str)>> {
        let zero = |s: &str| {
            Atom::Lit(
                if s.starts_with('f') {
                    Literal::Float("0.0".into())
                } else {
                    Literal::Int("0".into())
                },
                at,
            )
        };
        let (r, how) = match t {
            Ty::Int | Ty::Float | Ty::Fixed(_) => {
                let s = t.scalar().expect("a scalar");
                let c = call(
                    &format!("ne_{s}"),
                    vec![],
                    vec![let_arg(a), let_arg(zero(s))],
                    at,
                );
                (Rhs::Call(c), "`n != 0`")
            }
            Ty::BigInt => {
                let z = call("std.prelude.bigint", vec![], vec![let_arg(zero("i64"))], at);
                let z = self.tmp(&Ty::BigInt, Rhs::Call(z), at);
                let c = call("ne_bigint", vec![], vec![let_arg(a), let_arg(z)], at);
                (Rhs::Call(c), "`n != 0`")
            }
            Ty::Str => {
                let empty = Atom::Lit(Literal::Str(String::new()), at);
                let c = call(
                    "std.cmp.ne",
                    vec![t.targ()],
                    vec![let_arg(a), let_arg(empty)],
                    at,
                );
                (Rhs::Call(c), "`s != \"\"`")
            }
            // A byte position, not a count or an `int` (RFC 0175 D7): no truth test.
            Ty::Coll("StrIndex", _) => return Ok(None),
            Ty::List(_) | Ty::Set(_) | Ty::Dict(..) | Ty::Coll(..) => {
                let targs = match t {
                    Ty::List(e) | Ty::Set(e) => vec![e.targ()],
                    Ty::Dict(k, v) => vec![k.targ(), v.targ()],
                    _ => coll_targs(t),
                };
                let path = format!("std.{}.len", t.module().expect("a collection"));
                let n = self.tmp(
                    &Ty::Int,
                    Rhs::Call(call(&path, targs, vec![let_arg(a)], at)),
                    at,
                );
                let c = call("gt_i64", vec![], vec![let_arg(n), let_arg(zero("i64"))], at);
                (Rhs::Call(c), "`len(xs) > 0`")
            }
            // A nested optional has no single truth test (R795).
            Ty::Option(inner) if !matches!(**inner, Ty::Option(_)) => {
                let (v, _) = self.is_some(a, at)?;
                return Ok(Some((v, "`x is not None`")));
            }
            _ => return Ok(None),
        };
        Ok(Some((self.tmp(&Ty::Bool, r, at), how)))
    }

    /// Whether the optional `a` holds a value.
    pub(super) fn is_some(&mut self, a: Atom, at: Span) -> R<(Atom, Ty)> {
        self.join(at, |l, k| {
            let arm = |l: &mut Self, b: bool| {
                l.block_with(|l| {
                    l.jump(k, Atom::Lit(Literal::Bool(b), at), at);
                    Ok(())
                })
            };
            let some = y::Pat::Ctor {
                path: vec!["Some".into()],
                fields: Some((vec![("value".into(), y::Pat::Wild)], false)),
            };
            let arms = vec![
                (some, arm(l, true)?),
                (y::Pat::Bind("None".into()), arm(l, false)?),
            ];
            Ok((
                y::Stmt {
                    kind: StmtKind::Match { scrutinee: a, arms },
                    span: at,
                },
                Ty::Bool,
            ))
        })
    }

    /// The local an optional `n` is narrowed to here.
    pub(super) fn narrowed(&self, n: &str) -> Option<&str> {
        self.narrow
            .iter()
            .rev()
            .find(|m| m.0 == n && m.3 == self.binding(n))
            .map(|m| m.1.as_str())
    }

    /// The binding the name `n` reads here.
    pub(super) fn binding(&self, n: &str) -> Option<u32> {
        self.locals.get(n).map(|l| l.id)
    }

    /// The optional locals that `cond` being `holds` proves present, with their value types:
    /// `x is not None` when it holds, `x is None` when it does not, through `and` and `or`.
    pub(super) fn narrowings(&self, cond: &j::Expr, holds: bool) -> Vec<(String, Ty)> {
        use j::ExprKind as K;
        match &cond.kind {
            K::Compare(op @ ("is" | "is not"), x, none)
                if matches!(none.kind, K::Lit(j::Lit::None)) && (*op == "is not") == holds =>
            {
                match &x.kind {
                    K::Name(n) if self.narrowed(n).is_none() => match self.locals.get(n) {
                        Some(Local {
                            ty: Ty::Option(inner),
                            ..
                        }) => vec![(n.clone(), (**inner).clone())],
                        _ => Vec::new(),
                    },
                    _ => Vec::new(),
                }
            }
            // `i >= 0` of a `find` is `i is not None` (N62).
            K::Compare(op, x, b)
                if !self.cx.strict
                    && sentinel(op, b) == Some(holds)
                    && let K::Name(n) = &x.kind
                    && self.narrowed(n).is_none()
                    && let Some(Local { ty, .. }) = self.locals.get(n)
                    && found(ty) =>
            {
                let Ty::Option(inner) = ty else {
                    unreachable!("`found` is an option")
                };
                vec![(n.clone(), (**inner).clone())]
            }
            K::Not(x) => self.narrowings(x, !holds),
            K::Binary("and", a, b) if holds => {
                let mut v = self.narrowings(a, true);
                v.extend(self.narrowings(b, true));
                v
            }
            K::Binary("or", a, b) if !holds => {
                let mut v = self.narrowings(a, false);
                v.extend(self.narrowings(b, false));
                v
            }
            _ => Vec::new(),
        }
    }

    /// Ends the narrowing of each name a loop may rebind, before its condition and body are
    /// lowered: a later iteration reads the name again, so a test proved before the loop does
    /// not hold for it. `target` is a `for` loop's own, a new binding in its body (R962).
    pub(super) fn unnarrow_loop(
        &mut self,
        label: Option<&str>,
        cond: Option<&j::Expr>,
        target: &[String],
        body: &[j::Stmt],
    ) {
        let mut out = HashSet::new();
        let shadow = target.iter().cloned().collect();
        let scan = Scan {
            tests: self.pattern_tests(),
            binders: self.loop_case_binders(target, cond, body),
        };
        let none = HashSet::new();
        let mut frames = vec![Frame::new(label, &none)];
        if let Some(c) = cond {
            rebound_in(std::slice::from_ref(c), &shadow, &mut out);
            for b in blocks::fallback_blocks(c) {
                scan.rebound(b, &shadow, &mut frames, &none, &mut out);
            }
        }
        let (_, end) = scan.rebound(body, &shadow, &mut frames, &none, &mut out);
        out.extend(end.into_iter().flatten());
        // A write ends the narrowing of the binding the name has here, not a hidden outer one.
        let gone: Vec<_> = out.into_iter().map(|n| (self.binding(&n), n)).collect();
        self.narrow
            .retain(|m| !gone.iter().any(|(b, n)| *n == m.0 && *b == m.3));
    }

    /// The names a bare name in a `case` pattern tests for rather than binds.
    pub(super) fn variant_names(&self) -> HashSet<String> {
        std::iter::once("None".to_owned())
            .chain(self.g.sums.values().flatten().map(|(v, _)| v.clone()))
            .collect()
    }

    /// The names a bare name in a `case` pattern may test for at some type rather than bind,
    /// as `pat` reads it: `None`, a variant, or a record with no fields.
    pub(super) fn pattern_tests(&self) -> HashSet<String> {
        let mut out = self.variant_names();
        out.extend(
            (self.g.records.iter())
                .filter(|(_, fs)| fs.is_empty())
                .map(|(r, _)| r.clone()),
        );
        out
    }

    /// The names each `case` of a `match` in a loop binds in its arm, by the pattern and the
    /// type it meets, as `match_` lowers it (`case_binders`), for a `match` on a name the loop
    /// does not bind anew: that name has the type of its binding here, or within the loop that
    /// type narrowed, so a name is taken as bound only when the pattern binds it at each of these
    /// types it can match. A case missing here is read by `Scan::tests` (#3491).
    fn loop_case_binders(
        &mut self,
        target: &[String],
        cond: Option<&j::Expr>,
        body: &[j::Stmt],
    ) -> HashMap<*const j::Case, Vec<String>> {
        let mut fresh: HashSet<String> = target.iter().cloned().collect();
        let mut found = Vec::new();
        if let Some(c) = cond {
            bound_in(c, &mut fresh);
            for b in blocks::fallback_blocks(c) {
                loop_matches(b, &mut fresh, &mut found);
            }
        }
        loop_matches(body, &mut fresh, &mut found);
        let mut out = HashMap::new();
        for (x, cases) in found {
            if fresh.contains(x) {
                continue;
            }
            let Some(local) = self.locals.get(x) else {
                continue;
            };
            let mut tys = vec![local.ty.clone()];
            while let Some(Ty::Option(t)) = tys.last() {
                tys.push((**t).clone());
            }
            if tys.contains(&Ty::Err) {
                continue;
            }
            for c in cases {
                let mut names: Option<Vec<String>> = None;
                for t in &tys {
                    if let Some(b) = self.case_binders(&c.pat, t, c.span) {
                        names = Some(match names {
                            None => b,
                            Some(n) => n.into_iter().filter(|n| b.contains(n)).collect(),
                        });
                    }
                }
                if let Some(n) = names {
                    out.insert(std::ptr::from_ref(c), n);
                }
            }
        }
        out
    }

    /// From here to the end of the block, `x` names its unwrapped value.
    pub(super) fn narrow_to(&mut self, x: &str, inner: Ty, at: Span) {
        let o = self.fresh("n");
        let (v, _) = self
            .join(at, |l, k| {
                let some = y::Pat::Ctor {
                    path: vec!["Some".into()],
                    fields: Some((vec![("value".into(), y::Pat::Bind(o.clone()))], false)),
                };
                let some_b = l.block_with(|l| {
                    l.declare(&o, inner.clone());
                    l.jump(k, Atom::Name(o.clone(), at), at);
                    Ok(())
                })?;
                let none_b = y::Block {
                    stmts: vec![y::Stmt {
                        kind: StmtKind::Unreachable,
                        span: at,
                    }],
                };
                Ok((
                    y::Stmt {
                        kind: StmtKind::Match {
                            scrutinee: Atom::Name(x.to_owned(), at),
                            arms: vec![(some, some_b), (y::Pat::Bind("None".into()), none_b)],
                        },
                        span: at,
                    },
                    inner.clone(),
                ))
            })
            .expect("lowering a narrowing cannot fail");
        let Atom::Name(v, _) = v else {
            unreachable!("a join value is a name")
        };
        let depth = self.scopes.len();
        self.narrow.push((x.to_owned(), v, depth, self.binding(x)));
    }

    /// Bind a `for` target, one name or a tuple of names, to `cur` of type `ty`.
    pub(super) fn bind_target(
        &mut self,
        target: &[String],
        ty: &Ty,
        cur: Rhs,
        at: Span,
        span: Span,
    ) {
        // A binder that views an element is labelled where the source writes it (#4134).
        let written = self.target_spans(target, span);
        match (target, ty) {
            ([n], _) => {
                let m = self.mutable.contains(n);
                self.bind(n, m, ty, cur, at, span);
                if let Some(w) = written[0] {
                    self.relabel_element_view(n, w);
                }
            }
            (ns, Ty::Tuple(ts)) if ns.len() == ts.len() => {
                let e = self.tmp(ty, cur, at);
                let Atom::Name(e, _) = e else {
                    unreachable!("a projection is bound")
                };
                let view = self.element_view(&e).is_some();
                for (k, (n, t)) in ns.iter().zip(ts).enumerate() {
                    let p = Rhs::Proj(Place {
                        root: e.clone(),
                        root_span: at,
                        projs: vec![Proj::Field(format!("_{k}"), at)],
                    });
                    let m = self.mutable.contains(n);
                    self.bind(n, m, t, p, at, at);
                    if view && !t.is_copy() {
                        self.mark_element_view(n, written[k].unwrap_or(at));
                    }
                }
            }
            _ => {
                self.err(
                    "E201",
                    at,
                    yan_diag::message(
                        "E201.unpack_into_names",
                        &[
                            ("ty", &self.ty_text(ty).to_string()),
                            ("target", &target.len().to_string()),
                        ],
                    ),
                );
            }
        }
    }
}

/// The scan of a loop for the names it may rebind before its next iteration.
struct Scan {
    /// The names a bare pattern name may test for rather than bind, where its type is not
    /// known.
    tests: HashSet<String>,
    /// The names a `case` binds, where the type its pattern meets is known.
    binders: HashMap<*const j::Case, Vec<String>>,
}

/// A loop the scan is in: the scanned loop first, then each loop within it around the
/// statement scanned.
struct Frame<'s> {
    label: Option<&'s str>,
    /// The writes on a path to the loop's `break`; `None` when none reaches one.
    brk: Option<HashSet<String>>,
    /// The writes on a path to the loop's next iteration, its entry's among them.
    head: HashSet<String>,
}

impl<'s> Frame<'s> {
    fn new(label: Option<&'s str>, entry: &HashSet<String>) -> Self {
        Frame {
            label,
            brk: None,
            head: entry.clone(),
        }
    }
}

/// Records the writes `reach` on a jump to the loop labelled `label`, the innermost for `None`:
/// to the scanned loop's next iteration they go to `out`; a jump to a loop around the scanned
/// one leaves it, and its writes reach the scanned loop only through that loop's own scan.
fn jump(
    frames: &mut [Frame],
    label: Option<&str>,
    cont: bool,
    reach: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    let at = match label {
        None => Some(frames.len() - 1),
        Some(l) => frames.iter().rposition(|f| f.label == Some(l)),
    };
    match (at, cont) {
        (None, _) | (Some(0), false) => {}
        (Some(0), true) => out.extend(reach.iter().cloned()),
        (Some(i), true) => frames[i].head.extend(reach.iter().cloned()),
        (Some(i), false) => frames[i]
            .brk
            .get_or_insert_with(HashSet::new)
            .extend(reach.iter().cloned()),
    }
}

/// Records the inline `break` and `continue` fallbacks in `es` (`x = f() else continue`), each a
/// jump of the innermost loop.
fn jumps_in<'e>(
    es: impl IntoIterator<Item = &'e j::Expr>,
    frames: &mut [Frame],
    reach: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    for e in es {
        walk_scoped(e, &mut Vec::new(), &mut |x, _| {
            if let j::ExprKind::Fallback(_, fb) = &x.kind {
                match **fb {
                    j::Fallback::Break => jump(frames, None, false, reach, out),
                    j::Fallback::Continue => jump(frames, None, true, reach, out),
                    _ => {}
                }
            }
        });
    }
}

impl Scan {
    /// The names `stmts` rebind that may reach the scanned loop's next iteration, but for those
    /// in `shadow`, which a block around them binds anew: an assignment's target, an `&` or
    /// `become` argument. A `for` binds its target anew in its body and a `case` its pattern's
    /// names in its arm (R962), so a write to one of them is to that binding, not to the name outside the loop. A
    /// `par` block's bindings last past it. `carried` are the writes on the path to `stmts`.
    /// `frames` are the loops `stmts` are in, the scanned one first: a write followed by a
    /// `return`, or a `break` of the scanned loop, never reaches its next iteration; one followed
    /// by its `continue` does, at once, as one of an inline fallback (`x = f() else continue`)
    /// does. A loop within it carries to the statement after it the writes on a path to its
    /// `break` and, unless it is `while True`, to its next iteration.
    /// Returns the names bound anew at the end of `stmts`, and the writes on a path that reaches
    /// it, `None` when none does: an `if` whose every branch ends so does not reach its next
    /// statement.
    fn rebound<'s>(
        &self,
        stmts: &'s [j::Stmt],
        shadow: &HashSet<String>,
        frames: &mut Vec<Frame<'s>>,
        carried: &HashSet<String>,
        out: &mut HashSet<String>,
    ) -> (HashSet<String>, Option<HashSet<String>>) {
        use j::StmtKind as K;
        fn names(t: &j::Expr, f: &mut impl FnMut(&str)) {
            match &t.kind {
                j::ExprKind::Name(n) => f(n),
                j::ExprKind::Tuple(ts) => ts.iter().for_each(|t| names(t, f)),
                _ => {}
            }
        }
        let mut shadow = shadow.clone();
        let mut reach = carried.clone();
        for s in stmts {
            let mut arm_reach = Vec::new();
            if let K::Match { scrutinee, cases } = &s.kind {
                // A case's guard sees its pattern's names, bound before it (R962).
                rebound_in([scrutinee], &shadow, &mut reach);
                for c in cases {
                    if let Some(g) = &c.guard {
                        let mut sh = shadow.clone();
                        sh.extend(self.case_names(c));
                        rebound_in([g], &sh, &mut reach);
                    }
                }
            } else if let K::If { arms, .. } = &s.kind {
                // An arm runs after its own condition and the ones before it, not the later ones.
                for (c, _) in arms {
                    rebound_in([c], &shadow, &mut reach);
                    jumps_in([c], frames, &reach, out);
                    arm_reach.push(reach.clone());
                }
            } else {
                rebound_in(stmt_exprs(s), &shadow, &mut reach);
            }
            let after = match &s.kind {
                K::While {
                    label, cond, body, ..
                } => self.inner_loop(
                    label.as_deref(),
                    Some(cond),
                    &[],
                    body,
                    &shadow,
                    frames,
                    &reach,
                    out,
                ),
                K::For { target, body, .. }
                | K::Par {
                    body: j::ParBody::For { target, body, .. },
                    ..
                } => {
                    let label = match &s.kind {
                        K::For { label, .. } => label.as_deref(),
                        _ => None,
                    };
                    self.fallbacks_of(s, &shadow, frames, &reach, out);
                    self.inner_loop(label, None, target, body, &shadow, frames, &reach, out)
                }
                K::StageFor { target, body, .. } => {
                    self.fallbacks_of(s, &shadow, frames, &reach, out);
                    let target = std::slice::from_ref(target);
                    self.inner_loop(None, None, target, body, &shadow, frames, &reach, out)
                }
                _ => {
                    let own = blocks::own_blocks(s);
                    // An `if` with an `else`, a `match` or `select`, and a block that always
                    // runs (`with`, `unsafe`, a `par` block) fall through only through a block
                    // that does, as `falls_through` reads them.
                    let whole = !own.is_empty()
                        && matches!(
                            &s.kind,
                            K::If { els: Some(_), .. }
                                | K::StageIf { els: Some(_), .. }
                                | K::Match { .. }
                                | K::Select(_)
                                | K::With { .. }
                                | K::Unsafe(_)
                                | K::Par { .. }
                        );
                    let exports = matches!(
                        &s.kind,
                        K::Par {
                            body: j::ParBody::Block(_),
                            ..
                        }
                    );
                    let mut after = (!whole).then(HashSet::new);
                    let mut subs: Vec<(&[j::Stmt], &HashSet<String>)> = Vec::new();
                    if let K::If { arms, els } = &s.kind {
                        for ((c, b), r) in arms.iter().zip(&arm_reach) {
                            subs.push((&b.stmts, r));
                            subs.extend(blocks::fallback_blocks(c).into_iter().map(|f| (f, r)));
                        }
                        subs.extend(els.iter().map(|b| (b.stmts.as_slice(), &reach)));
                    } else {
                        subs.extend(blocks::sub_blocks(s).into_iter().map(|b| (b, &reach)));
                    }
                    for (b, carried) in subs {
                        let bound = self.binds(s, b);
                        let mut sh = shadow.clone();
                        sh.extend(bound);
                        let (end, r) = self.rebound(b, &sh, frames, carried, out);
                        if exports {
                            shadow = end;
                        }
                        if let Some(r) = r {
                            after.get_or_insert_with(HashSet::new).extend(r);
                        }
                    }
                    after
                }
            };
            if !matches!(&s.kind, K::While { .. } | K::If { .. }) {
                jumps_in(stmt_exprs(s), frames, &reach, out);
            }
            let Some(after) = after else {
                return (shadow, None);
            };
            reach.extend(after);
            match &s.kind {
                // An annotated assignment to a bound name assigns it (R214), so it is a write.
                K::Assign { target, .. } | K::AugAssign { target, .. } => names(target, &mut |n| {
                    if !shadow.contains(n) {
                        reach.insert(n.to_owned());
                    }
                }),
                _ => {}
            }
            match &s.kind {
                K::Return(_) | K::Fail(_) | K::Become(_) | K::Unreachable => {
                    return (shadow, None);
                }
                K::Break => jump(frames, None, false, &reach, out),
                K::Continue => jump(frames, None, true, &reach, out),
                K::BreakTo(l) => jump(frames, Some(l), false, &reach, out),
                K::ContinueTo(l) => jump(frames, Some(l), true, &reach, out),
                _ => continue,
            }
            return (shadow, None);
        }
        (shadow, Some(reach))
    }

    /// The writes a loop within the scanned one carries to the statement after it: those on a
    /// path to its `break` and, unless it is `while True`, those on a path to its next
    /// iteration, which a later iteration also carries to its `break`. `None` when no path
    /// leaves it.
    #[allow(clippy::too_many_arguments)]
    fn inner_loop<'s>(
        &self,
        label: Option<&'s str>,
        cond: Option<&'s j::Expr>,
        target: &[String],
        body: &'s [j::Stmt],
        shadow: &HashSet<String>,
        frames: &mut Vec<Frame<'s>>,
        entry: &HashSet<String>,
        out: &mut HashSet<String>,
    ) -> Option<HashSet<String>> {
        let lit = |v: bool| {
            cond.is_some_and(|c| matches!(c.kind, j::ExprKind::Lit(j::Lit::Bool(b)) if b == v))
        };
        // `while False` never runs its body.
        if lit(false) {
            return Some(entry.clone());
        }
        let mut sh = shadow.clone();
        sh.extend(target.iter().cloned());
        let mut pass = |carried: &HashSet<String>, frames: &mut Vec<Frame<'s>>| {
            frames.push(Frame::new(label, carried));
            if let Some(c) = cond {
                // A `while`'s condition is lowered inside its loop, so its inline jumps are
                // the loop's own.
                jumps_in([c], frames, carried, out);
                for b in blocks::fallback_blocks(c) {
                    self.rebound(b, shadow, frames, carried, out);
                }
            }
            let (_, end) = self.rebound(body, &sh, frames, carried, out);
            let f = frames.pop().expect("pushed");
            let mut head = f.head;
            head.extend(end.into_iter().flatten());
            (f.brk, head)
        };
        let (mut brk, mut head) = pass(entry, frames);
        if !head.is_subset(entry) {
            (brk, head) = pass(&head.clone(), frames);
        }
        match (brk, lit(true)) {
            (b, false) => {
                let mut b = b.unwrap_or_default();
                b.extend(head);
                Some(b)
            }
            (b, true) => b,
        }
    }

    /// Scans the fallback blocks in a loop's iterable, lowered before the loop; each exits.
    fn fallbacks_of<'s>(
        &self,
        s: &'s j::Stmt,
        shadow: &HashSet<String>,
        frames: &mut Vec<Frame<'s>>,
        reach: &HashSet<String>,
        out: &mut HashSet<String>,
    ) {
        for e in stmt_exprs(s) {
            for b in blocks::fallback_blocks(e) {
                self.rebound(b, shadow, frames, reach, out);
            }
        }
    }

    /// The names a sub-block `b` of `s`, not a loop, binds anew: a `case`'s or `select` arm's.
    fn binds(&self, s: &j::Stmt, b: &[j::Stmt]) -> Vec<String> {
        use j::StmtKind as K;
        let at = |x: &[j::Stmt]| std::ptr::eq(x, b);
        match &s.kind {
            K::Match { cases, .. } => {
                let c = cases.iter().find(|c| at(&c.body.stmts));
                c.map_or_else(Vec::new, |c| self.case_names(c))
            }
            K::Select(arms) => {
                let a = arms.iter().find(|a| at(&a.body.stmts));
                a.and_then(|a| a.pat.as_ref())
                    .map_or_else(Vec::new, |p| self.untyped_binders(p))
            }
            _ => Vec::new(),
        }
    }

    /// The names case `c` binds in its guard and arm: by its pattern's type where that is
    /// known, else each name of its pattern that cannot be a test.
    fn case_names(&self, c: &j::Case) -> Vec<String> {
        match self.binders.get(&std::ptr::from_ref(c)) {
            Some(n) => n.clone(),
            None => self.untyped_binders(&c.pat),
        }
    }

    /// The names of pattern `p` that bind at any type: an `as` name, or a bare name that
    /// cannot be a test.
    fn untyped_binders(&self, p: &j::Pat) -> Vec<String> {
        untyped_binders(p, &self.tests)
    }
}

pub(super) fn untyped_binders(p: &j::Pat, tests: &HashSet<String>) -> Vec<String> {
    let alias = match p {
        j::Pat::As(_, n) => Some(n.as_str()),
        _ => None,
    };
    pat_names(p)
        .into_iter()
        .filter(|n| Some(n.as_str()) == alias || !tests.contains(n))
        .collect()
}

/// The names the expressions `es` rebind through an `&` or `become` argument, but for those in
/// `shadow`.
/// Whether `e` has an inline `else continue` of the loop scanned, outside a lambda's body.
fn rebound_in<'e>(
    es: impl IntoIterator<Item = &'e j::Expr>,
    shadow: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    for e in es {
        // A comprehension's, lambda's or fallback's own name is another binding (R962).
        walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
            if let j::ExprKind::Call(_, args) = &x.kind {
                out.extend(
                    written::args_written(args)
                        .filter(|n| !shadow.contains(n) && !bound.contains(&n.as_str())),
                );
            }
        });
    }
}

/// Collects the `match` statements in `stmts`, at any depth, whose scrutinee is a bare name,
/// with that name, and into `fresh` every name a statement or expression there binds anew: a
/// loop target, a pattern's name, a `let`, a ghost, a `with` name, a fallback's, a lambda's or a
/// comprehension's.
fn loop_matches<'s>(
    stmts: &'s [j::Stmt],
    fresh: &mut HashSet<String>,
    out: &mut Vec<(&'s str, &'s [j::Case])>,
) {
    use j::StmtKind as K;
    for s in stmts {
        match &s.kind {
            K::For { target, .. }
            | K::Par {
                body: j::ParBody::For { target, .. },
                ..
            } => fresh.extend(target.iter().cloned()),
            K::StageFor { target, .. } | K::Bind { target, .. } | K::Ghost { name: target, .. } => {
                fresh.insert(target.clone());
            }
            K::With {
                kind: j::WithKind::Bind(n, _),
                ..
            } => {
                fresh.insert(n.clone());
            }
            K::Match { scrutinee, cases } => {
                fresh.extend(cases.iter().flat_map(|c| pat_names(&c.pat)));
                if let j::ExprKind::Name(x) = &scrutinee.kind {
                    out.push((x, cases));
                }
            }
            K::Select(arms) => {
                fresh.extend(
                    arms.iter()
                        .filter_map(|a| a.pat.as_ref())
                        .flat_map(pat_names),
                );
            }
            _ => {}
        }
        for e in stmt_exprs(s) {
            bound_in(e, fresh);
        }
        for b in blocks::sub_blocks(s) {
            loop_matches(b, fresh, out);
        }
    }
}

/// Adds to `fresh` the names `e` binds anew: a lambda's or comprehension's, and a fallback's.
fn bound_in(e: &j::Expr, fresh: &mut HashSet<String>) {
    walk_scoped(e, &mut Vec::new(), &mut |x, bound| {
        fresh.extend(bound.iter().map(|n| (*n).to_owned()));
        if let j::ExprKind::Fallback(_, fb) = &x.kind
            && let j::Fallback::Bind(n, _) | j::Fallback::Block(Some(n), _) = &**fb
        {
            fresh.insert(n.clone());
        }
    });
}
