//! What a local view or `Ref` borrows from (4.5, 4.7): the escape check of a returned or
//! stored view (E414), the exclusivity of a view's source while the view is live and of
//! `r.set(v)` against a live `r.get()` view (E402, R1002), and the exclusivity of the views one
//! statement makes or reads (E402, 4.3). One source set per local carries all of them.

use super::*;

/// The mark that starts the source of a view of a temporary: a call's result, a list display
/// or another value that is no place, which ends with its statement (4.5). The source is the
/// mark and the temporary's span; it stands in a source set beside the names of locals and
/// parameters, which never start with it, so the one analysis below carries it.
const TEMPORARY: char = '\u{1}';

/// The source of a view of the temporary at `at`.
fn temporary_source(at: Span) -> String {
    format!(
        "{TEMPORARY}{}:{}:{}:{}",
        at.line, at.col, at.end_line, at.end_col
    )
}

/// The mark that starts a part of an unpacked tuple value (`a, b = split(&xs, k)`): the value's
/// span and the part's index. It stands in the source sets of the names the parts are bound to.
const PART: char = '\u{2}';

/// The source that marks part `k` of the tuple value at `at`.
fn part_source(at: Span, k: usize) -> String {
    format!("{PART}{}:{}:{k}", at.line, at.col)
}

/// The mark that starts a binding a block's binding of the same name hides, once for each
/// binding of the name between them: a view of it is of another value than the name's, and its
/// own record stays under the marked name, so a write to what it borrows still sees it while
/// the block runs (4.5, 4.6, #3171 items 6 and 8).
const SHADOWED: char = '\u{3}';

/// The name that the marked binding `s` has in the source.
pub(super) fn plain(s: &str) -> &str {
    s.trim_start_matches(SHADOWED)
}

/// The mark that starts a part of an outer unpacked tuple value that a nested unpacking was
/// made within (`a, b = halves(&xs, 4)` then `c, d = halves(&a, 1)`): `c` lies in part 0 of
/// the first value as well as in part 0 of the second, so it is apart from `b` (#3171).
const ANCESTOR: char = '\u{4}';

/// The value and index of the part that the source `s` marks, if it marks one.
fn part_of(s: &str) -> Option<(&str, &str)> {
    s.strip_prefix(PART)?.rsplit_once(':')
}

/// The value and index of the outer part that the source `s` marks, if it marks one.
fn ancestor_of(s: &str) -> Option<(&str, &str)> {
    s.strip_prefix(ANCESTOR)?.rsplit_once(':')
}

/// Whether the source `s` marks a part or an outer part, and so names no place.
fn is_part_mark(s: &str) -> bool {
    part_of(s).is_some() || ancestor_of(s).is_some()
}

/// The span of the temporary that the source `s` names, if it names one.
pub(super) fn temporary_at(s: &str) -> Option<Span> {
    let mut n = s
        .strip_prefix(TEMPORARY)?
        .split(':')
        .map(|x| x.parse().ok());
    let mut next = || n.next().flatten();
    Some(Span {
        line: next()?,
        col: next()?,
        end_line: next()?,
        end_col: next()?,
    })
}

impl Lower<'_, '_, '_> {
    /// The locals and parameters `value` borrows from when a local is bound to it, with written
    /// type `ty` if any: a view or `Ref` named directly, a std method whose result is `from self`,
    /// a call to a function `from` some parameters, a record or variant built with a view field,
    /// an element of a view, or an owned local bound to a view type (4.5).
    pub(super) fn borrowed_by(&self, value: &j::Expr, ty: Option<&j::Type>) -> Option<Vec<String>> {
        if let Some(s) = self.sources(value) {
            return Some(s);
        }
        match &value.kind {
            j::ExprKind::Name(y) => ty
                .is_some_and(|t| self.g.views.holds(t))
                .then(|| vec![y.clone()]),
            // A temporary bound to a view type is viewed, and the view outlives it.
            _ if ty.is_some_and(crate::views::Holders::is_view) && temporary(value) => {
                Some(vec![temporary_source(value.span)])
            }
            _ => None,
        }
    }

    /// What `value`, assigned to the place `target`, borrows: what [`Self::borrowed_by`] finds,
    /// and what it lends at the type the place already has, at which a display is built and a
    /// list where a view is expected is viewed (`out = [xs]` with `out: list[View[int]]`,
    /// #2454). A value at a type that holds no view lends nothing more. An annotation makes a
    /// new binding at its own type, so the earlier binding's type does not apply; the caller
    /// adds what the value lends at the annotated type with [`Self::lend_into`] once the
    /// annotation is resolved. A name is stored at its declared type, not the type a test has
    /// narrowed its reads to (`out: list[View[int]] | None` after `if out is not None`).
    pub(super) fn assigned_by(
        &self,
        target: &j::Expr,
        value: &j::Expr,
        ty: Option<&j::Type>,
    ) -> Option<Vec<String>> {
        let mut from = self.borrowed_by(value, ty);
        let stored = match &target.kind {
            j::ExprKind::Name(n) => self.locals.get(n).map(|l| l.ty.clone()),
            _ => self.ty_of_local(target),
        };
        if ty.is_none()
            && let Some(t) = stored
        {
            self.lend_into(&mut from, value, &t);
        }
        from
    }

    /// Adds to `from`, taken before `value` lowered, what it borrows now: lowering a call's
    /// arguments can store into a `var` argument the call also reads (`f(g(&hs, x), hs)`) or bind
    /// a pending lambda that it calls (`id = lambda f: f`), so a nested form keeps what the same
    /// steps written one per line would (R1435).
    pub(super) fn after_call(
        &self,
        from: &mut Option<Vec<String>>,
        value: &j::Expr,
        ty: Option<&j::Type>,
    ) {
        if !has_call(value) {
            return;
        }
        add_all(from, self.borrowed_by(value, ty));
    }

    /// [`Self::after_call`] for each name of a tuple target ([`Self::unpacked`]).
    pub(super) fn after_call_unpacked(
        &self,
        parts: &mut [Unpacked],
        target: &j::Expr,
        value: &j::Expr,
    ) {
        if !has_call(value) {
            return;
        }
        for ((_, from), (_, now)) in parts.iter_mut().zip(self.unpacked(target, value)) {
            add_all(from, now);
        }
    }

    /// Adds to `from` what `value` lends at `t`, when `t` holds a view.
    pub(super) fn lend_into(&self, from: &mut Option<Vec<String>>, value: &j::Expr, t: &Ty) {
        if !self.g.views.holds_ty(t) {
            return;
        }
        for s in self.lent_at(value, t) {
            let f = from.get_or_insert_with(Vec::new);
            if !f.contains(&s) {
                f.push(s);
            }
        }
    }

    /// Whether the local `n`, a slice bound, is an integer and so never `None`.
    pub(super) fn int_bound(&self, n: &str) -> bool {
        let n = self.narrowed(n).unwrap_or(n);
        self.locals
            .get(n)
            .is_some_and(|l| matches!(l.ty, Ty::Int | Ty::BigInt | Ty::Fixed(_)))
    }

    /// What a view-holding `e` borrows from, transitively; `None` if it borrows nothing known.
    pub(super) fn sources(&self, e: &j::Expr) -> Option<Vec<String>> {
        let out = match &e.kind {
            // A copy of a read-only view local is another view of the same place: it borrows what
            // the local borrows, not the local, so rebinding the local frees nothing (#3357).
            j::ExprKind::Name(y) if self.is_view_copy(y) => return self.borrows.get(y).cloned(),
            j::ExprKind::Name(y) => {
                let borrowing =
                    self.borrows.contains_key(y) || self.views.contains(y) || self.is_ref_local(y);
                return borrowing.then(|| self.chain(y));
            }
            j::ExprKind::Index(b, _) => return self.sources(b),
            // Forms whose value is one of their operands borrow what those operands do:
            // `f(x)?`, `f(x) else return None` and `a if c else b` (#2524).
            j::ExprKind::Try(x) => return self.sources(x),
            j::ExprKind::Fallback(x, fb) => {
                let mut arms = vec![self.arm_sources(x)];
                if let j::Fallback::Value(v) | j::Fallback::Bind(_, v) = &**fb {
                    arms.push(self.arm_sources(v));
                }
                self.join_arms(arms, e.span)
            }
            j::ExprKind::Cond { then, els, .. } => {
                self.join_arms(vec![self.arm_sources(then), self.arm_sources(els)], e.span)
            }
            // A slice is a view of its base place, so it borrows what the place does (#2524).
            j::ExprKind::Slice(b, ..) => self.lent_by(b),
            // A list, set, dict or tuple holds what its elements borrow, and a comprehension
            // what its element does (4.5: a type that contains a view carries its sources).
            j::ExprKind::List(xs) | j::ExprKind::Set(xs) | j::ExprKind::Tuple(xs) => xs
                .iter()
                .flat_map(|x| self.sources(x).unwrap_or_default())
                .collect(),
            j::ExprKind::Dict(kvs) => kvs
                .iter()
                .flat_map(|(k, v)| [self.sources(k), self.sources(v)])
                .flatten()
                .flatten()
                .collect(),
            j::ExprKind::Comp { elem, value, .. } => {
                let mut out = self.sources(elem).unwrap_or_default();
                if let Some(v) = value {
                    out.extend(self.sources(v).unwrap_or_default());
                }
                out
            }
            // A field that holds a view lends what its record does: `w.xs` of a parameter `w`
            // borrows from `w` (#2524).
            j::ExprKind::Attr(b, f, _) => {
                let held = match self.ty_of_local(b)? {
                    Ty::Data(r) | Ty::Inst(r, _) => self.g.views.ctors.get(&r),
                    _ => None,
                };
                if !held.is_some_and(|fs| fs.contains(f)) {
                    return None;
                }
                self.lent_by(b)
            }
            // A closure holds what it captures, so it borrows what each captured view does (4.6).
            j::ExprKind::Lambda(ps, body) => {
                let mut out = Vec::new();
                walk(body, &mut |x| {
                    if let j::ExprKind::Name(y) = &x.kind
                        && !ps.contains(y)
                    {
                        let held = self
                            .ty_of_local(x)
                            .is_some_and(|t| self.g.views.holds_ty(&t));
                        let found = self
                            .sources(x)
                            .or_else(|| held.then(|| vec![y.clone()]))
                            .unwrap_or_default();
                        for s in found {
                            if !out.contains(&s) {
                                out.push(s);
                            }
                        }
                    }
                });
                out
            }
            j::ExprKind::Call(f, args) => match &f.kind {
                j::ExprKind::Attr(recv, m, _) => {
                    // The user method the call lowers to: one of the receiver's type, or a
                    // function of this module, as `method_sig` resolves it, at any receiver.
                    if let Some(sig) = self.user_method_sig(recv, m) {
                        let out = self.passed_through(&sig, Some(recv), args, None);
                        return (!out.is_empty()).then_some(out);
                    }
                    // A std method's result borrows what its `from` clause names: the receiver's
                    // sources, and those of the closures and iterators a lazy adapter holds (R1335).
                    let d = crate::stdlib::decl(&format!("std.{}.{m}", self.std_module(recv)?))?;
                    let from = &d.def.ret.as_ref()?.from;
                    let mut out = None;
                    if from.iter().any(|f| f == "self") {
                        add_all(
                            &mut out,
                            // A view or iterator receiver lends what it holds, not its binding,
                            // so rebinding it later frees nothing (#3357); an owned one lends
                            // itself. An iterator owns no storage a view can point into.
                            match &recv.kind {
                                j::ExprKind::Name(y) => self.sources(recv).or_else(|| {
                                    (!matches!(self.ty_of_local(recv), Some(Ty::Coll("iter", _))))
                                        .then(|| self.chain(y))
                                }),
                                _ => self.sources(recv),
                            },
                        );
                    }
                    let params = d.def.params.iter().skip(1).filter_map(|p| match p {
                        j::Param::Value { name, .. } => Some(name),
                        _ => None,
                    });
                    for (k, p) in params.enumerate() {
                        if !from.contains(p) {
                            continue;
                        }
                        let named = args.iter().find(|a| a.name.as_ref() == Some(p));
                        if let Some(j::Arg {
                            kind: j::ArgKind::Expr(x),
                            ..
                        }) = named.or_else(|| args.get(k).filter(|a| a.name.is_none()))
                        {
                            add_all(&mut out, self.sources(x));
                        }
                    }
                    return out.filter(|o| !o.is_empty());
                }
                // `Some(v)`, `Ok(v)` and `Err(v)` hold `v`, so they borrow what it does
                // (4.5: an `Option` that contains a view carries its sources, #2454).
                j::ExprKind::Name(callee) if matches!(callee.as_str(), "Some" | "Ok" | "Err") => {
                    args.iter()
                        .filter_map(|a| match &a.kind {
                            j::ArgKind::Expr(x) => self.sources(x),
                            _ => None,
                        })
                        .flatten()
                        .collect()
                }
                // A lambda bound without a type is typed at its first call, from its arguments,
                // so an argument whose parameter its body reads may pass into its result (R1435).
                j::ExprKind::Name(callee)
                    if !self.value_bound(callee) && self.pending.contains_key(callee) =>
                {
                    let j::ExprKind::Lambda(ps, body) = &self.pending[callee].1.kind else {
                        return None;
                    };
                    let mut out = None;
                    for (a, p) in args.iter().zip(ps) {
                        if let j::ArgKind::Expr(x) = &a.kind
                            && reads(body, p)
                        {
                            add_all(&mut out, self.sources(x));
                        }
                    }
                    out.unwrap_or_default()
                }
                // A callable local is called before any function of this module, and its type
                // has no type parameters: a closure argument passes into a result that can hold it.
                j::ExprKind::Name(callee)
                    if matches!(self.locals.get(callee), Some(Local { ty: Ty::Fn(..), .. })) =>
                {
                    let Ty::Fn(_, ps, ret) = &self.locals[callee].ty else {
                        return None;
                    };
                    let mut out = Vec::new();
                    if self.g.views.carries(ret) {
                        for (a, p) in args.iter().zip(ps) {
                            if let j::ArgKind::Expr(x) = &a.kind
                                && bare_fn(p)
                            {
                                for s in self.sources(x).unwrap_or_default() {
                                    if !out.contains(&s) {
                                        out.push(s);
                                    }
                                }
                            }
                        }
                    }
                    out
                }
                j::ExprKind::Name(callee) => {
                    let mut out = match self.g.fns.get(callee) {
                        Some(sig) if !self.g.std_fns.contains(callee) => {
                            self.passed_through(sig, None, args, None)
                        }
                        _ => Vec::new(),
                    };
                    let Some(lent) = self.lent_params(callee) else {
                        return (!out.is_empty()).then_some(out);
                    };
                    for (k, a) in args.iter().enumerate() {
                        let p = a.name.clone().or_else(|| lent.positional.get(k).cloned());
                        if let (Some(p), j::ArgKind::Expr(x) | j::ArgKind::Ref(x)) = (p, &a.kind)
                            && lent.lent.contains(&p)
                        {
                            // A view field views its argument, so a call's result is a
                            // temporary there; any other field lends what its argument does at
                            // the field's type: a display what its elements do, a closure what
                            // it holds (#3275, #3289).
                            let field = self
                                .ctor_fields(callee)
                                .and_then(|fs| fs.iter().find(|f| f.name == p));
                            out.extend(match field {
                                Some(f) if !viewed_at(&f.ty) => self.lent_at(x, &f.ty),
                                _ => self.lent_by(x),
                            });
                        }
                    }
                    out
                }
                _ => return None,
            },
            _ => return None,
        };
        (!out.is_empty()).then_some(out)
    }

    /// The std module whose methods a receiver takes: its local's type's, or for a std method
    /// that returns an iterator (`xs.iter()`, `it.map(f)`), the iterator's.
    fn std_module(&self, recv: &j::Expr) -> Option<&'static str> {
        if let Some(t) = self.ty_of_local(recv) {
            return t.module();
        }
        let j::ExprKind::Call(f, _) = &recv.kind else {
            return None;
        };
        let j::ExprKind::Attr(r, m, _) = &f.kind else {
            return None;
        };
        let d = crate::stdlib::decl(&format!("std.{}.{m}", self.std_module(r)?))?;
        match d.def.ret.as_ref()?.ty.as_ref()? {
            j::Type::Named { path, .. } if path == &["Iter"] => {
                Ty::Coll("iter", Vec::new()).module()
            }
            _ => None,
        }
    }

    /// What a place or an argument passed to a borrowed parameter or a view field lends: its
    /// sources, the local or parameter at the root of the place if it is owned (`xs`,
    /// `r.inner`, `r.items[i]`), or the temporary itself for a value that is no place.
    fn lent_by(&self, x: &j::Expr) -> Vec<String> {
        self.sources(x).unwrap_or_else(|| match &x.kind {
            j::ExprKind::Name(y) => vec![y.clone()],
            j::ExprKind::Attr(b, ..) | j::ExprKind::Index(b, _) | j::ExprKind::Slice(b, ..) => {
                self.lent_by(b)
            }
            j::ExprKind::Cond { then, els, .. } => {
                let mut out = self.lent_by(then);
                out.extend(self.lent_by(els));
                out
            }
            _ if temporary(x) => vec![temporary_source(x.span)],
            _ => Vec::new(),
        })
    }

    /// What `e` lends where a value of type `ty` is expected: at a view type, what [`Self::lent_by`]
    /// says (a list, `str` or `bytes` place is viewed, so it lends itself); through a tuple,
    /// list, set or dict display or a `Some`, `Ok` or `Err` at a type that holds a view, what each
    /// element lends at its own type; otherwise its sources (4.5: a type that contains a view carries its
    /// sources, #2454).
    pub(super) fn lent_at(&self, e: &j::Expr, ty: &Ty) -> Vec<String> {
        match (&e.kind, ty) {
            (j::ExprKind::Tuple(xs), Ty::Tuple(ts)) if xs.len() == ts.len() => xs
                .iter()
                .zip(ts)
                .flat_map(|(x, t)| self.lent_at(x, t))
                .collect(),
            (j::ExprKind::List(xs), Ty::List(t)) | (j::ExprKind::Set(xs), Ty::Set(t)) => {
                xs.iter().flat_map(|x| self.lent_at(x, t)).collect()
            }
            (j::ExprKind::Dict(kvs), Ty::Dict(kt, vt)) => kvs
                .iter()
                .flat_map(|(k, v)| [self.lent_at(k, kt), self.lent_at(v, vt)])
                .flatten()
                .collect(),
            // `Some(v)`, `Ok(v)` and `Err(v)` lend what `v` does at the type they hold it at.
            (j::ExprKind::Call(f, args), Ty::Option(_) | Ty::Result(..))
                if let Some(t) = held_at(f, ty) =>
            {
                match args.as_slice() {
                    [
                        j::Arg {
                            kind: j::ArgKind::Expr(x),
                            ..
                        },
                    ] => self.lent_at(x, t),
                    _ => self.sources(e).unwrap_or_default(),
                }
            }
            (j::ExprKind::Cond { then, els, .. }, _) => {
                self.join_arms(vec![self.lent_at(then, ty), self.lent_at(els, ty)], e.span)
            }
            (j::ExprKind::Lit(j::Lit::None), _) => Vec::new(),
            (_, Ty::View(_) | Ty::MutView(_) | Ty::StrView) => self.viewed(e),
            // A value where an `Option` is expected is wrapped, so it lends what it does at the
            // type the `Option` holds (#3289).
            (_, Ty::Option(t)) => self.lent_at(e, t),
            _ => self.sources(e).unwrap_or_default(),
        }
    }

    /// What `e` lends where a view is expected. A call's result is a view of what the call
    /// borrows, or of the call's own result when the callee is a function of the module that
    /// returns an owned list, `str` or `bytes`, a temporary; the result of a std call is typed only when lowered, so it lends
    /// what [`Self::sources`] finds.
    fn viewed(&self, e: &j::Expr) -> Vec<String> {
        let j::ExprKind::Call(f, _) = &e.kind else {
            return self.lent_by(e);
        };
        if let Some(s) = self.sources(e) {
            return s;
        }
        let owned = match &f.kind {
            j::ExprKind::Name(n) => self
                .g
                .fns
                .get(n)
                .is_some_and(|s| matches!(s.ret, Ty::List(_) | Ty::Str | Ty::Coll("bytes", _))),
            _ => false,
        };
        if owned {
            vec![temporary_source(e.span)]
        } else {
            Vec::new()
        }
    }

    /// The parameters or fields of `callee` that its result borrows: the `from` parameters of a
    /// function, or the view fields of a record or variant.
    fn lent_params(&self, callee: &str) -> Option<Lent> {
        if let Some(held) = self.g.views.ctors.get(callee) {
            let positional = self
                .g
                .records
                .get(callee)
                .map(|fs| fs.iter().map(|f| f.name.clone()).collect())
                .unwrap_or_default();
            return Some(Lent {
                positional,
                lent: held.clone(),
            });
        }
        let s = self.g.fns.get(callee)?;
        (!s.from.is_empty()).then(|| Lent {
            positional: s.params.iter().map(|p| p.name.clone()).collect(),
            lent: s.from.clone(),
        })
    }

    /// What a call of a user function or method with signature `sig` passes on of what its
    /// arguments borrow, to its result or, with `into`, to its `var` parameter of that name: the
    /// sources of each argument at a parameter whose type does not show what it holds and that
    /// can reach that value ([`passes_into`]). The callee is checked by its types alone, so what such an argument
    /// carries through it is kept by the caller, without a `from` clause (4.5, 4.6, #3299).
    pub(super) fn passed_through(
        &self,
        sig: &Sig,
        recv: Option<&j::Expr>,
        args: &[j::Arg],
        into: Option<&str>,
    ) -> Vec<String> {
        let to = match into {
            Some(q) => match sig.params.iter().find(|p| p.name == q) {
                Some(p) => &p.ty,
                None => return Vec::new(),
            },
            None => &sig.ret,
        };
        let mut out = Vec::new();
        for (p, x) in call_pairs(sig, recv, args) {
            if into == Some(p.name.as_str()) || !passes_into(&self.g.views, sig, &p.ty, to) {
                continue;
            }
            for s in self.sources(x).unwrap_or_default() {
                if !out.contains(&s) {
                    out.push(s);
                }
            }
        }
        out
    }

    /// A call of a user function or method with signature `sig` stores into each of its `var`
    /// arguments what its other arguments pass through to that parameter
    /// ([`Self::passed_through`]), as a std method that stores its argument does
    /// ([`Self::note_store`], R1415).
    pub(super) fn note_call_store(&mut self, sig: &Sig, recv: Option<&j::Expr>, args: &[j::Arg]) {
        let targets: Vec<(String, String, Span)> = call_pairs(sig, recv, args)
            .into_iter()
            .filter(|(p, _)| p.conv == Conv::Inout)
            .filter_map(|(p, x)| {
                let n = super::root(x)?;
                Some((p.name.clone(), n.to_owned(), x.span))
            })
            .collect();
        for (q, n, at) in targets {
            let from = self.passed_through(sig, recv, args, Some(&q));
            if from.is_empty() {
                continue;
            }
            self.keeps_temporary(&n, &from);
            self.leaves_through(&n, &from, at);
            self.holds_sources(&n, from);
        }
    }

    /// What one arm of a conditional value borrows: its sources, or a parameter it names, which
    /// is a place of its own and so reaches outside any part made from it.
    fn arm_sources(&self, x: &j::Expr) -> Vec<String> {
        self.sources(x)
            .or_else(|| match &x.kind {
                j::ExprKind::Name(y) if self.sig.params.iter().any(|q| q.name == *y) => {
                    Some(vec![y.clone()])
                }
                _ => None,
            })
            .unwrap_or_default()
    }

    /// The sources of a value that is one of `arms`. An arm that borrows without the part marks
    /// of another (`a if f else m`, `a` a part of `m`) may reach outside that part, so the union
    /// gets a mark of its own, which makes it reach more than one part and prove nothing apart
    /// (`part_lent`, `within_one_part`); an arm that borrows nothing changes nothing, and arms that borrow alike borrow it once
    /// (#3408).
    fn join_arms(&self, arms: Vec<Vec<String>>, at: Span) -> Vec<String> {
        let marks = |a: &[String]| -> Vec<String> {
            let mut m: Vec<String> = a
                .iter()
                .flat_map(|s| self.chain(s))
                .filter(|s| is_part_mark(s))
                .collect();
            m.sort();
            m.dedup();
            m
        };
        let marked: Vec<Vec<String>> = arms.iter().map(|a| marks(a)).collect();
        let differ = marked.iter().any(|m| !m.is_empty())
            && arms.iter().zip(&marked).any(|(a, m)| {
                !a.is_empty()
                    && arms
                        .iter()
                        .zip(&marked)
                        .any(|(b, n)| !b.is_empty() && m != n)
            });
        let mut out: Vec<String> = Vec::new();
        for s in arms.into_iter().flatten() {
            if !out.contains(&s) {
                out.push(s);
            }
        }
        if differ {
            out.push(part_source(at, usize::MAX));
        }
        out
    }

    /// The loans after the loop labelled `label`, which held `before` on entry: it may run no
    /// times or leave at a `break`, so a binding borrows what it borrows before it, at the end
    /// of its body, or at any jump out of it (#3361).
    pub(super) fn loop_exit(&mut self, label: &str, before: &HashMap<String, Vec<String>>) {
        self.back_edge(label, before);
        join_loans(&mut self.borrows, before);
        if let Some(jumped) = self.jumped.remove(label) {
            join_loans(&mut self.borrows, &jumped);
        }
    }

    /// What the borrows hold at the top of the loop at `at`: those before it, joined with what
    /// an earlier lowering found its back edge carries (#3407). A loop is its span and how many
    /// times this lowering reached it before: a `#for` lowers one source loop once per element,
    /// in the same order on every lowering.
    pub(super) fn loop_entry(&mut self, at: Span) -> HashMap<String, Vec<String>> {
        let seen = self.loops_seen.entry(at).or_default();
        let key = (at, *seen);
        *seen += 1;
        let edges = Rc::clone(&self.back_edges);
        if let Some(seed) = edges.borrow().0.get(&key) {
            join_loans(&mut self.borrows, seed);
        }
        self.loop_keys.push(key);
        self.borrows.clone()
    }

    /// Records what the end of the body of the innermost open loop and its `continue`s carry back
    /// to the top, when that is more than `entry` holds: the next lowering starts the body with
    /// it. Only bindings the loop's scope holds count; one the body binds is bound again before
    /// use.
    fn back_edge(&mut self, label: &str, entry: &HashMap<String, Vec<String>>) {
        let key = self
            .loop_keys
            .pop()
            .expect("a loop_entry for each loop_exit");
        let mut back = self.continued.remove(label).unwrap_or_default();
        if std::mem::replace(&mut self.body_ends, true) {
            join_loans(&mut back, &self.borrows);
        }
        back.retain(|n, _| self.locals.contains_key(n));
        let mut next = entry.clone();
        join_loans(&mut next, &back);
        if next == *entry {
            return;
        }
        let mut edges = self.back_edges.borrow_mut();
        let seed = edges.0.entry(key).or_default();
        let old = seed.clone();
        join_loans(seed, &back);
        if *seed != old {
            edges.1 += 1;
        }
    }

    /// Records what local `n` now borrows from. A copy-typed read is a copy, not a view, so it
    /// borrows nothing. A local that borrows a temporary outlives it: E414 at the temporary (4.5).
    pub(super) fn note_borrow(&mut self, n: &str, from: Option<Vec<String>>) {
        let copied = self
            .locals
            .get(n)
            .is_some_and(|l| l.ty.is_copy() && !l.ty.borrows());
        match from {
            Some(mut from) if !copied => {
                self.keeps_temporary(n, &from);
                from.retain(|s| temporary_at(s).is_none());
                self.borrows.insert(n.to_owned(), from)
            }
            _ => self.borrows.remove(n),
        };
    }

    /// What each name of the tuple target `target` borrows once `value` is unpacked into it:
    /// an element of a tuple display lends what that element does, and any other value lends
    /// all it borrows to every name (#3079). Either way each part is marked as that part of
    /// the value. Taken before the statement runs, as `borrowed_by`.
    pub(super) fn unpacked(&self, target: &j::Expr, value: &j::Expr) -> Vec<Unpacked> {
        let j::ExprKind::Tuple(ts) = &target.kind else {
            return Vec::new();
        };
        let parts: Vec<Option<Vec<String>>> = match &value.kind {
            // The display's elements are checked as views of one statement (E402 below), so
            // elements that may overlap with one lent for writing are already rejected, and
            // the parts are apart as the slices were (#3169).
            j::ExprKind::Tuple(xs) if xs.len() == ts.len() => xs
                .iter()
                .zip(ts)
                .enumerate()
                .map(|(k, (x, t))| {
                    self.assigned_by(t, x, None).map(|from| {
                        let mut from = self.within_one_part(from);
                        from.push(part_source(value.span, k));
                        from
                    })
                })
                .collect(),
            // Each part of one tuple value borrows all it does, and is marked as that part:
            // the value was made by a statement that kept no two overlapping views of it, one
            // lent for writing (E402 below), so its parts are apart (`Loan::together`).
            _ => match self.sources(value).map(|from| self.within_one_part(from)) {
                None => vec![None; ts.len()],
                Some(from) => (0..ts.len())
                    .map(|k| {
                        let mut from = from.clone();
                        from.push(part_source(value.span, k));
                        Some(from)
                    })
                    .collect(),
            },
        };
        ts.iter()
            .zip(parts)
            .flat_map(|(t, from)| every_part(t, from))
            .collect()
    }

    /// The sources of a tuple value to unpack, with the one part of an outer unpacked value
    /// that the value lies in marked as an outer part: everything it borrows is a local that
    /// holds that part, a source of such a local or a temporary (#3171). A value that may reach
    /// two parts, or a part and anything else, keeps its marks as they are, so its own parts
    /// then prove nothing (`part_lent`).
    fn within_one_part(&self, mut from: Vec<String>) -> Vec<String> {
        let mut marks = from.iter().filter(|s| part_of(s).is_some());
        let (Some(mark), None) = (marks.next(), marks.next()) else {
            return from;
        };
        if self.lies_in(&from, |x| x == mark) != Some(true) {
            return from;
        }
        let outer = format!("{ANCESTOR}{}", &mark[PART.len_utf8()..]);
        for s in &mut from {
            if part_of(s).is_some() {
                *s = outer.clone();
            }
        }
        from
    }

    /// Whether the sources `from` reach only through locals that hold a part `ours` accepts and
    /// no other part, and through what those locals borrow (or temporaries): `None` when no
    /// local in `from` holds such a part.
    fn lies_in(&self, from: &[String], ours: impl Fn(&str) -> bool) -> Option<bool> {
        let holds = |n: &String| {
            self.borrows.get(n).is_some_and(|f| {
                f.iter().any(|x| ours(x)) && f.iter().all(|x| part_of(x).is_none() || ours(x))
            })
        };
        let holders: Vec<&String> = from.iter().filter(|n| holds(n)).collect();
        if holders.is_empty() {
            return None;
        }
        Some(from.iter().all(|n| {
            is_part_mark(n)
                || temporary_at(n).is_some()
                || holders.contains(&n)
                || holders.iter().any(|h| self.borrows[*h].contains(n))
        }))
    }

    /// Records what each part of an unpacking target now borrows (`unpacked`).
    pub(super) fn note_unpack(&mut self, parts: Vec<Unpacked>) {
        for (t, from) in parts {
            match &t.kind {
                j::ExprKind::Name(n) => {
                    if let Some(f) = &from {
                        self.leaves_through(n, f, t.span);
                    }
                    self.note_borrow(n, from)
                }
                _ => self.note_place_store(&t, from, t.span),
            }
        }
    }

    /// A `var` std method stores each argument it takes (`xs.append(v)`, `d.insert(k, v)`) in
    /// its receiver, which outlives the statement and from then on borrows what the argument
    /// does: an argument that borrows a temporary, or a temporary taken where a view is
    /// expected, is E414 at the temporary (4.5, #3000).
    pub(super) fn note_store(
        &mut self,
        recv: &j::Expr,
        args: &[j::Arg],
        names: &[&str],
        params: &[(bool, Ty)],
    ) {
        let Some(n) = super::root(recv) else {
            return;
        };
        let n = n.to_owned();
        let mut next = 0;
        for a in args {
            // A keyword argument stores as its parameter does (`xs.append(x=v)`).
            let i = match &a.name {
                None => next,
                Some(k) => match names.iter().position(|m| m == k) {
                    Some(i) => i,
                    None => continue,
                },
            };
            next = i + 1;
            let (Some((take, pt)), j::ArgKind::Expr(x)) = (params.get(i), &a.kind) else {
                continue;
            };
            // A parameter whose type holds no view stores an owned copy (`list[str].append` of a
            // `StrView`), which borrows nothing. One still open in a type parameter (`Wrap[T]`)
            // may hold one.
            if !take || !(self.g.views.carries(pt) || pt.open()) {
                continue;
            }
            let mut from = self.sources(x).unwrap_or_default();
            // A list or `str` taken where a view is expected is viewed, so it lends itself.
            if matches!(pt, Ty::View(_) | Ty::MutView(_) | Ty::StrView) && from.is_empty() {
                from = self.lent_by(x);
            }
            self.keeps_temporary(&n, &from);
            self.leaves_through(&n, &from, x.span);
            self.holds_sources(&n, from);
        }
    }

    /// A value stored in a field or element of a local (`r.f = v`, `xs[i] = v`) outlives the
    /// statement too: a temporary it borrows is E414, and so is anything else it borrows when
    /// the place is reached through a parameter (`leaves_through`).
    pub(super) fn note_place_store(
        &mut self,
        place: &j::Expr,
        from: Option<Vec<String>>,
        at: Span,
    ) {
        if let (Some(n), Some(from)) = (super::root(place), from) {
            let n = n.to_owned();
            self.keeps_temporary(&n, &from);
            self.leaves_through(&n, &from, at);
            self.holds_sources(&n, from);
        }
    }

    /// E414: the value at `at`, which borrows `from`, is stored where the parameter `n` reaches,
    /// so the caller reads it after this function returns: `n` is `inout` (`var out:
    /// list[Tok]`), or a `MutView` whose writes land in the caller's list. A local it borrows
    /// ends with the function first (4.5: a view MUST NOT be stored in a container that
    /// escapes, #2454).
    pub(super) fn leaves_through(&mut self, n: &str, from: &[String], at: Span) {
        // A local that hides the parameter, as a loop target does, is not the parameter.
        let lent =
            self.is_param(n)
                && self.sig.params.iter().any(|p| {
                    p.name == n && (p.conv == Conv::Inout || matches!(p.ty, Ty::MutView(_)))
                });
        if !lent {
            return;
        }
        let from: Vec<String> = from
            .iter()
            .filter(|s| temporary_at(s).is_none())
            .cloned()
            .collect();
        if let Some(root) = self.root_of(&from) {
            self.err(
                "E414",
                at,
                yan_diag::message(
                    "E414.stored_through_parameter",
                    &[("p", n), ("root", &root)],
                ),
            );
            return;
        }
        // Another parameter's source is the caller's, and the caller cannot see that `n` now
        // keeps it borrowed (#3163). Only a place that can hold a view keeps one, and a
        // channel's payload is checked as one that is sent (E415).
        let holds = self.sig.params.iter().any(|p| {
            p.name == n
                && match &p.ty {
                    Ty::MutView(t) => self.g.views.holds_ty(t),
                    Ty::Coll("Sender", _) => false,
                    t => self.g.views.holds_ty(t),
                }
        });
        let param = from.iter().find(|s| holds && *s != n && self.is_param(s));
        if let Some(q) = param {
            self.err(
                "E414",
                at,
                yan_diag::message(
                    "E414.stored_parameter_through_parameter",
                    &[("p", n), ("q", plain(q))],
                ),
            );
        }
    }

    /// The local `n` now holds a value that borrows `from` as well as what it held: its source
    /// set grows, so a later write to one of `from` while `n` is used is E402 (#3005).
    fn holds_sources(&mut self, n: &str, mut from: Vec<String>) {
        from.retain(|s| temporary_at(s).is_none() && s != n);
        if from.is_empty() || !self.locals.contains_key(n) {
            return;
        }
        let held = self.borrows.entry(n.to_owned()).or_default();
        // A part of an unpacked tuple that more is stored into holds more than its part.
        held.retain(|s| !is_part_mark(s));
        for s in from {
            if !held.contains(&s) {
                held.push(s);
            }
        }
    }

    /// E414 at the first temporary of `from` that the local `n` would keep (4.5).
    fn keeps_temporary(&mut self, n: &str, from: &[String]) {
        if let Some(t) = from.iter().find_map(|s| temporary_at(s)) {
            self.err(
                "E414",
                t,
                yan_diag::message("E414.borrows_temporary", &[("n", n)]),
            );
        }
    }

    /// E402: the local `n`, read or assigned at `at` in the statement or call `within`, is
    /// assigned, written or moved while a local that holds a view of it is read later. A view
    /// borrows its sources until its last use (4.5), so its source stays put and unchanged
    /// until then; native code would otherwise read a freed or moved block (#3005). A closure a
    /// `from` function returns holds its views too (4.6), so it borrows the same way.
    pub(super) fn source_exclusive(&mut self, n: &str, at: Span, within: Span, access: Access) {
        let mut viewers: Vec<String> = self
            .borrows
            .iter()
            .filter(|(v, from)| {
                *v != n
                    && from.iter().any(|s| s == n)
                    && self.holder_ty(v).is_some_and(|t| self.g.views.carries(t))
            })
            .map(|(v, _)| v.clone())
            .collect();
        viewers.sort();
        for v in viewers {
            if let Some(later) = self.use_after(&v, at, within) {
                let key = match access {
                    Access::Assign => "E402.source_assigned",
                    Access::Write => "E402.source_written",
                    Access::Move => "E402.source_moved",
                };
                self.err(
                    "E402",
                    at,
                    yan_diag::message(key, &[("n", n), ("v", plain(&v))]),
                );
                self.cx
                    .label(later, &yan_diag::message("E402.label_view_used_here", &[]));
                return;
            }
        }
    }

    /// E402 for the target of an assignment in the statement `within`: `x = v` assigns `x`;
    /// `x.f = v`, `x[i] = v` and `x += v` write it, except a field of a copy type.
    pub(super) fn target_exclusive(&mut self, target: &j::Expr, aug: bool, within: Span) {
        match &target.kind {
            j::ExprKind::Name(n) if !aug => {
                self.source_exclusive(n, target.span, within, Access::Assign)
            }
            j::ExprKind::Tuple(ts) => {
                for t in ts {
                    self.target_exclusive(t, aug, within);
                }
            }
            // A field of a copy type (a scalar, or a view, which owns nothing) holds nothing a
            // view can point into, so writing it frees and changes nothing a view reads.
            j::ExprKind::Attr(..) if self.ty_of_local(target).is_some_and(|t| t.is_copy()) => {}
            _ => {
                if let Some(r) = root_name(target) {
                    self.source_exclusive(&r.0, r.1, within, Access::Write);
                }
            }
        }
    }

    /// E402 for a `take` receiver (`ys.into_iter()`): a plain name moves out.
    pub(super) fn move_exclusive(&mut self, value: &j::Expr, within: Span) {
        if let j::ExprKind::Name(n) = &value.kind {
            self.moved_source(n, value.span, within);
        }
    }

    /// E402 for a read of `n` at `at` that moves it out, as `implicit_copy` decides for every
    /// value that leaves (R769, R1070): bound or assigned (`ys2 = ys`), passed to a `take`
    /// parameter or a constructor field, or put in a list, set or tuple display, an
    /// `Ok`/`Err`/`Some`, a conditional arm or a fallback (#3005, #3008). A borrowed parameter
    /// leaves by copy, so it never moves.
    pub(super) fn moved_source(&mut self, n: &str, at: Span, within: Span) {
        let borrowed = self
            .sig
            .params
            .iter()
            .any(|p| p.name == n && p.conv != Conv::Sink);
        if !borrowed && self.locals.get(n).is_some_and(|l| !l.ty.is_copy()) {
            self.source_exclusive(n, at, within, Access::Move);
        }
    }

    /// `x` and everything it borrows from.
    fn chain(&self, x: &str) -> Vec<String> {
        let mut out = vec![x.to_owned()];
        out.extend(self.borrows.get(x).into_iter().flatten().cloned());
        out
    }

    /// `n` is a local whose sources are known and that holds no storage of its own a copy could
    /// view: a read-only view (`View[T]`, `StrView`), or a lazy iterator, which holds what it was
    /// built from (R1335).
    fn is_view_copy(&self, n: &str) -> bool {
        self.borrows.contains_key(n)
            && self
                .locals
                .get(n)
                .is_some_and(|l| matches!(l.ty, Ty::View(_) | Ty::StrView | Ty::Coll("iter", _)))
    }

    fn is_ref_local(&self, n: &str) -> bool {
        self.holder_ty(n)
            .is_some_and(|t| matches!(t, Ty::Coll("Ref", _)))
    }

    /// Everything `n` borrows is a parameter the `from` clause names, so a returned closure may
    /// capture it (4.6).
    pub(super) fn lent_from(&self, n: &str) -> bool {
        self.chain(n)
            .iter()
            .all(|x| is_part_mark(x) || self.borrows.contains_key(x) || self.is_from(x))
    }

    /// The first of `sources` that is a local ending with the function, not a parameter.
    pub(super) fn root_of(&self, sources: &[String]) -> Option<String> {
        sources
            .iter()
            .find(|n| !self.borrows.contains_key(*n) && !self.is_param(n) && !is_part_mark(n))
            .map(|n| plain(n).to_owned())
    }

    /// E402: `r.set(v)` writes the target while a view from `r.get()` (through any alias of `r`)
    /// is read later (R1002).
    pub(super) fn ref_set_exclusive(&mut self, recv: &j::Expr, at: Span) {
        let j::ExprKind::Name(r) = &recv.kind else {
            return;
        };
        let refs = |x: &str| -> Vec<String> {
            self.chain(x)
                .into_iter()
                .filter(|n| self.is_ref_local(n) || self.is_param(n))
                .collect()
        };
        let mine = refs(r);
        let mut hits: Vec<(String, Span)> = Vec::new();
        let mut views: Vec<&String> = self.borrows.keys().collect();
        views.sort();
        for v in views {
            if self.is_ref_local(v) || !refs(v).iter().any(|x| mine.contains(x)) {
                continue;
            }
            if let Some(later) = self.use_after(v, recv.span, at) {
                hits.push((v.clone(), later));
            }
        }
        for (v, later) in hits {
            self.err(
                "E402",
                at,
                yan_diag::message("E402.set_writes_target", &[("r", r), ("v", plain(&v))]),
            );
            self.cx
                .label(later, &yan_diag::message("E402.label_view_used_here", &[]));
        }
    }

    /// The first read of `v` after the read starting at `from`, skipping reads inside `within`.
    fn use_after(&self, v: &str, from: Span, within: Span) -> Option<Span> {
        let inside = |s: Span| self::within(s, within);
        let mut seen = HashSet::new();
        let mut at = from;
        while let Some(u) = self.next_use(plain(v), at) {
            if !inside(u) {
                return Some(u);
            }
            if !seen.insert((u.line, u.col)) {
                return None;
            }
            at = u;
        }
        None
    }
}

/// A view that an expression of one statement makes or reads: what it borrows, whether it is
/// lent for writing, where it stands, and the arms of the conditionals it sits in, each by the
/// conditional's span and whether it is the first arm (4.3, 4.5).
/// The views of one evaluation, and the body of the lambda it is, if it is one.
pub(super) type Unit = (Option<Span>, Vec<Loan>);

#[derive(Clone)]
pub(super) struct Loan {
    from: Vec<String>,
    write: bool,
    /// Where it is reported, and the whole of what makes it (`&` and the place).
    at: Span,
    whole: Span,
    arms: Vec<(Span, bool)>,
    /// For a slice without a step, its base place and its bounds (`Cut`).
    cut: Option<Cut>,
    /// The parts of unpacked tuple values it lies in, as value and index, the outer ones first,
    /// when they are all it can reach (`Lower::part_lent`); empty when none is known.
    part: Vec<(String, String)>,
    /// A comprehension element's loan as an earlier iteration made it.
    again: bool,
}

/// A slice `b[lo:hi]` of the place `b` (a name and fields), with each bound written as a name
/// or a literal, `None` where it is left out.
#[derive(Clone, PartialEq)]
pub(super) struct Cut {
    base: String,
    lo: Option<String>,
    hi: Option<String>,
    /// Whether each bound (`lo`, `hi`) holds one value wherever it is read in the statement:
    /// a literal does, and a name does once [`Cut::settle`] finds nothing in the statement that
    /// can change it. Until then a name proves no split.
    fixed: (bool, bool),
    /// The optional `int` bounds that the operand guarding the slice proves present (`k is not
    /// None and f(&m[:k], &m[k:])`), so they hold a position there (#3171).
    present: Vec<String>,
}

impl Cut {
    /// Marks each bound named in the statement as fixed when `int_bound` holds for it and
    /// `written` does not: a name that the statement lends with `&`, rebinds or may change
    /// between two slices can stand for two values there (`f(&m[:k], reset(&k), &m[k:])`), and
    /// a `None` bound is no position (`m[:k]` and `m[k:]` both cover `m` when `k` is `None`), so
    /// equal names prove nothing then (#3079).
    pub(super) fn settle(
        mut self,
        written: &HashSet<String>,
        int_bound: impl Fn(&str) -> bool,
    ) -> Cut {
        let fixed = |b: &Option<String>| match b {
            Some(n) if !is_literal(n) => {
                !written.contains(n) && (int_bound(n) || self.present.contains(n))
            }
            _ => true,
        };
        self.fixed = (fixed(&self.lo), fixed(&self.hi));
        self
    }

    /// Whether the two runs are disjoint whatever the values: one ends where the other starts,
    /// at the same literal or the same name, fixed over the statement (`m[:k]` and `m[k:]`,
    /// which split at one position however `k` clamps), or both are literal runs that do not
    /// meet.
    pub(super) fn apart(&self, o: &Cut) -> bool {
        if self.base != o.base {
            return false;
        }
        let meets = |a: &Cut, b: &Cut| a.hi.is_some() && a.hi == b.lo && a.fixed.1 && b.fixed.0;
        let int = |t: &str| t.strip_prefix(LITERAL)?.parse::<u64>().ok();
        let lit = |b: &Option<String>, open: u64| match b {
            None => Some(open),
            Some(t) => int(t),
        };
        let below = |a: &Cut, b: &Cut| {
            a.hi.as_deref()
                .and_then(int)
                .zip(lit(&b.lo, 0))
                .is_some_and(|(h, l)| h <= l)
        };
        meets(self, o) || meets(o, self) || below(self, o) || below(o, self)
    }
}

impl Loan {
    /// Whether the two can be live together over one run: not in different arms of one
    /// conditional, not two slices of one place that cannot meet, and not in two different
    /// parts of one unpacked tuple value, each of which is all its loan can reach. A loan that
    /// may reach more than one part, or a part and anything else, proves nothing (#3079).
    fn together(&self, o: &Loan) -> bool {
        let apart = matches!((&self.cut, &o.cut), (Some(a), Some(b)) if a.apart(b))
            || self
                .part
                .iter()
                .any(|(v, k)| o.part.iter().any(|(w, l)| v == w && k != l));
        !apart
            && !self
                .arms
                .iter()
                .any(|(c, a)| o.arms.iter().any(|(d, b)| c == d && a != b))
    }
}

/// How a value is used where it stands: passed to a `MutView` parameter, viewed by a `View` or
/// `StrView` parameter, kept in a display, constructor field, binding or return (lent as its
/// own type lends), or only read.
#[derive(Clone, Copy, PartialEq)]
enum Use {
    Write,
    View,
    Keep,
    Read,
}

impl Lower<'_, '_, '_> {
    /// The views each expression of statement `s` makes or reads, one list per evaluation:
    /// each condition of an `if` is its own, and so is the body of each lambda (4.3, #3079).
    pub(super) fn statement_loans(&self, s: &j::Stmt) -> Vec<Unit> {
        use j::StmtKind as K;
        let roots: Vec<(&j::Expr, Use)> = match &s.kind {
            K::Expr(e) | K::Assert(e) | K::Fail(e) | K::Become(e) => vec![(e, Use::Read)],
            K::Assign { value, .. } | K::Bind { value, .. } => vec![(value, Use::Keep)],
            K::Return(Some(e)) | K::Yield(e) => vec![(e, Use::Keep)],
            K::AugAssign { value, .. } => vec![(value, Use::Read)],
            K::If { arms, .. } => arms.iter().map(|(c, _)| (c, Use::Read)).collect(),
            K::While { cond, .. } => vec![(cond, Use::Read)],
            K::For { iter, .. } => vec![(iter, Use::Read)],
            K::Match { scrutinee, .. } => vec![(scrutinee, Use::Read)],
            _ => Vec::new(),
        };
        self.units(roots)
    }

    /// The names `es` may write: what they lend with `&`, pass with `become` or bind, and, if
    /// they call anything, each `var` parameter a lambda captures by reference (4.6).
    pub(super) fn may_write<'e>(
        &self,
        es: impl IntoIterator<Item = &'e j::Expr>,
    ) -> HashSet<String> {
        let es: Vec<&j::Expr> = es.into_iter().collect();
        let mut out = written_names(es.iter().copied());
        if !self.inout_captured.is_empty() {
            let mut calls = false;
            for e in &es {
                walk(e, &mut |x| calls |= matches!(x.kind, j::ExprKind::Call(..)));
            }
            if calls {
                out.extend(self.inout_captured.iter().cloned());
            }
        }
        out
    }

    /// The views a lambda's body makes or reads, with its parameters declared.
    pub(super) fn lambda_loans(&self, body: &j::Expr) -> Vec<Unit> {
        self.units(vec![(body, Use::Read)])
    }

    /// The binding that the marked name `s` stands for, if a block's binding hides it.
    fn hidden_local(&self, s: &str) -> Option<&Local> {
        let k = s.len() - plain(s).len();
        if k == 0 {
            return None;
        }
        self.scopes
            .iter()
            .rev()
            .flat_map(|b| b.iter().rev())
            .filter_map(|(n, p)| p.as_ref().filter(|_| n == plain(s)))
            .nth(k - 1)
    }

    /// The type of the binding `n`, a hidden one by its marked name included.
    fn holder_ty(&self, n: &str) -> Option<&Ty> {
        match self.hidden_local(n) {
            Some(l) => Some(&l.ty),
            None => self.locals.get(n).map(|l| &l.ty),
        }
    }

    /// Whether `s` is a parameter, a hidden one included: the name, marked once for each binding
    /// in scope that hides it, is the parameter only when no other binding of the name is in
    /// scope, so a local that hides the parameter is a local.
    pub(super) fn is_param(&self, s: &str) -> bool {
        let n = plain(s);
        let k = s.len() - n.len();
        self.sig.params.iter().any(|q| q.name == n)
            && self
                .scopes
                .iter()
                .flatten()
                .filter(|(b, p)| b == n && p.is_some())
                .count()
                == k
    }

    /// Whether `s` is a parameter the `from` clause names.
    pub(super) fn is_from(&self, s: &str) -> bool {
        self.is_param(s) && self.sig.from.iter().any(|f| f == plain(s))
    }

    /// The loans as they stand once the blocks opened deeper than `depth` end, as a jump out of
    /// them sees: each binding they made is gone, and what it hid is back (#3171 item 8).
    pub(super) fn loans_at(&self, depth: usize) -> HashMap<String, Vec<String>> {
        let mut out = self.borrows.clone();
        for (n, prev) in self.scopes[depth..]
            .iter()
            .rev()
            .flat_map(|s| s.iter().rev())
        {
            unhide(&mut out, n, prev.is_some());
        }
        out
    }

    fn units(&self, roots: Vec<(&j::Expr, Use)>) -> Vec<Unit> {
        let mut units = Vec::new();
        for (e, u) in roots {
            let (mut out, from) = (Vec::new(), units.len());
            self.loans(e, u, &mut Vec::new(), &mut out, &mut units);
            units.push((None, out));
            // A bound the evaluation may change proves no split, here or in its lambdas.
            let written = self.may_write([e]);
            for l in units[from..].iter_mut().flat_map(|(_, u)| u) {
                l.cut = l
                    .cut
                    .take()
                    .map(|c| c.settle(&written, |n| self.int_bound(n)));
            }
        }
        units
    }

    /// E402: two views of one statement over one source, one of them lent for writing (4.5:
    /// "the law of exclusivity applies to views as to `inout` places"). Reported at the later
    /// one, unless a check of the call already reported there.
    pub(super) fn report_loans(&mut self, units: Vec<Unit>) {
        for (lambda, loans) in units {
            // A pending lambda is checked where its first call lowers it, with the types of
            // that call's arguments; one never called is never made, so it makes no view.
            let pending = |b: Span| {
                self.pending
                    .values()
                    .any(|(_, v)| matches!(&v.kind, j::ExprKind::Lambda(_, x) if x.span == b))
            };
            if lambda.is_some_and(|b| self.typed_lambdas.contains(&b) || pending(b)) {
                continue;
            }
            for (j, b) in loans.iter().enumerate() {
                let clash = loans[..j].iter().find_map(|a| {
                    if !(a.write || b.write) || !a.together(b) {
                        return None;
                    }
                    b.from
                        .iter()
                        .find(|s| {
                            temporary_at(s).is_none() && !is_part_mark(s) && a.from.contains(s)
                        })
                        .map(|s| (a, s.clone()))
                });
                let Some((a, n)) = clash else {
                    continue;
                };
                let (other, other_whole) = (a.at, a.whole);
                // One break, one report: a check of the call or of the source may have
                // reported it at either view already.
                let seen = self.cx.diags.iter().any(|d| {
                    d.code == "E402" && (within(d.span, b.whole) || within(d.span, other_whole))
                });
                if seen {
                    continue;
                }
                if b.again {
                    self.err(
                        "E402",
                        b.at,
                        yan_diag::message("E402.comp_elements_overlap", &[("n", &n)]),
                    );
                    continue;
                }
                self.err(
                    "E402",
                    b.at,
                    yan_diag::message("E402.views_overlap", &[("n", &n)]),
                );
                self.cx
                    .label(other, &yan_diag::message("E402.label_other_view", &[]));
            }
        }
    }

    /// Adds to `out` the views `e` makes or reads, used as `u`, inside the conditional `arms`;
    /// a lambda's body goes to `units` on its own, since it runs at its own calls.
    fn loans(
        &self,
        e: &j::Expr,
        u: Use,
        arms: &mut Vec<(Span, bool)>,
        out: &mut Vec<Loan>,
        units: &mut Vec<Unit>,
    ) {
        use j::ExprKind as E;
        let part = self.part_lent(e);
        let mut push = |from: Vec<String>, write: bool, at: Span, arms: &[(Span, bool)]| {
            if !from.is_empty() {
                out.push(Loan {
                    from,
                    write,
                    at,
                    whole: at,
                    arms: arms.to_vec(),
                    cut: cut(e),
                    part: part.clone(),
                    again: false,
                });
            }
        };
        match &e.kind {
            E::Name(_) | E::Attr(..) | E::Index(..) | E::Slice(..) => {
                let held = self.view_place(e);
                if let Some(write) = held {
                    let write = match u {
                        Use::Write => true,
                        Use::Keep => write,
                        Use::View | Use::Read => false,
                    };
                    push(self.lent_by(e), write, e.span, arms);
                } else if u == Use::View && self.viewable(e) {
                    push(self.lent_by(e), false, e.span, arms);
                }
                // What the place's base and subscripts read; a view place counts once.
                match &e.kind {
                    E::Attr(b, ..) if held.is_none() => self.loans(b, Use::Read, arms, out, units),
                    E::Index(b, i) => {
                        if held.is_none() {
                            self.loans(b, Use::Read, arms, out, units);
                        }
                        self.loans(i, Use::Read, arms, out, units);
                    }
                    E::Slice(b, ix, _) => {
                        if held.is_none() && u != Use::View {
                            self.loans(b, Use::Read, arms, out, units);
                        }
                        for i in ix.iter().flatten() {
                            self.loans(i, Use::Read, arms, out, units);
                        }
                    }
                    _ => {}
                }
            }
            E::Call(f, args) => {
                let uses = match &f.kind {
                    E::Name(n) if matches!(n.as_str(), "Some" | "Ok" | "Err") => {
                        let k = if u == Use::Keep { Use::Keep } else { Use::Read };
                        vec![k; args.len()]
                    }
                    E::Name(n) => self.arg_uses(n, args),
                    E::Attr(b, m, _) if let Some(sig) = self.method_sig(b, m) => {
                        self.loans(b, Use::Read, arms, out, units);
                        let params = sig.params.iter().skip(1);
                        self.uses(
                            params.map(|p| (p.name.as_str(), &p.ty)).collect(),
                            false,
                            args,
                        )
                    }
                    _ => {
                        self.loans(f, Use::Read, arms, out, units);
                        vec![Use::Read; args.len()]
                    }
                };
                for (a, k) in args.iter().zip(uses) {
                    match &a.kind {
                        j::ArgKind::Ref(x) if k == Use::Write => {
                            let at = super::args::arg_span(a, x, true);
                            let end = (x.span.end_line, x.span.end_col)
                                .max((a.span.end_line, a.span.end_col));
                            out.push(Loan {
                                from: self.lent_by(x),
                                write: true,
                                at,
                                whole: Span {
                                    end_line: end.0,
                                    end_col: end.1,
                                    ..at
                                },
                                arms: arms.clone(),
                                cut: cut(x),
                                part: self.part_lent(x),
                                again: false,
                            });
                            self.subscripts(x, arms, out, units);
                        }
                        j::ArgKind::Ref(x) => self.subscripts(x, arms, out, units),
                        j::ArgKind::Expr(x) => self.loans(x, k, arms, out, units),
                        j::ArgKind::Become(x) => self.loans(x, Use::Read, arms, out, units),
                    }
                }
            }
            E::Tuple(xs) | E::List(xs) | E::Set(xs) => {
                for x in xs {
                    self.loans(x, Use::Keep, arms, out, units);
                }
            }
            E::Dict(kvs) => {
                for (k, v) in kvs {
                    self.loans(k, Use::Keep, arms, out, units);
                    self.loans(v, Use::Keep, arms, out, units);
                }
            }
            E::Comp {
                elem,
                value,
                iter,
                cond,
                ..
            } => {
                self.loans(iter, Use::Read, arms, out, units);
                if let Some(c) = cond {
                    self.loans(c, Use::Read, arms, out, units);
                }
                // Each element the result keeps a view in was made on another iteration, so
                // its loans stand twice: an element that lends its source for writing clashes
                // with the elements before it (#3164).
                for x in std::iter::once(&**elem).chain(value.as_deref()) {
                    let at = out.len();
                    self.loans(x, Use::Keep, arms, out, units);
                    let kept = self.sources(x).unwrap_or_default();
                    let again: Vec<Loan> = out[at..]
                        .iter()
                        .filter(|l| l.from.iter().any(|s| kept.contains(s)))
                        .map(|l| Loan {
                            again: true,
                            ..l.clone()
                        })
                        .collect();
                    out.extend(again);
                }
            }
            E::Cond { then, cond, els } => {
                self.loans(cond, Use::Read, arms, out, units);
                for (x, first) in [(then, true), (els, false)] {
                    arms.push((e.span, first));
                    self.loans(x, u, arms, out, units);
                    arms.pop();
                }
            }
            // `x else v`: `v` is evaluated only when `x` has failed and left nothing.
            E::Fallback(x, fb) => {
                arms.push((e.span, true));
                self.loans(x, u, arms, out, units);
                arms.pop();
                if let j::Fallback::Value(v) | j::Fallback::Bind(_, v) = &**fb {
                    arms.push((e.span, false));
                    self.loans(v, u, arms, out, units);
                    arms.pop();
                }
            }
            E::Try(x) => self.loans(x, u, arms, out, units),
            E::Lambda(_, body) => {
                let mut own = Vec::new();
                self.loans(body, Use::Read, &mut Vec::new(), &mut own, units);
                units.push((Some(body.span), own));
            }
            E::FStr { pieces, .. } => {
                for p in pieces {
                    if let j::FPiece::Expr(x, _) = p {
                        self.loans(x, Use::Read, arms, out, units);
                    }
                }
            }
            E::Unary(_, x) | E::Not(x) | E::Cast(x, _) | E::Reify(x) => {
                self.loans(x, Use::Read, arms, out, units)
            }
            // The right operand of `and` runs only when the left holds, and of `or` only when it
            // does not, so the optionals the left proves present are positions there (#3171).
            E::Binary(op @ ("and" | "or"), a, b) => {
                self.loans(a, Use::Read, arms, out, units);
                let from = out.len();
                self.loans(b, Use::Read, arms, out, units);
                let present: Vec<String> = self
                    .narrowings(a, *op == "and")
                    .into_iter()
                    .filter(|(_, t)| matches!(t, Ty::Int | Ty::BigInt | Ty::Fixed(_)))
                    .map(|(n, _)| n)
                    .collect();
                for c in out[from..].iter_mut().filter_map(|l| l.cut.as_mut()) {
                    c.present.extend(present.iter().cloned());
                }
            }
            E::Binary(_, a, b) | E::Compare(_, a, b) => {
                self.loans(a, Use::Read, arms, out, units);
                self.loans(b, Use::Read, arms, out, units);
            }
            _ => {}
        }
    }

    /// The subscripts of a place passed with `&`, which the call reads.
    fn subscripts(
        &self,
        x: &j::Expr,
        arms: &mut Vec<(Span, bool)>,
        out: &mut Vec<Loan>,
        units: &mut Vec<Unit>,
    ) {
        match &x.kind {
            j::ExprKind::Attr(b, ..) => self.subscripts(b, arms, out, units),
            j::ExprKind::Index(b, i) => {
                self.subscripts(b, arms, out, units);
                self.loans(i, Use::Read, arms, out, units);
            }
            j::ExprKind::Slice(b, ix, _) => {
                self.subscripts(b, arms, out, units);
                for i in ix.iter().flatten() {
                    self.loans(i, Use::Read, arms, out, units);
                }
            }
            _ => {}
        }
    }

    /// The fields of `callee` when it is a record or a variant of the module.
    fn ctor_fields(&self, callee: &str) -> Option<&Vec<crate::Field>> {
        self.g.records.get(callee).or_else(|| {
            let s = self.g.sums.get(self.g.variant_of.get(callee)?)?;
            s.iter().find(|(v, _)| v == callee).map(|(_, fs)| fs)
        })
    }

    /// How a call of `callee`, a function or constructor of the module, uses each of `args`:
    /// by the type of the parameter or field it is passed to. A std function only reads.
    fn arg_uses(&self, callee: &str, args: &[j::Arg]) -> Vec<Use> {
        let ctor = self.ctor_fields(callee);
        let params: Vec<(&str, &Ty)> = match (ctor, self.g.fns.get(callee)) {
            (Some(fs), _) => fs.iter().map(|f| (f.name.as_str(), &f.ty)).collect(),
            (None, Some(s)) => s.params.iter().map(|p| (p.name.as_str(), &p.ty)).collect(),
            (None, None) => return vec![Use::Read; args.len()],
        };
        self.uses(params, ctor.is_some(), args)
    }

    /// The signature of the user method `m` that `b.m(..)` calls, its receiver first: one of
    /// the receiver's type, or else a function of this module, as the call lowering finds them
    /// (17.2).
    fn method_sig(&self, b: &j::Expr, m: &str) -> Option<crate::Sig> {
        // A capability, sum type or std module is not a value: the call lowering resolves
        // `io.m(..)`, `S.v(..)` and `list.m(..)` before any function of this module (#3314).
        if let j::ExprKind::Name(n) = &b.kind
            && !self.value_bound(n)
        {
            let module = match n.as_str() {
                "re" => "regex",
                n => yan_hir::raise::TYPE_STATICS
                    .iter()
                    .find(|(t, _)| *t == n)
                    .map_or(n, |(_, m)| *m),
            };
            if self.sig.caps.contains(n)
                || self.handlers.contains(n)
                || n == "io"
                || self.g.qualified_variant(n, m).is_some()
                || self.std_module_names(module).is_some()
            {
                return None;
            }
        }
        let t = self.ty_of_local(b);
        if let Some(s) = t.as_ref().and_then(|t| self.trait_method(t, m)) {
            return Some(s);
        }
        let std_method = t
            .as_ref()
            .and_then(Ty::module)
            .is_some_and(|module| crate::stdlib::decl(&format!("std.{module}.{m}")).is_some());
        (!std_method).then(|| self.g.fns.get(m).cloned()).flatten()
    }

    /// The signature of the user method or function that `b.m(..)` calls ([`Self::method_sig`]),
    /// but not a std function of the prelude, which keeps its own signature (R1435).
    fn user_method_sig(&self, b: &j::Expr, m: &str) -> Option<crate::Sig> {
        let own = self
            .ty_of_local(b)
            .is_some_and(|t| self.trait_method(&t, m).is_some());
        self.method_sig(b, m)
            .filter(|_| own || !self.g.std_fns.contains(m))
    }

    /// How a call uses each of `args`, given the callee's parameters (or a constructor's
    /// fields, when `ctor`) in order.
    fn uses(&self, params: Vec<(&str, &Ty)>, ctor: bool, args: &[j::Arg]) -> Vec<Use> {
        let mut next = 0;
        args.iter()
            .map(|a| {
                let ty = match &a.name {
                    Some(n) => params.iter().find(|(p, _)| p == n).map(|(_, t)| *t),
                    None => {
                        next += 1;
                        params.get(next - 1).map(|(_, t)| *t)
                    }
                };
                match ty {
                    Some(Ty::MutView(_)) => Use::Write,
                    Some(Ty::View(_) | Ty::StrView) => Use::View,
                    Some(t) if ctor || self.g.views.holds_ty(t) => Use::Keep,
                    _ => Use::Read,
                }
            })
            .collect()
    }

    /// The parts of unpacked tuple values that the place `e` reaches, outer ones first, when the
    /// local at its root holds one part and nothing else: bound by the unpacking itself (`a, b
    /// = halves(&xs, k)`), by one nested in a part (`c, d = halves(&a, 1)`, #3171) or an alias
    /// of a local that still holds only that part (`c = a`), not through a local that holds
    /// another part (`c = a if f else b` may be either; after `c = a` and `a = b`, `a` is
    /// another part), and not stored into since (`holds_sources` drops the marks). Empty when
    /// none is known.
    fn part_lent(&self, e: &j::Expr) -> Vec<(String, String)> {
        let Some((n, _)) = root_name(e) else {
            return Vec::new();
        };
        let Some(from) = self.borrows.get(&n) else {
            return Vec::new();
        };
        let mut marks = from.iter().filter(|s| part_of(s).is_some());
        let (Some(mark), None) = (marks.next(), marks.next()) else {
            return Vec::new();
        };
        let outer: Vec<(&str, &str)> = from.iter().filter_map(|s| ancestor_of(s)).collect();
        let chain: Vec<(&str, &str)> = outer.iter().copied().chain(part_of(mark)).collect();
        // Each value is reached in one part only.
        let one_each = chain
            .iter()
            .all(|(v, k)| chain.iter().all(|(w, l)| v != w || k == l));
        let ours = |x: &str| x == mark || part_of(x).is_some_and(|p| outer.contains(&p));
        let other = |s: &String| {
            self.borrows
                .get(s)
                .is_some_and(|f| f.iter().any(|x| part_of(x).is_some() && !ours(x)))
        };
        // A local bound by the unpacking holds no local that holds the part; one that does is
        // an alias, which may reach only through such locals (`c = x if f else a` may be `x`).
        if !one_each || from.iter().any(other) || self.lies_in(from, ours) == Some(false) {
            return Vec::new();
        }
        chain
            .into_iter()
            .map(|(v, k)| (v.to_owned(), k.to_owned()))
            .collect()
    }

    /// Whether the place `e` is or holds a view, and if so whether a write can go through it:
    /// `Some(true)` for a `MutView` or a value that holds one.
    fn view_place(&self, e: &j::Expr) -> Option<bool> {
        if let j::ExprKind::Slice(b, ..) = &e.kind {
            return self.view_place(b);
        }
        if let j::ExprKind::Name(n) = &e.kind
            && (self.views.contains(n) || self.borrows.contains_key(n))
            && !self.is_ref_local(n)
        {
            let t = self.ty_of_local(e);
            return Some(t.is_some_and(|t| self.writes_through(&t, 0)));
        }
        let t = self.ty_of_local(e)?;
        if matches!(t, Ty::Coll("Ref", _)) || !self.g.views.holds_ty(&t) {
            return None;
        }
        Some(self.writes_through(&t, 0))
    }

    /// Whether a value of type `t` is or holds a `MutView`.
    fn writes_through(&self, t: &Ty, depth: usize) -> bool {
        let fields = |r: &str| {
            depth < 4
                && self
                    .g
                    .records
                    .get(r)
                    .into_iter()
                    .flatten()
                    .chain(
                        self.g
                            .sums
                            .get(r)
                            .into_iter()
                            .flatten()
                            .flat_map(|(_, fs)| fs),
                    )
                    .any(|f| self.writes_through(&f.ty, depth + 1))
        };
        match t {
            Ty::MutView(_) => true,
            Ty::List(e) | Ty::Set(e) | Ty::Option(e) => self.writes_through(e, depth),
            Ty::Dict(k, v) | Ty::Result(k, v) => {
                self.writes_through(k, depth) || self.writes_through(v, depth)
            }
            Ty::Tuple(ts) => ts.iter().any(|t| self.writes_through(t, depth)),
            Ty::Data(r) | Ty::Inst(r, _) => fields(r),
            _ => false,
        }
    }

    /// Whether the place `e` is an owned list, `str` or `bytes`, which a `View` or `StrView`
    /// parameter views where it stands.
    fn viewable(&self, e: &j::Expr) -> bool {
        let base = match &e.kind {
            j::ExprKind::Slice(b, ..) => b,
            _ => e,
        };
        matches!(
            self.ty_of_local(base),
            Some(Ty::List(_) | Ty::Str | Ty::Coll("bytes", _))
        )
    }
}

/// Each parameter of `sig` with the argument a call passes it: `recv` at the first parameter,
/// then the positional arguments in order and the named ones by name.
fn call_pairs<'s, 'e>(
    sig: &'s Sig,
    recv: Option<&'e j::Expr>,
    args: &'e [j::Arg],
) -> Vec<(&'s crate::P, &'e j::Expr)> {
    let mut out = Vec::new();
    let mut rest = sig.params.iter();
    if let Some(r) = recv
        && let Some(p) = rest.next()
    {
        out.push((p, r));
    }
    let positional: Vec<&crate::P> = rest.collect();
    let mut k = 0;
    for a in args {
        let (j::ArgKind::Expr(x) | j::ArgKind::Ref(x)) = &a.kind else {
            continue;
        };
        let p = match &a.name {
            Some(n) => sig.params.iter().find(|p| &p.name == n),
            None => {
                k += 1;
                positional.get(k - 1).copied()
            }
        };
        if let Some(p) = p {
            out.push((p, x));
        }
    }
    out
}

/// Whether `e` calls anything, so lowering it can change what it borrows.
pub(super) fn has_call(e: &j::Expr) -> bool {
    let mut found = false;
    walk(e, &mut |x| found |= matches!(x.kind, j::ExprKind::Call(..)));
    found
}

/// Whether `body` reads the name `n`.
fn reads(body: &j::Expr, n: &str) -> bool {
    let mut found = false;
    walk(body, &mut |x| {
        found |= matches!(&x.kind, j::ExprKind::Name(y) if y == n);
    });
    found
}

/// `into` joined with `more`, the loans of another path that reaches the same point (#3361): a
/// binding borrows each source it borrows on either path. A part mark is a certificate that the
/// binding views only that part, so it stays only when every path that holds the binding holds
/// the mark; a binding with no loans on a path views nothing there and certifies nothing.
pub(super) fn join_loans(
    into: &mut HashMap<String, Vec<String>>,
    more: &HashMap<String, Vec<String>>,
) {
    for (n, from) in more {
        let Some(to) = into.get_mut(n) else {
            into.insert(n.clone(), from.clone());
            continue;
        };
        to.retain(|s| !is_part_mark(s) || from.contains(s));
        for s in from {
            if !is_part_mark(s) && !to.contains(s) {
                to.push(s.clone());
            }
        }
    }
}

/// Every binding of `n` and what it borrows, with the record of each, steps one hiding deeper:
/// a new binding of `n` hides the one in scope until its block ends, and a view of the hidden
/// binding no longer lends from the name, whose writes now reach the new binding (#3171 items 6
/// and 8). [`unhide`] undoes it.
pub(super) fn hide(loans: &mut HashMap<String, Vec<String>>, n: &str) {
    shift(loans, n, |s| s.insert(0, SHADOWED));
}

/// The binding of `n` that a block's binding hid is in scope again in `loans`, with what it
/// borrowed; the block's binding's record ends with it. `hid` is whether it hid one.
pub(super) fn unhide(loans: &mut HashMap<String, Vec<String>>, n: &str, hid: bool) {
    loans.remove(n);
    if hid {
        shift(loans, n, |s| {
            if s.starts_with(SHADOWED) {
                s.remove(0);
            }
        });
    }
}

/// Applies `f` to each name of a binding of `n` in `loans`, as a holder and as a source.
fn shift(loans: &mut HashMap<String, Vec<String>>, n: &str, f: impl Fn(&mut String)) {
    for s in loans.values_mut().flatten() {
        if plain(s) == n {
            f(s);
        }
    }
    let keys: Vec<String> = loans.keys().filter(|k| plain(k) == n).cloned().collect();
    let moved: Vec<(String, Vec<String>)> = keys
        .into_iter()
        .filter_map(|k| loans.remove_entry(&k))
        .collect();
    for (mut k, v) in moved {
        f(&mut k);
        loans.insert(k, v);
    }
}

/// Adds each of `more` to `from`, once.
fn add_all(from: &mut Option<Vec<String>>, more: Option<Vec<String>>) {
    for s in more.unwrap_or_default() {
        let f = from.get_or_insert_with(Vec::new);
        if !f.contains(&s) {
            f.push(s);
        }
    }
}

/// Whether type `t` holds a closure other than through a declared record or sum's field: the
/// callee checks a declared holder it returns or stores (R1416), not a closure it is handed.
fn bare_fn(t: &Ty) -> bool {
    match t {
        Ty::Fn(..) => true,
        Ty::List(e) | Ty::Set(e) | Ty::Option(e) => bare_fn(e),
        Ty::Dict(a, b) | Ty::Result(a, b) => bare_fn(a) || bare_fn(b),
        Ty::Tuple(ts) | Ty::Union(ts) | Ty::Coll(_, ts) | Ty::Inst(_, ts) => ts.iter().any(bare_fn),
        _ => false,
    }
}

/// Whether type `t` hands out values of the type parameter `p`: it is `p`, holds it, or is a
/// closure that returns one. The types a closure takes are not what it holds.
fn yields(t: &Ty, p: &str) -> bool {
    match t {
        Ty::Param(n) => n == p,
        Ty::Fn(_, _, r) => yields(r, p),
        Ty::List(e) | Ty::View(e) | Ty::MutView(e) | Ty::Set(e) | Ty::Option(e) => yields(e, p),
        Ty::Dict(a, b) | Ty::Result(a, b) => yields(a, p) || yields(b, p),
        Ty::Tuple(ts) | Ty::Union(ts) | Ty::Coll(_, ts) | Ty::Inst(_, ts) => {
            ts.iter().any(|t| yields(t, p))
        }
        _ => false,
    }
}

/// Whether a parameter of type `p` of `sig` can pass what its argument borrows into a value of
/// type `to` while its own type does not show it (#3299). A closure's type does not say what it
/// captured, and a type parameter's does not say what it stands for, so the callee is checked
/// without either. A closure reaches a value that holds a closure or a view (it may be the
/// value, or return one); a value of a type parameter reaches a value that holds a closure
/// (which may capture it) or whose type mentions the parameter.
fn passes_into(h: &crate::views::Holders, sig: &Sig, p: &Ty, to: &Ty) -> bool {
    let generic = sig.tparams.iter().any(|(n, _)| p.mentions(n));
    bare_fn(p) && h.carries(to)
        || generic && h.carries_fn(to)
        || sig
            .tparams
            .iter()
            .any(|(n, _)| yields(p, n) && to.mentions(n))
}

/// The type at which the wrapper `f` (`Some`, `Ok` or `Err`) holds its value where a value of
/// type `ty` is expected.
fn held_at<'t>(f: &j::Expr, ty: &'t Ty) -> Option<&'t Ty> {
    let j::ExprKind::Name(n) = &f.kind else {
        return None;
    };
    match (n.as_str(), ty) {
        ("Some", Ty::Option(t)) | ("Ok", Ty::Result(t, _)) | ("Err", Ty::Result(_, t)) => Some(t),
        _ => None,
    }
}

/// Whether `s` lies inside `outer`.
fn within(s: Span, outer: Span) -> bool {
    (s.line, s.col) >= (outer.line, outer.col)
        && (s.end_line, s.end_col) <= (outer.end_line, outer.end_col)
}

/// The run `e` cuts, when it is a slice without a step of a name or field path whose bounds
/// are names or literals.
pub(super) fn cut(e: &j::Expr) -> Option<Cut> {
    let j::ExprKind::Slice(b, [lo, hi, None], _) = &e.kind else {
        return None;
    };
    fn place(e: &j::Expr) -> Option<String> {
        match &e.kind {
            j::ExprKind::Name(n) => Some(n.clone()),
            j::ExprKind::Attr(b, f, _) => Some(format!("{}.{f}", place(b)?)),
            _ => None,
        }
    }
    fn bound(e: &Option<Box<j::Expr>>) -> Option<Option<String>> {
        match e.as_deref().map(|e| &e.kind) {
            None => Some(None),
            Some(j::ExprKind::Name(n)) => Some(Some(n.clone())),
            Some(j::ExprKind::Lit(j::Lit::Int(t))) => Some(Some(format!("{LITERAL}{t}"))),
            _ => None,
        }
    }
    let (lo, hi) = (bound(lo)?, bound(hi)?);
    let lit = |b: &Option<String>| b.as_deref().is_none_or(is_literal);
    Some(Cut {
        base: place(b)?,
        fixed: (lit(&lo), lit(&hi)),
        lo,
        hi,
        present: Vec::new(),
    })
}

/// The mark that starts a literal bound of a [`Cut`], so no name reads as one.
const LITERAL: char = '\u{3}';

/// Whether the bound `b` of a [`Cut`] is a literal.
fn is_literal(b: &str) -> bool {
    b.starts_with(LITERAL)
}

/// The locals whose value evaluating `es` may change or rebind between two of its reads: the
/// root of a place lent with `&` (an `inout` or `MutView` argument, `reset(&k)`), of a method's
/// receiver (a `var self` method writes it) or of a value passed with `become`, and a name a
/// comprehension or fallback binds over part of the statement. A slice bound that one of them
/// names may hold two values in one statement (#3079). A lambda's parameters bind only in its
/// body, whose views are checked on their own.
pub(super) fn written_names<'e>(es: impl IntoIterator<Item = &'e j::Expr>) -> HashSet<String> {
    let mut out = HashSet::new();
    for e in es {
        walk(e, &mut |x| match &x.kind {
            j::ExprKind::Call(f, args) => {
                if let j::ExprKind::Attr(r, ..) = &f.kind
                    && let Some((n, _)) = root_name(r)
                {
                    out.insert(n);
                }
                out.extend(args_written(args));
            }
            j::ExprKind::Comp { target, .. } => out.extend(target.iter().cloned()),
            j::ExprKind::Fallback(_, fb) => {
                if let j::Fallback::Bind(n, _) = &**fb {
                    out.insert(n.clone());
                }
            }
            _ => {}
        });
    }
    out
}

/// Adds to `out` each of `inout` that a lambda in `stmts` names, so captures by reference.
pub(in crate::lower) fn inout_captures(
    stmts: &[j::Stmt],
    inout: &HashSet<String>,
    out: &mut HashSet<String>,
) {
    for s in stmts {
        for e in crate::lower::stmt_exprs(s) {
            walk(e, &mut |x| {
                if let j::ExprKind::Lambda(ps, body) = &x.kind {
                    walk(body, &mut |y| {
                        if let j::ExprKind::Name(n) = &y.kind
                            && inout.contains(n)
                            && !ps.contains(n)
                        {
                            out.insert(n.clone());
                        }
                    });
                }
            });
        }
        for b in crate::lower::sub_blocks(s) {
            inout_captures(b, inout, out);
        }
    }
}

/// The roots of the arguments of `args` lent with `&` or passed with `become`.
pub(super) fn args_written(args: &[j::Arg]) -> impl Iterator<Item = String> + '_ {
    args.iter().filter_map(|a| match &a.kind {
        j::ArgKind::Ref(x) | j::ArgKind::Become(x) => root_name(x).map(|(n, _)| n),
        j::ArgKind::Expr(_) => None,
    })
}

/// What a statement does to a view's source, for E402's message.
#[derive(Clone, Copy)]
pub(super) enum Access {
    Assign,
    Write,
    Move,
}

/// The local at the root of a place (`x`, `x.f`, `x[i].g`) and where that name is read.
pub(super) fn root_name(e: &j::Expr) -> Option<(String, Span)> {
    match &e.kind {
        j::ExprKind::Name(n) => Some((n.clone(), e.span)),
        j::ExprKind::Attr(b, ..) | j::ExprKind::Index(b, _) | j::ExprKind::Slice(b, ..) => {
            root_name(b)
        }
        _ => None,
    }
}

/// Each part of the target `t`, a nested tuple target or one place, borrowing `from`.
fn every_part(t: &j::Expr, from: Option<Vec<String>>) -> Vec<Unpacked> {
    match &t.kind {
        j::ExprKind::Tuple(ts) => ts
            .iter()
            .flat_map(|t| every_part(t, from.clone()))
            .collect(),
        _ => vec![(t.clone(), from)],
    }
}

/// A part of an unpacking target, and what it borrows once assigned.
pub(super) type Unpacked = (j::Expr, Option<Vec<String>>);

/// Who a call's result borrows from: parameter or field names by position, and those lent.
struct Lent {
    positional: Vec<String>,
    lent: Vec<String>,
}

/// Whether a value passed where `ty` is expected is viewed, not held: a view, or an `Option` of
/// one. A call's result there is a temporary unless the call borrows.
fn viewed_at(ty: &Ty) -> bool {
    match ty {
        Ty::View(_) | Ty::MutView(_) | Ty::StrView => true,
        Ty::Option(t) => viewed_at(t),
        _ => false,
    }
}

/// Whether `e` makes a new value that is no place: it lives only until the end of its
/// statement, so a view of it may not be kept (4.5). A string literal is static, and a name,
/// field, element or slice is a place.
fn temporary(e: &j::Expr) -> bool {
    matches!(
        e.kind,
        j::ExprKind::Call(..)
            | j::ExprKind::List(_)
            | j::ExprKind::Set(_)
            | j::ExprKind::Dict(_)
            | j::ExprKind::Tuple(_)
            | j::ExprKind::Comp { .. }
            | j::ExprKind::FStr { .. }
            | j::ExprKind::Binary(..)
            | j::ExprKind::Unary(..)
    )
}
