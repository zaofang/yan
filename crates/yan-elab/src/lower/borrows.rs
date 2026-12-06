//! What a local view or `Ref` borrows from (4.5, 4.7): the escape check of a returned view
//! (E414) and the exclusivity of `r.set(v)` against a live `r.get()` view (E402, R1002).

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

    /// What a view-holding `e` borrows from, transitively; `None` if it borrows nothing known.
    pub(super) fn sources(&self, e: &j::Expr) -> Option<Vec<String>> {
        let out = match &e.kind {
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
                let mut out = self.sources(x).unwrap_or_default();
                if let j::Fallback::Value(v) | j::Fallback::Bind(_, v) = &**fb {
                    out.extend(self.sources(v).unwrap_or_default());
                }
                out
            }
            j::ExprKind::Cond { then, els, .. } => {
                let mut out = self.sources(then).unwrap_or_default();
                out.extend(self.sources(els).unwrap_or_default());
                out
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
            j::ExprKind::Call(f, args) => match &f.kind {
                j::ExprKind::Attr(recv, m, _) => {
                    let j::ExprKind::Name(y) = &recv.kind else {
                        return None;
                    };
                    let module = self.ty_of_local(recv).as_ref().and_then(Ty::module)?;
                    let d = crate::stdlib::decl(&format!("std.{module}.{m}"))?;
                    let from_self = d
                        .def
                        .ret
                        .as_ref()
                        .is_some_and(|r| r.from.iter().any(|f| f == "self"));
                    return from_self.then(|| self.chain(y));
                }
                j::ExprKind::Name(callee) => {
                    let lent = self.lent_params(callee)?;
                    let mut out = Vec::new();
                    for (k, a) in args.iter().enumerate() {
                        let p = a.name.clone().or_else(|| lent.positional.get(k).cloned());
                        if let (Some(p), j::ArgKind::Expr(x) | j::ArgKind::Ref(x)) = (p, &a.kind)
                            && lent.lent.contains(&p)
                        {
                            out.extend(self.lent_by(x));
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

    /// A `var` std method stores each argument it takes (`xs.append(v)`, `d.insert(k, v)`) in
    /// its receiver, which outlives the statement: an argument that borrows a temporary, or a
    /// temporary taken where a view is expected, is E414 at the temporary (4.5, #3000).
    pub(super) fn note_store(&mut self, recv: &j::Expr, args: &[j::Arg], params: &[(bool, Ty)]) {
        let Some(n) = super::root(recv) else {
            return;
        };
        let n = n.to_owned();
        for (a, (take, pt)) in args.iter().zip(params) {
            let j::ArgKind::Expr(x) = &a.kind else {
                continue;
            };
            if !take || a.name.is_some() {
                continue;
            }
            let mut from = self.sources(x).unwrap_or_default();
            if matches!(pt, Ty::View(_) | Ty::MutView(_) | Ty::StrView) && temporary(x) {
                from.push(temporary_source(x.span));
            }
            self.keeps_temporary(&n, &from);
        }
    }

    /// A value stored in a field or element of a local (`r.f = v`, `xs[i] = v`) outlives the
    /// statement too: a temporary it borrows is E414.
    pub(super) fn note_place_store(&mut self, place: &j::Expr, from: Option<Vec<String>>) {
        if let (Some(n), Some(from)) = (super::root(place), from) {
            let n = n.to_owned();
            self.keeps_temporary(&n, &from);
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

    /// `x` and everything it borrows from.
    fn chain(&self, x: &str) -> Vec<String> {
        let mut out = vec![x.to_owned()];
        out.extend(self.borrows.get(x).into_iter().flatten().cloned());
        out
    }

    fn is_ref_local(&self, n: &str) -> bool {
        self.locals
            .get(n)
            .is_some_and(|l| matches!(l.ty, Ty::Coll("Ref", _)))
    }

    /// The first of `sources` that is a local ending with the function, not a parameter.
    pub(super) fn root_of(&self, sources: &[String]) -> Option<String> {
        sources
            .iter()
            .find(|n| {
                !self.borrows.contains_key(*n) && !self.sig.params.iter().any(|q| q.name == **n)
            })
            .cloned()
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
                .filter(|n| self.is_ref_local(n) || self.sig.params.iter().any(|q| q.name == *n))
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
                yan_diag::message("E402.set_writes_target", &[("r", r), ("v", &v)]),
            );
            self.cx
                .label(later, &yan_diag::message("E402.label_view_used_here", &[]));
        }
    }

    /// The first read of `v` after the read starting at `from`, skipping reads inside `within`.
    fn use_after(&self, v: &str, from: Span, within: Span) -> Option<Span> {
        let inside = |s: Span| {
            (s.line, s.col) >= (within.line, within.col)
                && (s.end_line, s.end_col) <= (within.end_line, within.end_col)
        };
        let mut seen = HashSet::new();
        let mut at = from;
        while let Some(u) = self.next_use(v, at) {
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

/// Who a call's result borrows from: parameter or field names by position, and those lent.
struct Lent {
    positional: Vec<String>,
    lent: Vec<String>,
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
