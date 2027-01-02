//! `let t = d[k]` of a dict takes a copy of the value, which the statements after it may keep or
//! change. Where they only read it, and nothing changes the dict meanwhile, `t` is the value
//! where the dict keeps it, as `xs[i]` of a list is: `let t: V = d[key k: K]` (RFC 0280). So
//! `i in d[k]`, `len(d[k])` and `d[k][i]` read one value and copy none (#5232).
//!
//! The pass runs once the types are known, since it leaves a copy whose drop can be seen.

use super::*;

#[cfg(test)]
#[path = "entry_tests.rs"]
mod tests;

/// `m` with its copies of dict values that are only read taken out, or `None` when it has none.
pub(crate) fn entries(m: &Module) -> Option<Module> {
    let (out, _, changed) = walked(m, true);
    changed.then_some(out)
}

impl Fuse<'_> {
    /// Makes the copy that the statement at `i` binds the value in its dict.
    pub(super) fn entry(&mut self, b: &mut Block, i: usize, scope: &Scope) -> bool {
        let Some((t, ty, place)) = copied(&b.stmts[i]) else {
            return false;
        };
        if self.ctors.is_copy(ty)
            || !self.unseen(ty)
            || !self.only_read(t, &place.root, &b.stmts[i + 1..], scope)
        {
            return false;
        }
        if let StmtKind::Let { rhs, .. } = &mut b.stmts[i].kind {
            *rhs = Rhs::Proj(place);
        }
        true
    }

    /// Whether the statements `rest` only read `t`, a value in the dict `d`, and change neither
    /// `d` nor what holds it before they last read `t` or a part of it.
    fn only_read(&self, t: &Name, d: &Name, rest: &[Stmt], scope: &Scope) -> bool {
        let Some(mut held) = held_by(d, scope) else {
            return false;
        };
        let mut types = HashMap::new();
        rest.iter().for_each(|s| declared(s, &mut types));
        let type_of = |n: &Name| types.get(n).copied().or(scope.0.get(n)?.ty.as_ref());
        let mut parts = HashSet::from([t.clone()]);
        // What a loop assigns is read above the assignment too.
        loop {
            let n = parts.len();
            rest.iter()
                .for_each(|s| self.add_parts(s, &type_of, &mut parts));
            if parts.len() == n {
                break;
            }
        }
        let end = rest.iter().rposition(|s| says(s, &parts));
        held.extend(parts.iter().cloned());
        rest[..end.map_or(0, |k| k + 1)].iter().all(|s| {
            let (mut changed, mut bound) = (HashSet::new(), Vec::new());
            changes(s, &mut changed);
            bound_in(s, self.ctors.variants(), &mut bound);
            let again = |n: &Name| n == t || (held.contains(n) && !parts.contains(n));
            changed.is_disjoint(&held) && !bound.iter().any(again) && !takes(s, &parts)
        })
    }

    /// Adds the names that `s` gives a part of one of `parts`, or a view into one.
    fn add_parts<'t>(
        &self,
        s: &Stmt,
        type_of: &dyn Fn(&Name) -> Option<&'t Type>,
        parts: &mut HashSet<Name>,
    ) {
        let part = |ty: Option<&Type>, rhs: &Rhs| match (rhs, ty) {
            (_, Some(ty)) if self.ctors.is_copy(ty) && !self.shows(ty) => false,
            (Rhs::Proj(p), _) => parts.contains(&p.root),
            (Rhs::Atom(Atom::Name(n, _)), _) => parts.contains(n),
            (_, ty) => ty.is_none_or(|t| self.shows(t)) && says(s, parts),
        };
        let mut more = Vec::new();
        let mut bind = |p: &Pat, ty: Option<&Type>, site| match ty {
            Some(ty) => bindings::bind(self.m, p, ty, site, &mut |n, t| {
                if !self.ctors.is_copy(t) || self.shows(t) {
                    more.push(n.clone());
                }
            }),
            None => crate::unshadow::binders(p, false, self.ctors.variants(), &mut more),
        };
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } if part(Some(ty), rhs) => {
                bind(pat, Some(ty), Site::Let);
            }
            StmtKind::Assign { place, rhs, .. } if part(type_of(&place.root), rhs) => {
                more.push(place.root.clone());
            }
            StmtKind::Match {
                scrutinee: Atom::Name(n, _),
                arms,
            } if parts.contains(n) => {
                (arms.iter()).for_each(|(p, _)| bind(p, type_of(n), Site::Test));
            }
            _ => {}
        }
        parts.extend(more);
        for b in bindings::children(s) {
            (b.stmts.iter()).for_each(|s| self.add_parts(s, type_of, parts));
        }
    }

    /// Whether a `t` may show a part of another value: a view, a closure, or what holds one.
    fn shows(&self, t: &Type) -> bool {
        self.ctors.is_view(t) || !self.value(t, &mut HashSet::new()) || holds_view(t)
    }
}

/// A `View` or a `StrView` anywhere in the arguments of `t`.
fn holds_view(t: &Type) -> bool {
    match t {
        Type::Named(n) => {
            matches!(&n.path[..], [v] if matches!(&v[..], "View" | "StrView"))
                || (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if holds_view(t)))
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(holds_view),
        Type::Refined { ty, .. } => holds_view(ty),
        Type::Fn(_) | Type::Dyn(_) => true,
    }
}

/// `d` and the names whose values hold it, or `None` where one of them is not known.
fn held_by(d: &Name, scope: &Scope) -> Option<HashSet<Name>> {
    let mut out = HashSet::new();
    let mut todo = vec![d.clone()];
    while let Some(n) = todo.pop() {
        let of = &scope.0.get(&n)?.of;
        todo.extend(of.iter().filter(|o| !out.contains(*o)).cloned());
        out.insert(n);
    }
    Some(out)
}

/// The type of each local that `s` binds with a plain `let`.
fn declared<'s>(s: &'s Stmt, out: &mut HashMap<&'s Name, &'s Type>) {
    if let StmtKind::Let {
        pat: Pat::Bind(n),
        ty,
        ..
    } = &s.kind
    {
        out.insert(n, ty);
    }
    for b in bindings::children(s) {
        b.stmts.iter().for_each(|s| declared(s, out));
    }
}

/// Whether `s` reads one of `names`.
fn says(s: &Stmt, names: &HashSet<Name>) -> bool {
    let mut found = false;
    yan_core::reads::names(s, &mut |n| found |= names.contains(n));
    found
}

/// Whether `s` may keep one of `parts` past the statements it is in, or read one where the order
/// of the reads and writes is not that of the statements.
fn takes(s: &Stmt, parts: &HashSet<Name>) -> bool {
    let here = match &s.kind {
        StmtKind::Par { .. } | StmtKind::Unsafe(_) | StmtKind::Asm { .. } => says(s, parts),
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            matches!(rhs, Rhs::Closure(_)) && says(s, parts)
        }
        _ => false,
    };
    here || own::consumed(&s.kind).iter().any(|n| parts.contains(*n))
        || (bindings::children(s).iter()).any(|b| b.stmts.iter().any(|s| takes(s, parts)))
}

/// `let t: V = std.dict.index[K, V](let d, let k)`, as `t`, `V` and the place `d[key k: K]`.
fn copied(s: &Stmt) -> Option<(&Name, &Type, Place)> {
    let StmtKind::Let {
        mutable: false,
        pat: Pat::Bind(t),
        ty,
        rhs: Rhs::Call(c),
        ..
    } = &s.kind
    else {
        return None;
    };
    let index = ["std.dict.index", "std.collections.sorted_dict.index"];
    let (true, [TArg::Type(kt), _], [d, k]) = (
        index.contains(&&c.path.join(".")[..]),
        &c.targs[..],
        &c.args[..],
    ) else {
        return None;
    };
    let (Arg::Value(Conv::Let, Atom::Name(d, at), _), Arg::Value(Conv::Let, k, _)) = (d, k) else {
        return None;
    };
    let mut place = whole(d, *at);
    place.projs.push(Proj::Entry(k.clone(), kt.clone()));
    Some((t, ty, place))
}
