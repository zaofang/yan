//! Tuple targets as yan-elab expands them, raised back to `a, b = v` (Law 1, 16.5).

use super::*;

/// The name a discarded component stands for in [`destructured`]'s result.
const DISCARD: &str = "_";

/// `a, b = v` as elaboration expands it: temporaries for `v._0`, `v._1`, ..., then one
/// binding per name, or `let _ = t` for a discarded component (8.1, 4.2, #2693). Returns the
/// names, `_` for a discard, and how many statements that took.
pub(super) fn destructured(v: &str, ss: &[y::Stmt]) -> (Vec<String>, usize) {
    // The `i`th temporary reads component `_i`: elaboration reads every component, in order,
    // and copies one it may not move out of (a `let` parameter's, #2705).
    let field_of = |(i, s): (usize, &y::Stmt)| match &s.kind {
        y::StmtKind::Let {
            pat: y::Pat::Bind(t),
            rhs: y::Rhs::Proj(p) | y::Rhs::Copy(p),
            ..
        } if generated(t)
            && p.root == v
            && matches!(p.projs.as_slice(), [y::Proj::Field(f, _)] if *f == format!("_{i}")) =>
        {
            Some(t.clone())
        }
        _ => None,
    };
    let temps: Vec<String> = ss.iter().enumerate().map_while(field_of).collect();
    let n = temps.len();
    let names: Option<Vec<String>> = temps
        .iter()
        .zip(ss.get(n..2 * n).unwrap_or_default())
        .map(|(t, s)| {
            let y::StmtKind::Let { pat, rhs, .. } = &s.kind else {
                return None;
            };
            let reads = read_whole(rhs) == Some(t.as_str());
            match pat {
                y::Pat::Bind(b) if reads => Some(b.clone()),
                y::Pat::Wild if reads => Some(DISCARD.to_owned()),
                _ => None,
            }
        })
        .collect();
    match names {
        Some(ns) if n > 0 && ns.len() == n => (ns, 2 * n),
        _ => (Vec::new(), 0),
    }
}

/// The local a right-hand side reads whole: `t`, or `move t` for a value that is not copy
/// (elaboration moves it). One test for every raise of a stored temporary (#2704).
pub(super) fn read_whole(rhs: &y::Rhs) -> Option<&str> {
    match rhs {
        y::Rhs::Atom(y::Atom::Name(a, _)) => Some(a),
        y::Rhs::Move(p) if p.projs.is_empty() => Some(&p.root),
        _ => None,
    }
}

/// The tuple target `a, _, c` for [`destructured`]'s names: a discard is the `_` target, never a
/// name (#2695).
pub(super) fn tuple_target(names: &[String]) -> Expr {
    e(ExprKind::Tuple(
        names
            .iter()
            .map(|n| match n.as_str() {
                DISCARD => e(ExprKind::Wild),
                n => name(n),
            })
            .collect(),
    ))
}

impl Fold<'_> {
    /// The types of [`destructured`]'s names, from the bindings that follow its temporaries.
    pub(super) fn learn_types(&mut self, names: &[String], binds: &[y::Stmt]) {
        for (b, s) in names.iter().zip(binds).filter(|(b, _)| *b != DISCARD) {
            if let y::StmtKind::Let { ty, .. } = &s.kind {
                self.types.insert(b.clone(), ty.clone());
            }
        }
    }

    /// `a, b = t` of a tuple `t` the author named (a local or a parameter, #2705): elaboration
    /// reads `t._0`, `t._1`, ... into temporaries and binds the names from them, the run
    /// [`destructured`] matches with `t` as its root. Returns the statements consumed.
    pub(super) fn unpacked_local(
        &mut self,
        ss: &[y::Stmt],
        out: &mut Vec<Stmt>,
    ) -> R<Option<usize>> {
        let Some(y::StmtKind::Let {
            pat: y::Pat::Bind(t),
            rhs: y::Rhs::Proj(p) | y::Rhs::Copy(p),
            ..
        }) = ss.first().map(|s| &s.kind)
        else {
            return Ok(None);
        };
        // A marked group is `a, b = t[0], t[1]` as written, which `parallel` raises.
        if !generated(t)
            || generated(&p.root)
            || self.marks.stmt_mark(&ss[0], &Mark::Parallel).is_some()
        {
            return Ok(None);
        }
        let (names, k) = destructured(&p.root, ss);
        let n = names.len();
        // Each temporary is read once, by a binding of a name the author wrote; a temporary
        // bound from one is a snapshot of `a, b = t[0], t[1]`, not this expansion.
        let once = ss[..n].iter().all(|s| {
            matches!(&s.kind, y::StmtKind::Let { pat: y::Pat::Bind(t), .. } if self.uses(t) == 1)
        });
        if n == 0 || !once || names.iter().any(|b| generated(b)) {
            return Ok(None);
        }
        self.learn_types(&names, &ss[n..k]);
        let value = self.atom(&y::Atom::Name(p.root.clone(), p.root_span))?;
        out.push(stmt(StmtKind::Assign {
            target: tuple_target(&names),
            ty: None,
            value,
        }));
        Ok(Some(k))
    }
}
