//! `match` patterns back to class patterns (#2807, #2839). Yan Core names every field of a
//! constructor pattern and keeps the written order, so a field prints by position only where
//! that position names it: a field the source wrote `f=p` carries a `Keyword` mark (R839), and a
//! field out of its declared place prints by keyword whatever the marks say, since printing it by
//! position would bind another field. A payload-less variant written `case A:` carries
//! `Lenient("N25")` on the arm's pattern and prints without parentheses.

use super::*;

/// The fields of each record and variant `m` declares, in declared order, by the path a pattern
/// names it with: a record by its path, a variant by its name and by `Sum.Variant`. A variant name
/// two sums declare is left out, so its order is not known.
pub(super) fn shapes(m: &y::Module) -> HashMap<String, Vec<String>> {
    let names = |fs: &[y::Field]| fs.iter().map(|f| f.name.clone()).collect::<Vec<_>>();
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    let mut twice = HashSet::new();
    for it in &m.items {
        match &it.kind {
            y::ItemKind::Record(r) => {
                out.insert(r.path.join("."), names(&r.fields));
            }
            y::ItemKind::Sum(s) => {
                for v in &s.variants {
                    let fs = names(v.fields.as_deref().unwrap_or_default());
                    out.insert(format!("{}.{}", s.path.join("."), v.name), fs.clone());
                    if out.insert(v.name.clone(), fs).is_some() {
                        twice.insert(v.name.clone());
                    }
                }
            }
            _ => {}
        }
    }
    for n in twice {
        out.remove(&n);
    }
    out
}

/// Whether the bare name `n` in a pattern is a variant, printed as a class pattern: one the
/// prelude or the module declares, with fields or without (R1558); any other name binds.
fn tests(n: &str) -> bool {
    variants::declared(n) || variants::with_fields(n)
}

impl Fold<'_> {
    /// Pattern `p` as written: the marks at its path, checked against the node (R840).
    pub(super) fn pat(&self, p: &y::Pat) -> R<Pat> {
        let out = self.pat_fields(p)?;
        Ok(self.sum_pat(p, out))
    }

    /// Pattern `p` with its fields as written.
    fn pat_fields(&self, p: &y::Pat) -> R<Pat> {
        Ok(match p {
            y::Pat::Wild => Pat::Wild,
            y::Pat::Bind(n) if self.bare_variant(p, n) => Pat::Path {
                path: vec![n.clone()],
                args: None,
            },
            // A variant is a class pattern, so it does not read as a capture: `A()`, and `B()`
            // for a variant with fields, which tests for it as the bare name does (R1558).
            y::Pat::Bind(n) => Pat::Path {
                path: vec![n.clone()],
                args: tests(n).then(Vec::new),
            },
            y::Pat::Ctor { path, fields: None } => Pat::Path {
                path: path.clone(),
                args: path.last().is_some_and(|n| tests(n)).then(Vec::new),
            },
            y::Pat::Ctor {
                path,
                fields: Some((fs, _)),
            } if fs.is_empty() && path.last().is_some_and(|n| self.bare_variant(p, n)) => {
                Pat::Path {
                    path: path.clone(),
                    args: None,
                }
            }
            y::Pat::Ctor {
                path,
                fields: Some((fs, _)),
            } => {
                let declared = self.marks.shapes.get(&path.join("."));
                let mut by_name = false;
                let mut args = Vec::new();
                for (k, (f, q)) in fs.iter().enumerate() {
                    let marked = self.marks.pat_mark(q, &Mark::Keyword);
                    // Yan Agent's canonical class patterns are positional; a keyword field
                    // stays one, and every field after a keyword field is one too.
                    let moved = declared.is_some_and(|d| d.get(k) != Some(f));
                    by_name |= marked.is_some() || moved;
                    if let Some(m) = marked {
                        self.marks.accept(m);
                    }
                    args.push((by_name.then(|| f.clone()), self.pat(q)?));
                }
                Pat::Path {
                    path: path.clone(),
                    args: Some(args),
                }
            }
            y::Pat::Tuple(ps) => Pat::Tuple(ps.iter().map(|q| self.pat(q)).collect::<R<_>>()?),
            _ => return no("this pattern"),
        })
    }

    /// Whether `p`, the payload-less variant `n`, carries `Lenient("N25")`: the source wrote
    /// `case A:`, which prints back so. The mark needs `n` to name a variant, never a capture.
    fn bare_variant(&self, p: &y::Pat, n: &str) -> bool {
        let Some(at) = self.marks.pat_mark(p, &Mark::Lenient("N25".into())) else {
            return false;
        };
        let nullary = self.marks.shapes.get(n).map(Vec::is_empty);
        if nullary.unwrap_or_else(|| variants::declared(n)) {
            self.marks.accept(at);
            true
        } else {
            self.marks.refuse(at);
            false
        }
    }
}

impl Fold<'_> {
    /// The pattern of an arm of a `match` on `scrutinee` and the statements of the arm's body
    /// left to raise. A pattern carrying `Captured` was written `P as n` (#2853): elaboration
    /// binds `n` to the scrutinee at the head of the arm (`let n = s`, or `let n = copy s` for a
    /// value that is not `Copy`), and that binding prints as the `as`, not as a statement. Raise
    /// refuses the mark where the arm does not start with that binding. With `guarded`, the arm's
    /// head comes before a case's guard, where no written statement can stand, so the binding
    /// reads as the capture with or without the mark; so does any such binding in an item without
    /// marks (hand-written `.yir`, `--bare`), whose tree the capture reproduces.
    pub(super) fn arm_pat<'s>(
        &mut self,
        scrutinee: &y::Atom,
        p: &y::Pat,
        body: &'s [y::Stmt],
        guarded: bool,
    ) -> R<(Pat, &'s [y::Stmt])> {
        let pat = self.pat(p)?;
        let mark = self.marks.pat_mark(p, &Mark::Captured);
        let Some((n, ty, rest)) =
            capture(scrutinee, body).filter(|_| mark.is_some() || guarded || !self.marks.sourced)
        else {
            if let Some(at) = mark {
                self.marks.refuse(at);
            }
            return Ok(self.rebound(p, pat, body));
        };
        if let Some(at) = mark {
            self.marks.accept(at);
        }
        self.types.insert(n.to_owned(), ty.clone());
        Ok(self.rebound(p, Pat::As(Box::new(pat), n.to_owned()), rest))
    }

    /// Pattern `pat`, raised from `p`, and the statements of the arm `body` left to raise, once
    /// the arm's head gives each mutable binder its name back: elaboration binds a binder R214
    /// makes mutable under a generated name in `p`, and the arm starts with `var n = b` (or `var
    /// n = copy b`) for it (#4514), which prints as the binder `n`.
    fn rebound<'s>(
        &mut self,
        p: &y::Pat,
        mut pat: Pat,
        mut body: &'s [y::Stmt],
    ) -> (Pat, &'s [y::Stmt]) {
        while let Some((
            y::Stmt {
                kind:
                    y::StmtKind::Let {
                        mutable: true,
                        pat: y::Pat::Bind(n),
                        ty,
                        rhs,
                        ..
                    },
                ..
            },
            rest,
        )) = body.split_first()
        {
            let b = match rhs {
                y::Rhs::Atom(y::Atom::Name(b, _)) => b,
                y::Rhs::Copy(from) if from.projs.is_empty() => &from.root,
                _ => break,
            };
            if !generated(b) || !binds(p, b) || !rename(&mut pat, b, n) {
                break;
            }
            self.types.insert(n.clone(), ty.clone());
            body = rest;
        }
        (pat, body)
    }

    /// How many arms of `next`, when it is a `match` on temporary `n`, start with the binding
    /// of a capture `as` (see [`Fold::arm_pat`]): reads of `n` that print as no read, so `n`
    /// folds into the `match` when the `match` is its only other read.
    pub(super) fn capture_reads(&self, n: &str, next: Option<&y::Stmt>) -> usize {
        if let Some(s) = next
            && let Some(m) = guarded::shape(&s.kind)
        {
            return self.guarded_capture_reads(n, &m);
        }
        let Some(y::Stmt {
            kind:
                y::StmtKind::Match {
                    scrutinee: a @ y::Atom::Name(s, _),
                    arms,
                },
            ..
        }) = next
        else {
            return 0;
        };
        if s != n {
            return 0;
        }
        arms.iter()
            .filter(|(p, b)| self.captures(p, a, &b.stmts, false))
            .count()
    }

    /// Whether arm `ss` of pattern `p`, matched against `a`, starts with the binding of a
    /// capture that prints as `as` (see [`Fold::arm_pat`]).
    pub(super) fn captures(&self, p: &y::Pat, a: &y::Atom, ss: &[y::Stmt], guarded: bool) -> bool {
        (guarded || !self.marks.sourced || self.marks.pat_mark(p, &Mark::Captured).is_some())
            && capture(a, ss).is_some()
    }
}

/// The name, type and remaining statements when `ss` starts with the binding of a written name
/// to the whole of `a`, or a copy of it: the binding of a capture `as`.
fn capture<'s>(a: &y::Atom, ss: &'s [y::Stmt]) -> Option<(&'s str, &'s y::Type, &'s [y::Stmt])> {
    match ss.split_first()? {
        (
            y::Stmt {
                kind:
                    y::StmtKind::Let {
                        pat: y::Pat::Bind(n),
                        ty,
                        rhs,
                        ..
                    },
                ..
            },
            rest,
        ) if !generated(n) && reads_whole(rhs, a) => Some((n, ty, rest)),
        _ => None,
    }
}

/// Whether `rhs` is the whole of `a`, or a copy of it.
fn reads_whole(rhs: &y::Rhs, a: &y::Atom) -> bool {
    match (rhs, a) {
        (y::Rhs::Atom(y::Atom::Name(x, _)), y::Atom::Name(s, _)) => x == s,
        (y::Rhs::Atom(y::Atom::Lit(x, _)), y::Atom::Lit(s, _)) => x == s,
        (y::Rhs::Copy(from), y::Atom::Name(s, _)) => from.root == *s && from.projs.is_empty(),
        (y::Rhs::Proj(p), y::Atom::Name(s, _)) => p.root == *s && p.projs.is_empty(),
        _ => false,
    }
}

/// Whether `p` binds `n`.
fn binds(p: &y::Pat, n: &str) -> bool {
    match p {
        y::Pat::Bind(b) => b == n,
        y::Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().any(|(_, q)| binds(q, n)),
        y::Pat::Tuple(ps) | y::Pat::Or(ps) => ps.iter().any(|q| binds(q, n)),
        y::Pat::Slice { elems, rest } => {
            elems.iter().any(|q| binds(q, n)) || matches!(rest, Some(Some(r)) if r == n)
        }
        y::Pat::Wild | y::Pat::Lit(_) | y::Pat::Range(..) | y::Pat::Ctor { fields: None, .. } => {
            false
        }
    }
}

/// `p` with the binder `from` named `to`; whether it bound `from`.
fn rename(p: &mut Pat, from: &str, to: &str) -> bool {
    match p {
        Pat::Path { path, args: None } if path.len() == 1 && path[0] == from => {
            path[0] = to.to_owned();
            true
        }
        Pat::Path { args: Some(xs), .. } => {
            let mut hit = false;
            for (_, q) in xs {
                hit |= rename(q, from, to);
            }
            hit
        }
        Pat::Tuple(ps) => {
            let mut hit = false;
            for q in ps {
                hit |= rename(q, from, to);
            }
            hit
        }
        Pat::As(q, n) => {
            let hit = rename(q, from, to);
            if n == from {
                *n = to.to_owned();
                return true;
            }
            hit
        }
        Pat::Path { .. } | Pat::Wild | Pat::Lit(_) => false,
    }
}
