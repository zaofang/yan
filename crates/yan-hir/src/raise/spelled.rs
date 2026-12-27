//! Spellings raise reads off the nodes elaboration produced: the inserted copies it removes
//! (R565), the prefix of a string literal (R855), and the f-string a `str` value was written as.

use super::*;

/// The right sides of `it` that are a `copy` elaboration inserted: a `let` or assignment whose
/// statement carries the `Copy` origin mark (R565, R769). None for an item without marks (D3).
pub(super) fn copied(trivia: &TriviaTable, key: &str, it: &y::Item) -> HashSet<*const y::Rhs> {
    let mut out = HashSet::new();
    if !trivia.has_names(key) {
        return out;
    }
    yan_core::path::walk(it, &mut |p, n| {
        if let yan_core::path::Node::Stmt(s) = n
            && let y::StmtKind::Let { rhs, .. } | y::StmtKind::Assign { rhs, .. } = &s.kind
            && matches!(rhs, y::Rhs::Copy(_))
            && trivia.origin(key, p) == Some(Inserted::Copy)
        {
            out.insert(rhs as *const y::Rhs);
        }
    });
    out
}

impl Marks<'_> {
    /// The prefix string literal `l` was written with, `r` (raw) or `c` (a C string), consumed
    /// when the note matches its value; empty otherwise, and a note that does not match is
    /// refused (R855).
    pub(super) fn str_prefix(&self, l: &y::Literal, value: &str) -> &'static str {
        let Some(p) = self
            .lits
            .get(&(l as *const y::Literal))
            .filter(|_| self.sourced)
        else {
            return "";
        };
        let at = self.trivia.at(&self.key, p);
        let written = ["r", "c"].into_iter().find(|pre| {
            at.iter()
                .any(|t| matches!(t, Trivia::Literal(s) if s.strip_prefix(pre) == Some(value)))
        });
        match written {
            Some(_) => {
                self.seen.borrow_mut().insert(p.clone());
            }
            None if at.iter().any(|t| matches!(t, Trivia::Literal(_))) => {
                self.rejected.borrow_mut().insert(p.clone());
            }
            None => {}
        }
        written.unwrap_or("")
    }

    /// The prefix of the one-character string literal char literal `l` was written as (R802),
    /// `""` for `"0"` or `"r"` for `r"0"`, consumed when the note matches `c`; `None` when it was
    /// written as a char literal. A note that does not match is refused (R855).
    pub(super) fn char_as_str(&self, l: &y::Literal, c: char) -> Option<&'static str> {
        let p = self
            .lits
            .get(&(l as *const y::Literal))
            .filter(|_| self.sourced)?;
        let at = self.trivia.at(&self.key, p);
        let written = [("", format!("\"{c}\"")), ("r", format!("r{c}"))]
            .into_iter()
            .find(|(_, s)| at.iter().any(|t| matches!(t, Trivia::Literal(x) if x == s)))
            .map(|(pre, _)| pre);
        match written {
            Some(_) => self.seen.borrow_mut().insert(p.clone()),
            None => self.rejected.borrow_mut().insert(p.clone()),
        };
        written
    }

    /// The path of atom `a`, a call argument or constructor field, when it carries `want`.
    pub(super) fn atom_mark(&self, a: &y::Atom, want: &Mark) -> Option<Vec<u32>> {
        let p = self
            .atoms
            .get(&(a as *const y::Atom))
            .filter(|_| self.sourced)?;
        self.trivia
            .at(&self.key, p)
            .iter()
            .any(|t| matches!(t, Trivia::Mark(m) if m == want))
            .then(|| p.clone())
    }
}

impl Fold<'_> {
    /// Atom `a` as written: a `str` value written as the f-string
    /// `f"{s}"`, which elaboration lowers to the value itself (`Interpolated`, R1356); the mark
    /// is refused on a value of another type.
    pub(super) fn atom(&mut self, a: &y::Atom) -> R<Expr> {
        let interpolated = self.marks.atom_mark(a, &Mark::Interpolated);
        let x = self.atom_value(a)?;
        let x = self.sum_atom(a, x);
        Ok(match interpolated {
            Some(p) if self.atom_is_str(a) => {
                self.marks.accept(p);
                e(ExprKind::FStr {
                    template: false,
                    pieces: vec![FPiece::Expr(x, None)],
                })
            }
            Some(p) => {
                self.marks.refuse(p);
                x
            }
            None => x,
        })
    }
}
