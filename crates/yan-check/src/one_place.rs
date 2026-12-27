//! One place named twice by one statement (RFC 0213). The atoms of a statement are taken left to
//! right (R1449). A `sink` argument, a constructor field, a tuple part or a jump argument moves an
//! owned, non-copy place when it is taken, so a later atom of the same statement that names an
//! overlapping place reads it after the move: the flow analysis reports E401 there (D1). A `let`
//! argument lends its place until the call returns, so a later `sink` argument of an overlapping
//! place moves a lent place: E402 (D2). `inout` arguments keep their own rule (`Cx::overlap`).

use super::{Cx, own};
use yan_core::ast::{Arg, Atom, Call, Conv, Ctor, Name, Rhs, StmtKind};
use yan_diag::Span;

#[derive(Clone, Copy, PartialEq)]
enum Take {
    /// Read for the call: a `let` argument.
    Lend,
    /// Moved when taken, unless the value is copy.
    Move,
}

fn call_atoms(c: &Call) -> Vec<(Take, &Name, Span, Span)> {
    (c.args.iter())
        .filter_map(|a| match a {
            Arg::Value(Conv::Let, Atom::Name(n, sp), at) => Some((Take::Lend, n, *sp, *at)),
            Arg::Value(Conv::Sink, Atom::Name(n, sp), at) => Some((Take::Move, n, *sp, *at)),
            _ => None,
        })
        .collect()
}

fn moved<'a>(xs: impl Iterator<Item = &'a Atom>) -> Vec<(Take, &'a Name, Span, Span)> {
    xs.filter_map(|a| match a {
        Atom::Name(n, sp) => Some((Take::Move, n, *sp, *sp)),
        Atom::Lit(..) => None,
    })
    .collect()
}

/// The named atoms of `k` that a call lends or that `k` moves, in evaluation order, each with
/// the name's span and the span of its argument.
fn atoms(k: &StmtKind) -> Vec<(Take, &Name, Span, Span)> {
    let rhs = match k {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => rhs,
        StmtKind::Become(c) => return call_atoms(c),
        StmtKind::Jump { args, .. } => return moved(args.iter()),
        _ => return Vec::new(),
    };
    match rhs {
        Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => call_atoms(c),
        Rhs::Ctor(Ctor::Tuple(xs)) => moved(xs.iter()),
        Rhs::Ctor(Ctor::Named { fields, .. }) => moved(fields.iter().map(|(_, a)| a)),
        _ => Vec::new(),
    }
}

/// Two field paths of one root overlap when one is a prefix of the other (4.3).
fn overlaps(a: &own::View, b: &own::View) -> bool {
    a.root == b.root && (a.path.starts_with(&b.path) || b.path.starts_with(&a.path))
}

impl Cx<'_, '_> {
    /// The owned place a name stands for: itself, or the part of a local a projection binds.
    fn place_of(&self, n: &Name) -> own::View {
        self.views.get(n).cloned().unwrap_or_else(|| own::View {
            root: n.clone(),
            path: Vec::new(),
        })
    }

    fn copy_name(&self, n: &Name) -> bool {
        self.is_copy(self.env.get(n).and_then(|b| b.ty.as_ref()))
    }

    /// The atom moves an owned, non-copy place.
    fn moves_place(&self, n: &Name) -> bool {
        !self.copy_name(n) && (self.owns(n) || self.views.contains_key(n))
    }

    /// D1: after `k`'s own moves, each later atom of `k` that names a place an earlier atom
    /// moved is a read of that place, which the flow analysis reports as E401.
    pub(crate) fn reads_after_moves(&mut self, k: &StmtKind) {
        let atoms = atoms(k);
        for (i, &(take, n, ..)) in atoms.iter().enumerate() {
            if take != Take::Move || !self.moves_place(n) {
                continue;
            }
            let p = self.place_of(n);
            if !self.owns(&p.root) {
                continue;
            }
            let Some(id) = self.env.get(&p.root).map(|b| b.id) else {
                continue;
            };
            for &(_, m, sp, _) in &atoms[i + 1..] {
                let q = self.place_of(m);
                // A copy value was copied out of its place and holds no part of it.
                if overlaps(&p, &q) && !self.copy_name(m) {
                    self.flow.read(id, &q.path, sp);
                }
            }
        }
    }

    /// D2: a `sink` argument of a place an earlier `let` argument of the call lends is E402.
    pub(crate) fn sink_of_lent(&mut self, c: &Call) {
        let atoms = call_atoms(c);
        for (j, &(take, n, _, at)) in atoms.iter().enumerate() {
            if take != Take::Move || !self.moves_place(n) {
                continue;
            }
            let q = self.place_of(n);
            let lent = atoms[..j].iter().find(|&&(t, m, ..)| {
                t == Take::Lend && !self.copy_name(m) && overlaps(&self.place_of(m), &q)
            });
            if let Some(&(_, m, _, lent_at)) = lent {
                let msg = yan_diag::message("E402.moved_while_lent", &[("n", n), ("m", m)]);
                let d = super::error(self.file, self.src, &self.item, "E402", at, msg);
                let label = yan_diag::message("E402.label_lent_here", &[]);
                self.diags.push(d.with_label(lent_at, &label));
                return;
            }
        }
    }
}
