//! `Inst::Freeze` and `Inst::Thaw` markers (6.7 item 7): which list blocks a `let` binding owns,
//! so that `--ub` reports a write through a `Ptr` to their elements. A `Ptr` into a list comes
//! only from `as_ptr`, so a program that never calls it gets no marker.
//!
//! The markers under-report and never report a defined write: a pointer to a list nested in a
//! block, taken while a `var` held it, is not tracked once a `let` takes the whole value.

use super::*;
use yan_check::{is_temporary, own};

/// The slots of a value of shape `s`, from `at` on, that hold a list's block.
fn list_slots(s: &Shape, at: usize, out: &mut Vec<usize>) {
    match s {
        Shape::List(_) => out.push(at),
        Shape::Rec(..) | Shape::Tuple(_) => {
            for (_, f, s) in s.fields().expect("an aggregate") {
                list_slots(s, at + f, out);
            }
        }
        Shape::Sum(_, vs) => {
            let mut at = at + 1;
            for (_, s) in vs.iter().flat_map(|(_, fs)| fs) {
                list_slots(s, at, out);
                at += s.width();
            }
        }
        _ => {}
    }
}

impl<'m> Fn<'_, 'm> {
    /// `let n = rhs` (`var` when `mutable`) bound `n`: a named owner that is not `var` freezes the
    /// lists it holds.
    pub(super) fn bind_let(&mut self, n: &str, mutable: bool, rhs: &y::Rhs) {
        self.lets.remove(n);
        if !self.mono.borrow().raw_ptrs
            || mutable
            || is_temporary(n)
            || self.views.contains_key(n)
            || matches!(rhs, y::Rhs::Rest { .. })
        {
            return;
        }
        let v = self.names[n].clone();
        let Some(&owner) = v.locals.first() else {
            return;
        };
        self.lets.insert(n.to_owned());
        let mut slots = Vec::new();
        list_slots(&v.shape, 0, &mut slots);
        for s in slots {
            self.emit(Inst::Freeze {
                ptr: Operand::Local(v.locals[s]),
                owner,
            });
        }
    }

    /// `as_ptr` of the list `list`, named `n`, which a `let` binding may own.
    pub(super) fn freeze_list(&mut self, n: &str, list: Operand) {
        let root = self.views.get(n).map_or(n, |v| &v.root).to_owned();
        if !self.lets.contains(&root) {
            return;
        }
        if let Some(&owner) = self.names.get(&root).and_then(|v| v.locals.first()) {
            self.emit(Inst::Freeze { ptr: list, owner });
        }
    }

    /// Before `k` runs: the `let` bindings it takes a value or a part from own it no more.
    pub(super) fn thaw(&mut self, k: &'m y::StmtKind) {
        if self.lets.is_empty() {
            return;
        }
        let c = own::consumption(k, &self.views);
        let part = own::part_move(k).map(|p| own::proj_view(&self.views, p).root);
        let mut roots: Vec<&String> = (c.owners().chain(c.partial.iter().map(|(r, _)| r)))
            .chain(&part)
            .filter(|r| self.lets.contains(*r))
            .collect();
        roots.sort();
        roots.dedup();
        let owners: Vec<Local> = (roots.iter())
            .filter_map(|r| self.names.get(*r)?.locals.first().copied())
            .collect();
        for owner in owners {
            self.emit(Inst::Thaw { owner });
        }
    }
}
