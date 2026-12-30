//! A `var` that a closure captures by reference (4.6, RFC 0121). MIR locals have no address, so
//! such a name also has a cell, a block of its words that the closure's environment points to. The
//! locals stay the working copy: every write to one is stored in the cell at once, and every call
//! that may run a closure is followed by loads. A closure's own copy of the name works the same
//! way on the same cell, so a copy of the closure, or a closure inside it, reaches it too.

use super::*;
use crate::Cell as Word;

pub(super) struct Cell {
    name: String,
    locals: Vec<Local>,
    block: Operand,
    /// Allocated by this function, which frees it when it returns.
    own: bool,
}

impl<'m> Fn<'_, 'm> {
    /// Gives `n`, bound to `v`, its cell when a closure of the body captures it by reference.
    pub(super) fn share(&mut self, n: &str, v: &Var) {
        if !self.by_ref.contains(n) || self.cells.iter().any(|c| c.locals == v.locals) {
            return;
        }
        let block = self.local(Ty::Ptr);
        self.blocks[0].insts.insert(
            0,
            Inst::Rt {
                dst: Some(block),
                f: RtFn::Alloc,
                args: vec![Operand::Int(v.locals.len() as i128)],
            },
        );
        let line = self.line;
        self.blocks[0].lines.insert(0, line);
        let block = Operand::Local(block);
        self.write(&At::Words(block.clone(), 0), Self::ops(v));
        self.cells.push(Cell {
            name: n.to_owned(),
            locals: v.locals.clone(),
            block,
            own: true,
        });
    }

    /// Binds `n`, `v` in a closure's body, to the cell `block` that its environment points to.
    pub(super) fn attach(&mut self, n: &str, v: &Var, block: Operand) {
        self.cells.push(Cell {
            name: n.to_owned(),
            locals: v.locals.clone(),
            block,
            own: false,
        });
    }

    /// The cell of `n`, bound to `v`.
    pub(super) fn cell_of(&self, n: &str, v: &Var) -> R<Operand> {
        match self.cells.iter().rev().find(|c| c.locals == v.locals) {
            Some(c) => Ok(c.block.clone()),
            None => unsupported(format!("a capture of `{n}` by reference")),
        }
    }

    /// What keeps the cells and their locals equal after `i`: a store of each word `i` wrote, and
    /// a load of the others when it may have run a closure. An arm of a `par` loads only what it
    /// reads: another arm may be writing the rest.
    pub(super) fn synced(&self, i: &Inst) -> Vec<Inst> {
        if self.cells.is_empty() {
            return Vec::new();
        }
        let wrote = crate::validate::dsts(i);
        let ran = match i {
            Inst::Call { .. } | Inst::CallIndirect { .. } => true,
            Inst::Rt { f, .. } => matches!(f, RtFn::FfiCall | RtFn::FfiCallF64),
            _ => false,
        };
        let mut out = Vec::new();
        for c in &self.cells {
            let ran = ran && self.arm_reads.as_ref().is_none_or(|a| a.contains(&c.name));
            for (k, l) in c.locals.iter().enumerate() {
                let (ptr, at) = (c.block.clone(), Word::word(k as u32));
                if wrote.contains(l) {
                    let src = Operand::Local(*l);
                    out.push(Inst::Store { ptr, at, src });
                } else if ran {
                    out.push(Inst::Load { dst: *l, ptr, at });
                }
            }
        }
        out
    }

    /// Lowers `b`, an arm of a `par`.
    pub(super) fn par_arm(&mut self, b: &'m y::Block) -> R<()> {
        let mut reads = HashSet::new();
        for s in &b.stmts {
            yan_core::reads::names(s, &mut |n| {
                reads.insert(n.clone());
            });
        }
        let outer = self.arm_reads.replace(reads);
        let done = self.block_in(b);
        self.arm_reads = outer;
        done
    }

    /// Loads every cell after a `par`, whose arms may have written one that no arm reads.
    pub(super) fn joined(&mut self) {
        let loads: Vec<Inst> = (self.cells.iter())
            .flat_map(|c| {
                (c.locals.iter().enumerate()).map(|(k, l)| Inst::Load {
                    dst: *l,
                    ptr: c.block.clone(),
                    at: Word::word(k as u32),
                })
            })
            .collect();
        loads.into_iter().for_each(|i| self.push_one(i));
    }

    /// Frees the function's cells wherever it returns.
    pub(super) fn free_cells(&mut self) {
        let own: Vec<Operand> = (self.cells.iter().filter(|c| c.own))
            .map(|c| c.block.clone())
            .collect();
        for b in &mut self.blocks {
            if !matches!(
                b.term,
                Term::Return(_) | Term::TailCall { .. } | Term::TailCallIndirect { .. }
            ) {
                continue;
            }
            let line = b.lines.last().copied().unwrap_or(self.line);
            for block in &own {
                b.insts.push(Inst::Rt {
                    dst: None,
                    f: RtFn::EnvFree,
                    args: vec![block.clone()],
                });
                b.lines.push(line);
            }
        }
    }
}
