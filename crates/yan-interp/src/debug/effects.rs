//! What each op reads and writes, for the debugger's dynamic dependencies (R306).
//!
//! A read is an operand, so a constant is kept as a leaf of `why`; a write is a register of the
//! frame. Frame bookkeeping (`with` restores, drops, join points, deadline and supervisor scopes)
//! is neither: it moves no program value.

use crate::compile::{ArgC, CPat, Callee, Code, Op, Opnd, Proj_, Reg};

/// The operands `op` reads and the registers it writes, appended to `reads` and `writes`.
pub(super) fn of(code: &Code, op: &Op, reads: &mut Vec<Opnd>, writes: &mut Vec<Reg>) {
    let reg = |r: Reg| Opnd::reg(r);
    match *op {
        Op::Move { dst, src } | Op::Dyn { dst, src, .. } | Op::Widen { dst, src, .. } => {
            reads.push(src);
            writes.push(dst);
        }
        Op::Restore { dst, src } | Op::RandTake { dst, src } => {
            reads.push(reg(src));
            writes.push(dst);
        }
        Op::RandBranch { dst, src, c, .. } => {
            reads.extend([reg(src), reg(c)]);
            writes.push(dst);
        }
        Op::Read { dst, place } => {
            place_reads(code, place, reads);
            writes.push(dst);
        }
        Op::Write { place, src } => {
            reads.push(reg(src));
            let p = &code.places[place as usize];
            // A write through a projection keeps the rest of the value it writes into.
            if !p.projs.is_empty() {
                place_reads(code, place, reads);
            }
            writes.push(p.root);
        }
        Op::JmpIf { cond, .. } | Op::JmpIfNot { cond, .. } => reads.push(cond),
        Op::CmpJmp { dst, a, b, .. }
        | Op::Int { dst, a, b, .. }
        | Op::Float { dst, a, b, .. }
        | Op::Bool { dst, a, b, .. } => {
            reads.extend([a, b]);
            writes.push(dst);
        }
        Op::Not { dst, a, .. } => {
            reads.push(a);
            writes.push(dst);
        }
        Op::Ret(o) | Op::Fail(o) | Op::FailShield(o) => reads.push(o),
        Op::Call { site, dst } => {
            site_reads(code, site, reads, writes);
            writes.push(dst);
        }
        Op::Become { site } => site_reads(code, site, reads, writes),
        Op::CostBegin { src, .. } | Op::Check { src, .. } | Op::Assert { src, .. } => {
            reads.push(reg(src))
        }
        Op::Match { pat, src, .. } => {
            reads.push(reg(src));
            binds(&code.pats[pat as usize], writes);
        }
        Op::Tuple { dst, list } => {
            reads.extend(code.lists[list as usize].iter().copied());
            writes.push(dst);
        }
        Op::Data { dst, ctor } => {
            reads.extend(code.ctors[ctor as usize].fields.iter().map(|(_, o)| *o));
            writes.push(dst);
        }
        Op::Closure { dst, clo } => {
            reads.extend(code.clos[clo as usize].captures.iter().copied());
            writes.push(dst);
        }
        Op::DeadlineBegin { src, .. } => reads.push(src),
        Op::SupBegin(src) => reads.push(src),
        Op::DeadlineEnd { .. }
        | Op::SupEnd
        | Op::Clear(_)
        | Op::DropSender(_)
        | Op::DropGuard(_)
        | Op::Jmp(_)
        | Op::Loop(_)
        | Op::Par(_)
        | Op::TaskEnd
        | Op::SetCont { .. }
        | Op::JmpCont(_)
        | Op::Panic(_)
        | Op::CompileError(_)
        | Op::Unsupported(_) => {}
    }
}

/// The root of place `place` and the operands of its index projections.
fn place_reads(code: &Code, place: u32, reads: &mut Vec<Opnd>) {
    let p = &code.places[place as usize];
    reads.push(Opnd::reg(p.root));
    reads.extend(p.projs.iter().filter_map(|j| match j {
        Proj_::Index(o) => Some(*o),
        Proj_::Field(_) => None,
    }));
}

/// The arguments of call site `site`, and the `inout` registers it writes back.
fn site_reads(code: &Code, site: u32, reads: &mut Vec<Opnd>, writes: &mut Vec<Reg>) {
    let s = &code.sites[site as usize];
    for a in &s.args {
        match a {
            ArgC::Val(o) => reads.push(*o),
            ArgC::Inout(r) => {
                reads.push(Opnd::reg(*r));
                writes.push(*r);
            }
        }
    }
    if let Callee::Dyn { local: Some(r), .. } = s.callee {
        reads.push(Opnd::reg(r));
    }
}

/// The registers a pattern binds.
fn binds(p: &CPat, writes: &mut Vec<Reg>) {
    match p {
        CPat::Bind(r) => writes.push(*r),
        CPat::Ctor {
            fields: Some(fs), ..
        } => fs.iter().for_each(|(_, p)| binds(p, writes)),
        CPat::Tuple(ps) | CPat::Or(ps) => ps.iter().for_each(|p| binds(p, writes)),
        CPat::Slice { elems, rest } => {
            elems.iter().for_each(|p| binds(p, writes));
            if let Some(Some(r)) = rest {
                writes.push(*r);
            }
        }
        CPat::Wild
        | CPat::Lit(_)
        | CPat::Nullary(_)
        | CPat::Ctor { fields: None, .. }
        | CPat::Range(_) => {}
    }
}
