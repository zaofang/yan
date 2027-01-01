//! Indirect calls that may suspend (#3790). A function value carries the plain variant only
//! (RFC 0043), so an indirect call cannot reach a `$co` variant. Each indirect call whose
//! signature fits an address-taken function that may suspend becomes a compare chain over
//! those functions, each arm a direct call the coroutine transform routes, with the indirect
//! call as the last arm. The program is whole, so the address-taken set is complete.

use std::collections::HashSet;

use crate::co::{blocking, new_local};
use crate::tasks::Walk;
use crate::validate::{operands, term_operands};
use crate::*;

const I64: Ty = Ty::Int(IntTy {
    bits: 64,
    signed: true,
});

type Sig = (Vec<Ty>, Vec<Ty>);

/// Rewrite the indirect calls that may reach a suspending function; true if any changed.
pub(crate) fn run(p: &mut Program, walks: &[Walk]) -> bool {
    let sigs: Vec<Sig> = p
        .funcs
        .iter()
        .map(|f| (f.locals[..f.params as usize].to_vec(), f.ret.clone()))
        .collect();
    let taken = address_taken(p);
    let may = may_suspend(p, walks, &taken, &sigs);
    let cands: Vec<FuncId> = taken.into_iter().filter(|g| may[*g as usize]).collect();
    let mut changed = false;
    for f in &mut p.funcs {
        changed |= rewrite(f, &cands, &sigs);
    }
    changed
}

fn address_taken(p: &Program) -> Vec<FuncId> {
    let mut taken: Vec<FuncId> = p
        .funcs
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| {
            b.insts
                .iter()
                .flat_map(operands)
                .chain(term_operands(&b.term))
                .filter_map(|o| match o {
                    Operand::Func(g) => Some(*g),
                    _ => None,
                })
                .collect::<Vec<_>>()
        })
        .collect();
    taken.sort_unstable();
    taken.dedup();
    taken
}

/// `co::may_suspend`, with an indirect call counted as a call to every address-taken function
/// of its signature.
fn may_suspend(p: &Program, walks: &[Walk], taken: &[FuncId], sigs: &[Sig]) -> Vec<bool> {
    let mut may = vec![false; p.funcs.len()];
    loop {
        let reaches = |params: &[Ty], ret: &[Ty], may: &[bool]| {
            taken.iter().any(|h| {
                let (hp, hr) = &sigs[*h as usize];
                may[*h as usize] && hp == params && hr == ret
            })
        };
        let mut changed = false;
        for (g, f) in p.funcs.iter().enumerate() {
            if may[g] {
                continue;
            }
            let hit = f.blocks.iter().enumerate().any(|(b, blk)| {
                walks[g].seen[b]
                    && (blk.insts.iter().any(|i| {
                        blocking(i)
                            || match i {
                                Inst::Call { func, .. } => may[*func as usize],
                                Inst::CallIndirect { params, ret, .. } => {
                                    reaches(params, ret, &may)
                                }
                                _ => false,
                            }
                    }) || match &blk.term {
                        Term::TailCall { func, .. } => may[*func as usize],
                        Term::TailCallIndirect { params, ret, .. } => reaches(params, ret, &may),
                        _ => false,
                    })
            });
            if hit {
                may[g] = true;
                changed = true;
            }
        }
        if !changed {
            return may;
        }
    }
}

fn fitting(cands: &[FuncId], sigs: &[Sig], params: &[Ty], ret: &[Ty]) -> Vec<FuncId> {
    cands
        .iter()
        .copied()
        .filter(|g| {
            let (gp, gr) = &sigs[*g as usize];
            gp == params && gr == ret
        })
        .collect()
}

fn push_block(f: &mut Func, insts: Vec<Inst>, line: u32, term: Term) -> BlockId {
    let lines = vec![line; insts.len()];
    f.blocks.push(Block { insts, lines, term });
    f.blocks.len() as BlockId - 1
}

/// The compare chain to `fallback`: one test per candidate, its arm made by `arm`.
fn chain(
    f: &mut Func,
    code: &Operand,
    gs: &[FuncId],
    line: u32,
    fallback: BlockId,
    mut arm: impl FnMut(&mut Func, FuncId) -> BlockId,
) -> BlockId {
    let mut next = fallback;
    for g in gs.iter().rev() {
        let then = arm(f, *g);
        let t = new_local(f, Ty::Bool);
        let test = Inst::Scalar {
            dst: Some(t),
            op: ScalarOp::Eq,
            ty: I64,
            args: vec![code.clone(), Operand::Func(*g)],
        };
        let cond = Operand::Local(t);
        next = push_block(
            f,
            vec![test],
            line,
            Term::Branch {
                cond,
                then,
                els: next,
            },
        );
    }
    next
}

fn rewrite(f: &mut Func, cands: &[FuncId], sigs: &[Sig]) -> bool {
    if cands.is_empty() {
        return false;
    }
    let mut fallbacks: HashSet<BlockId> = HashSet::new();
    let mut changed = false;
    let mut b = 0;
    while b < f.blocks.len() {
        let bid = b as BlockId;
        b += 1;
        if fallbacks.contains(&bid) {
            continue;
        }
        let blk = &f.blocks[bid as usize];
        let site = blk.insts.iter().position(|i| {
            matches!(i, Inst::CallIndirect { params, ret, .. }
                if !fitting(cands, sigs, params, ret).is_empty())
        });
        if let Some(k) = site {
            let blk = &mut f.blocks[bid as usize];
            let insts = blk.insts.split_off(k + 1);
            let lines = blk.lines.split_off(k + 1);
            let call = blk.insts.pop().expect("the site");
            let line = blk.lines.pop().expect("the site's line");
            let term = std::mem::replace(&mut blk.term, Term::Jump(0));
            f.blocks.push(Block { insts, lines, term });
            let cont = f.blocks.len() as BlockId - 1;
            let Inst::CallIndirect {
                dst,
                code,
                args,
                params,
                ret,
            } = &call
            else {
                unreachable!("found above")
            };
            let gs = fitting(cands, sigs, params, ret);
            let (dst, code, args) = (dst.clone(), code.clone(), args.clone());
            let fallback = push_block(f, vec![call], line, Term::Jump(cont));
            fallbacks.insert(fallback);
            let first = chain(f, &code, &gs, line, fallback, |f, g| {
                let call = Inst::Call {
                    dst: dst.clone(),
                    func: g,
                    args: args.clone(),
                };
                push_block(f, vec![call], line, Term::Jump(cont))
            });
            f.blocks[bid as usize].term = Term::Jump(first);
            changed = true;
            continue;
        }
        if let Term::TailCallIndirect {
            code,
            args,
            params,
            ret,
        } = &f.blocks[bid as usize].term
        {
            let gs = fitting(cands, sigs, params, ret);
            if gs.is_empty() {
                continue;
            }
            let (code, args) = (code.clone(), args.clone());
            let line = f.blocks[bid as usize].lines.last().copied().unwrap_or(0);
            let term = std::mem::replace(&mut f.blocks[bid as usize].term, Term::Jump(0));
            let fallback = push_block(f, Vec::new(), line, term);
            fallbacks.insert(fallback);
            let first = chain(f, &code, &gs, line, fallback, |f, g| {
                let term = Term::TailCall {
                    func: g,
                    args: args.clone(),
                };
                push_block(f, Vec::new(), line, term)
            });
            f.blocks[bid as usize].term = Term::Jump(first);
            changed = true;
        }
    }
    changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::co::new_block;
    use crate::tasks::walk;
    use crate::validate::Form;

    fn func(name: &str, params: u32, locals: Vec<Ty>, ret: Vec<Ty>) -> Func {
        Func {
            name: name.into(),
            unsafe_fn: false,
            allocator: None,
            params,
            inout: vec![],
            ret,
            locals,
            pinned: vec![],
            lists: vec![],
            blocks: vec![],
        }
    }

    #[test]
    fn an_indirect_call_tests_the_suspending_functions_of_its_signature() {
        let mut waits = func("waits", 1, vec![I64, I64], vec![I64]);
        new_block(
            &mut waits,
            vec![Inst::Rt {
                dst: Some(1),
                f: RtFn::FutexWait,
                args: vec![Operand::Int(0); 4],
            }],
            Term::Return(vec![Operand::Local(0)]),
        );
        let mut plain = func("plain", 1, vec![I64], vec![I64]);
        new_block(&mut plain, vec![], Term::Return(vec![Operand::Local(0)]));
        let mut caller = func("caller", 2, vec![Ty::Ptr, I64, I64], vec![I64]);
        new_block(
            &mut caller,
            vec![Inst::CallIndirect {
                dst: vec![2],
                code: Operand::Local(0),
                args: vec![Operand::Local(1)],
                params: vec![I64],
                ret: vec![I64],
            }],
            Term::Return(vec![Operand::Local(2)]),
        );
        let mut main = func("main", 0, vec![I64, I64], vec![Ty::Unit]);
        new_block(
            &mut main,
            vec![
                Inst::Call {
                    dst: vec![0],
                    func: 2,
                    args: vec![Operand::Func(0), Operand::Int(1)],
                },
                Inst::Call {
                    dst: vec![1],
                    func: 2,
                    args: vec![Operand::Func(1), Operand::Int(2)],
                },
            ],
            Term::Return(vec![Operand::Unit]),
        );
        let mut p = Program {
            funcs: vec![waits, plain, caller, main],
            main: Some(3),
            exports: Vec::new(),
            strings: vec![],
        };
        let walks: Vec<Walk> = p.funcs.iter().map(walk).collect();
        assert!(run(&mut p, &walks));
        let insts: Vec<&Inst> = p.funcs[2].blocks.iter().flat_map(|b| &b.insts).collect();
        let direct: Vec<FuncId> = insts
            .iter()
            .filter_map(|i| match i {
                Inst::Call { func, .. } => Some(*func),
                _ => None,
            })
            .collect();
        assert_eq!(
            direct,
            [0],
            "only the function that waits gets a direct arm"
        );
        let indirect = insts
            .iter()
            .filter(|i| matches!(i, Inst::CallIndirect { .. }))
            .count();
        assert_eq!(indirect, 1, "the indirect call stays as the last arm");
        assert_eq!(p.validate(Form::Lowered), []);
    }
}
