//! `--ub` item 2 on hand-built MIR: a read through a freed runtime block is a UB report, not a
//! machine panic or fault (#1500 item 2).

use yan_machine::{Stop, run};
use yan_mir::{Block, Func, Inst, Operand, Program, RtFn, Term, Ty};

fn rt(dst: Option<u32>, f: RtFn, arg: Operand) -> Inst {
    Inst::Rt {
        dst,
        f,
        args: vec![arg],
    }
}

fn program(free_first: bool) -> Program {
    let mut insts = vec![rt(Some(0), RtFn::StrUpper, Operand::Str(0))];
    if free_first {
        insts.push(rt(None, RtFn::StrFree, Operand::Local(0)));
    }
    insts.push(rt(Some(1), RtFn::ByteLen, Operand::Local(0)));
    if !free_first {
        insts.push(rt(None, RtFn::StrFree, Operand::Local(0)));
    }
    let n = insts.len();
    Program {
        funcs: vec![Func {
            name: "main".into(),
            params: 0,
            inout: Vec::new(),
            ret: vec![Ty::Unit],
            locals: vec![
                Ty::Ptr,
                Ty::Int(yan_mir::IntTy {
                    bits: 64,
                    signed: true,
                }),
            ],
            pinned: Vec::new(),
            unsafe_fn: false,
            blocks: vec![Block {
                insts,
                lines: vec![0; n],
                term: Term::Return(vec![Operand::Unit]),
            }],
        }],
        main: 0,
        strings: vec!["abc".into()],
    }
}

#[test]
fn a_read_through_a_freed_str_is_item_2() {
    match run(&program(true), true) {
        Err(Stop::Ub(2, what)) => assert!(what.contains("freed allocation"), "{what}"),
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("ran to the end"),
    }
}

#[test]
fn a_read_before_the_free_is_defined() {
    assert!(run(&program(false), true).is_ok_and(|leaks| leaks.is_empty()));
}
