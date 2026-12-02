//! `--ub` item 2 on hand-built MIR: a read through a freed runtime block is a UB report, not a
//! machine panic or fault (#1500 item 2), even when the read takes no bytes (#2530).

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

fn main_of(insts: Vec<Inst>, locals: usize) -> Program {
    let n = insts.len();
    Program {
        funcs: vec![Func {
            name: "main".into(),
            params: 0,
            inout: Vec::new(),
            ret: vec![Ty::Unit],
            locals: vec![Ty::Ptr; locals],
            pinned: Vec::new(),
            unsafe_fn: false,
            blocks: vec![Block {
                insts,
                lines: vec![0; n],
                term: Term::Return(vec![Operand::Unit]),
            }],
        }],
        main: 0,
        strings: Vec::new(),
    }
}

/// A one-element list whose element block is freed, then sliced `lo..hi` (`free_first`), or
/// sliced before the free.
fn slice_of_freed_list(free_first: bool, lo: i128, hi: i128) -> Program {
    let free = rt(None, RtFn::EnvFree, Operand::Local(2));
    let slice = Inst::Rt {
        dst: Some(3),
        f: RtFn::ListSliceExact,
        args: vec![Operand::Local(0), Operand::Int(lo), Operand::Int(hi)],
    };
    let mut insts = vec![
        rt(Some(0), RtFn::ListNew, Operand::Int(1)),
        rt(Some(1), RtFn::ListPush, Operand::Local(0)),
        rt(Some(2), RtFn::ListData, Operand::Local(0)),
    ];
    if free_first {
        insts.extend([free, slice]);
    } else {
        insts.extend([slice, free]);
    }
    main_of(insts, 4)
}

/// An empty slice of a freed list reads no element but still uses the list: item 2, as a
/// non-empty slice is (#2530; `slot_range` skipped the check for an empty range).
#[test]
fn an_empty_slice_of_a_freed_list_is_item_2() {
    for (lo, hi) in [(0, 0), (1, 1), (0, 1)] {
        match run(&slice_of_freed_list(true, lo, hi), true) {
            Err(Stop::Ub(2, what)) => assert!(what.contains("freed allocation"), "{what}"),
            Err(e) => panic!("{lo}..{hi}: {e:?}"),
            Ok(_) => panic!("{lo}..{hi}: ran to the end"),
        }
    }
}

#[test]
fn a_slice_before_the_free_is_defined() {
    for (lo, hi) in [(0, 0), (1, 1), (0, 1)] {
        let r = run(&slice_of_freed_list(false, lo, hi), true);
        assert!(r.is_ok(), "{lo}..{hi}: {:?}", r.err());
    }
}
