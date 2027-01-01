//! Loads and stores narrower than a word on hand-built MIR (RFC 0083 L2): what the machine and
//! native code read back, and the alignment and bounds `--ub` checks at the access's own size.

use yan_machine::{Stop, run};
use yan_mir::{Block, Cell, Func, Inst, IntTy, Operand, Program, RtFn, ScalarOp, Term, Ty};

const fn int(bits: u8, signed: bool) -> Ty {
    Ty::Int(IntTy { bits, signed })
}

const BLOCK: Operand = Operand::Local(0);

/// A block of `words` words in local 0, then `insts` over the locals `tys` from local 1 on. Local
/// `n` of the last type `bool` is checked: false is a panic.
fn program(words: i128, tys: &[Ty], insts: Vec<Inst>) -> Program {
    let mut all = vec![Inst::Rt {
        dst: Some(0),
        f: RtFn::Alloc,
        args: vec![Operand::Int(words)],
    }];
    all.extend(insts);
    let ok = tys.len() as u32;
    let block = |insts: Vec<Inst>, term| Block {
        lines: vec![0; insts.len()],
        insts,
        term,
    };
    Program {
        funcs: vec![Func {
            name: "main".into(),
            params: 0,
            inout: Vec::new(),
            ret: vec![Ty::Unit],
            locals: std::iter::once(Ty::Ptr)
                .chain(tys.iter().copied())
                .collect(),
            pinned: Vec::new(),
            lists: Vec::new(),
            unsafe_fn: false,
            allocator: None,
            blocks: vec![
                block(
                    all,
                    Term::Branch {
                        cond: Operand::Local(ok),
                        then: 1,
                        els: 2,
                    },
                ),
                block(Vec::new(), Term::Return(vec![Operand::Unit])),
                block(Vec::new(), Term::Panic("unreachable")),
            ],
        }],
        main: Some(0),
        exports: Vec::new(),
        strings: Vec::new(),
    }
}

fn store(offset: u32, size: u8, v: i128) -> Inst {
    Inst::Store {
        ptr: BLOCK,
        at: Cell::new(offset, size),
        src: Operand::Int(v),
    }
}

fn load(dst: u32, offset: u32, size: u8) -> Inst {
    Inst::Load {
        dst,
        ptr: BLOCK,
        at: Cell::new(offset, size),
    }
}

/// Whether a load of `size` bytes at `offset` into a local of type `t`, after `stores`, is `want`.
fn reads(stores: Vec<Inst>, t: Ty, offset: u32, size: u8, want: i128) -> bool {
    let mut insts = stores;
    insts.push(load(1, offset, size));
    insts.push(Inst::Scalar {
        dst: Some(2),
        op: ScalarOp::Eq,
        ty: t,
        args: vec![Operand::Local(1), Operand::Int(want)],
    });
    run(&program(2, &[t, Ty::Bool], insts), true).is_ok()
}

fn item(insts: Vec<Inst>) -> Option<u8> {
    let mut insts = insts;
    insts.push(Inst::Copy {
        dst: 2,
        src: Operand::Bool(true),
    });
    match run(&program(2, &[int(64, true), Ty::Bool], insts), true) {
        Ok(_) => None,
        Err(Stop::Ub(i, _)) => Some(i),
        Err(e) => panic!("{e:?}"),
    }
}

#[test]
fn a_narrow_store_leaves_its_neighbours_and_is_little_endian() {
    let stores = || vec![store(0, 8, -1), store(1, 1, 0), store(4, 4, 0x0102_0304)];
    assert!(reads(stores(), int(8, false), 0, 1, 255));
    assert!(reads(stores(), int(8, false), 1, 1, 0));
    assert!(reads(stores(), int(16, false), 2, 2, 0xffff));
    assert!(reads(stores(), int(8, false), 4, 1, 4));
    assert!(reads(stores(), int(64, false), 0, 8, 0x0102_0304_ffff_00ff));
}

#[test]
fn a_signed_type_in_a_cell_of_its_size_extends_its_sign() {
    let stores = || vec![store(0, 8, 0), store(0, 2, -2)];
    assert!(reads(stores(), int(16, true), 0, 2, -2));
    assert!(reads(stores(), int(16, false), 0, 2, 0xfffe));
    // A tag or a `char` is an `int` local in a smaller cell.
    assert!(reads(stores(), int(64, true), 0, 2, 0xfffe));
}

#[test]
fn alignment_and_bounds_are_those_of_the_access() {
    assert_eq!(item(vec![store(3, 1, 0)]), None);
    assert_eq!(item(vec![store(2, 2, 0)]), None);
    assert_eq!(item(vec![store(3, 2, 0)]), Some(4));
    let Inst::Store { ptr, at, src } = store(3, 2, 0) else {
        unreachable!()
    };
    let at = Cell { align: 1, ..at };
    assert_eq!(item(vec![Inst::Store { ptr, at, src }]), None, "packed");
    assert_eq!(item(vec![load(1, 6, 4)]), Some(4));
    assert_eq!(item(vec![load(1, 15, 1)]), None);
    // A block is one header word longer than asked for.
    assert_eq!(item(vec![load(1, 24, 1)]), Some(3));
}
