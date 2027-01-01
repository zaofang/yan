//! A `Switch` index outside its targets goes to the block the switch names (R1048, #2270 item 6).

use yan_machine::{Stop, run};
use yan_mir::{Block, Func, IntTy, Operand, Program, Term, Ty};

fn block(term: Term) -> Block {
    Block {
        insts: Vec::new(),
        lines: Vec::new(),
        term,
    }
}

/// `main` switches on `i` over two targets that return; the out-of-range block panics `bounds`.
fn program(i: i128) -> Program {
    let set = yan_mir::Inst::Copy {
        dst: 0,
        src: Operand::Int(i),
    };
    let ret = Term::Return(vec![Operand::Unit]);
    Program {
        funcs: vec![Func {
            name: "main".into(),
            params: 0,
            inout: Vec::new(),
            ret: vec![Ty::Unit],
            locals: vec![Ty::Int(IntTy {
                bits: 64,
                signed: true,
            })],
            pinned: Vec::new(),
            lists: Vec::new(),
            unsafe_fn: false,
            allocator: None,
            blocks: vec![
                Block {
                    insts: vec![set],
                    lines: vec![0],
                    term: Term::Switch {
                        on: 0,
                        targets: vec![1, 2],
                        otherwise: 3,
                    },
                },
                block(ret.clone()),
                block(ret),
                block(Term::Panic("bounds")),
            ],
        }],
        main: Some(0),
        exports: Vec::new(),
        strings: Vec::new(),
    }
}

#[test]
fn an_index_in_range_takes_its_target_and_one_out_of_range_the_otherwise_block() {
    assert!(program(0).validate(yan_mir::Form::Backend).is_empty());
    assert!(run(&program(1), false).is_ok());
    for i in [2, -1, 1 << 40] {
        assert!(
            matches!(
                run(&program(i), false),
                Err(Stop::Panic { kind: "bounds", .. })
            ),
            "{i}"
        );
    }
}
