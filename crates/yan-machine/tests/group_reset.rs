//! A `main` that stops still ends the root, so its cluster groups do not outlive the run
//! (R1450, #3590).

use yan_machine::{Stop, run};
use yan_mir::{Block, Func, Program, Term, Ty};

#[test]
fn a_stopped_main_leaves_no_group_behind() {
    let p = Program {
        funcs: vec![Func {
            name: "main".into(),
            params: 0,
            inout: Vec::new(),
            ret: vec![Ty::Unit],
            locals: Vec::new(),
            pinned: Vec::new(),
            lists: Vec::new(),
            unsafe_fn: false,
            allocator: None,
            blocks: vec![Block {
                insts: Vec::new(),
                lines: Vec::new(),
                term: Term::Panic("contract"),
            }],
        }],
        main: Some(0),
        exports: Vec::new(),
        strings: Vec::new(),
    };
    yan_rt::cluster::group("g", "int").unwrap();
    assert!(matches!(run(&p, false), Err(Stop::Panic { .. })));
    assert!(yan_rt::cluster::group("g", "str").is_ok());
    assert!(yan_rt::actor::take_disposals().is_empty());
}
