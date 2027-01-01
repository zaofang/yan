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
            lists: Vec::new(),
            unsafe_fn: false,
            allocator: None,
            blocks: vec![Block {
                insts,
                lines: vec![0; n],
                term: Term::Return(vec![Operand::Unit]),
            }],
        }],
        main: Some(0),
        exports: Vec::new(),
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
            lists: Vec::new(),
            unsafe_fn: false,
            allocator: None,
            blocks: vec![Block {
                insts,
                lines: vec![0; n],
                term: Term::Return(vec![Operand::Unit]),
            }],
        }],
        main: Some(0),
        exports: Vec::new(),
        strings: Vec::new(),
    }
}

fn list_new() -> Inst {
    Inst::Rt {
        dst: Some(0),
        f: RtFn::ListNew,
        args: vec![Operand::Int(8), Operand::Int(0)],
    }
}

fn list_push(size: i128) -> Inst {
    Inst::Rt {
        dst: Some(1),
        f: RtFn::ListPush,
        args: vec![Operand::Local(0), Operand::Int(size)],
    }
}

/// Native code takes the size for a fact, so a wrong one is a fault here (#4719).
#[test]
fn a_push_names_the_size_of_an_element() {
    assert!(run(&main_of(vec![list_new(), list_push(8)], 2), true).is_ok());
    let wrong = run(&main_of(vec![list_new(), list_push(4)], 2), true);
    assert!(matches!(wrong, Err(Stop::Fault(m)) if m == "list_push of 4 bytes on a list of 8"));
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
        list_new(),
        list_push(8),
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

/// `main` over `insts`, with locals and strings enough for the handle tests below.
fn with_strings(insts: Vec<Inst>) -> Program {
    Program {
        strings: vec!["i64".into(), "abc".into()],
        ..main_of(insts, 2)
    }
}

/// For each of List, Map and bytes: make one (local 0), free it, and read its length (local 1).
fn handle_kinds() -> [(&'static str, Inst, RtFn, RtFn); 3] {
    let map_new = Inst::Rt {
        dst: Some(0),
        f: RtFn::MapNew,
        args: vec![Operand::Int(1), Operand::Int(1), Operand::Str(0)],
    };
    [
        ("List", list_new(), RtFn::ListFree, RtFn::ListLen),
        ("Map", map_new, RtFn::MapFree, RtFn::MapLen),
        (
            "bytes",
            rt(Some(0), RtFn::BytesOfStr, Operand::Str(1)),
            RtFn::BytesFree,
            RtFn::BytesLen,
        ),
    ]
}

/// A List, Map or bytes handle used after its free is item 2, as a read through the freed block
/// is (#2548). The free takes the handle out of the machine's table of such blocks, so the table
/// alone reported a fault ("is not a List block"); whether the block was freed is `Memory`'s fact.
#[test]
fn a_handle_used_after_its_free_is_item_2() {
    for (kind, new, free, len) in handle_kinds() {
        let insts = vec![
            new,
            rt(None, free, Operand::Local(0)),
            rt(Some(1), len, Operand::Local(0)),
        ];
        match run(&with_strings(insts), true) {
            Err(Stop::Ub(2, what)) => {
                assert!(
                    what.contains(kind) && what.contains("freed allocation"),
                    "{what}"
                );
            }
            Err(e) => panic!("{kind}: {e:?}"),
            Ok(_) => panic!("{kind}: ran to the end"),
        }
    }
}

/// Used before the free, each handle is defined and nothing leaks; a live handle of another kind is
/// still a machine fault, not undefined behaviour.
#[test]
fn a_handle_used_before_its_free_is_defined() {
    for (kind, new, free, len) in handle_kinds() {
        let insts = vec![
            new,
            rt(Some(1), len, Operand::Local(0)),
            rt(None, free, Operand::Local(0)),
        ];
        let r = run(&with_strings(insts), true);
        assert!(r.as_ref().is_ok_and(Vec::is_empty), "{kind}: {:?}", r.err());
    }
    let insts = vec![
        rt(Some(0), RtFn::BytesOfStr, Operand::Str(1)),
        rt(Some(1), RtFn::ListLen, Operand::Local(0)),
    ];
    match run(&with_strings(insts), true) {
        Err(Stop::Fault(what)) => assert!(what.contains("is not a List block"), "{what}"),
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("ran to the end"),
    }
}
