//! The program's `main` in the copy of its module that a test runs in under `--ub`. The test takes
//! the name `main` there, so the program's own takes another, in every call of it too.

use yan_core::ast::{Block, FnDef, Item, ItemKind, Module, Rhs, StmtKind};

/// A name that no source can write.
const ASIDE: &str = "main()";

/// The name of `item` in the program, where the copy's is `item`.
pub(crate) fn name(item: String) -> String {
    match item == ASIDE {
        true => "main".into(),
        false => item,
    }
}

pub(crate) fn set_aside(m: &mut Module) {
    for it in &mut m.items {
        if let ItemKind::Fn(d) = &mut it.kind
            && d.path == ["main"]
        {
            d.path = vec![ASIDE.into()];
        }
        for f in functions(it) {
            f.body.iter_mut().for_each(block);
        }
    }
}

fn functions(it: &mut Item) -> Vec<&mut FnDef> {
    match &mut it.kind {
        ItemKind::Fn(d) | ItemKind::Gen(d) => vec![d],
        ItemKind::Inst(i) => vec![&mut i.def],
        ItemKind::Impl(i) => i.fns.iter_mut().collect(),
        ItemKind::Trait(t) => t.sigs.iter_mut().collect(),
        _ => Vec::new(),
    }
}

fn block(b: &mut Block) {
    for s in &mut b.stmts {
        let call = match &mut s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                match rhs {
                    Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => Some(c),
                    Rhs::Closure(c) => {
                        block(&mut c.body);
                        None
                    }
                    _ => None,
                }
            }
            StmtKind::Become(c) => Some(c),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                block(then);
                els.iter_mut().for_each(block);
                None
            }
            StmtKind::Match { arms, .. } => {
                arms.iter_mut().for_each(|(_, b)| block(b));
                None
            }
            StmtKind::Loop { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Unsafe(body) => {
                block(body);
                None
            }
            StmtKind::Par { blocks, .. } => {
                blocks.iter_mut().for_each(block);
                None
            }
            _ => None,
        };
        if let Some(c) = call.filter(|c| c.path == ["main"]) {
            c.path = vec![ASIDE.into()];
        }
    }
}
