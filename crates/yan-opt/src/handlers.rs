//! Who owns the handler of a `with` (7.3, R1626). The `with` takes it, as a call takes a `sink`
//! argument, and its body drops it: where the body ends and on every way out of it, in order with
//! the body's own locals. So the drop pass reads the handler as a local of the body, and this
//! rewrite gives each a name that nothing else has: `with c = h { .. }` becomes
//! `let _w0: T = h` and `with c = _w0 { .. }`.

use std::collections::HashMap;

use yan_check::own;
use yan_core::ast::*;
use yan_core::bindings::handler_types;

use crate::generated::Names;
use crate::joins::kids_mut;

pub(crate) fn name(
    m: &Module,
    copy: &own::Ctors,
    params: &[Param],
    b: &mut Block,
    reserved: &mut Names,
) {
    let mut types = handler_types(m, params, b);
    types.retain(|_, t| copy.with_owns(t));
    if !types.is_empty() {
        block(&types, b, reserved);
    }
}

fn block(types: &HashMap<*const Stmt, Type>, b: &mut Block, reserved: &mut Names) {
    let owned: Vec<Option<Type>> = (b.stmts.iter())
        .map(|s| types.get(&std::ptr::from_ref(s)).cloned())
        .collect();
    for (mut s, ty) in std::mem::take(&mut b.stmts).into_iter().zip(owned) {
        for (child, _) in kids_mut(&mut s.kind) {
            block(types, child, reserved);
        }
        if let StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) =
            &mut s.kind
            && let Rhs::Closure(c) = rhs
        {
            block(types, &mut c.body, reserved);
        }
        if let (StmtKind::With { handler, .. }, Some(ty)) = (&mut s.kind, ty) {
            let n = reserved.fresh("_w", 0);
            let at = handler.span();
            let given = std::mem::replace(handler, Atom::Name(n.clone(), at));
            b.stmts.push(Stmt {
                kind: StmtKind::Let {
                    mutable: false,
                    pat: Pat::Bind(n),
                    pat_span: at,
                    ty,
                    rhs: Rhs::Atom(given),
                    rhs_span: at,
                },
                span: at,
            });
        }
        b.stmts.push(s);
    }
}
