//! What a stage-0 run sees of the written impls (10.4, RFC 0144). A run reaches an impl by its
//! for-type, not by a call, so a method the run's view cannot hold (it names an item an
//! application generates, or does what stage 0 rejects) is a stub: it stops only a run that
//! calls it, with the reason it is a stub.

use yan_diag::{Diagnostic, Span};
use yan_hir as j;

/// A stubbed method, by its name's position, and why a run may not call it.
pub(crate) struct Stub {
    pub at: Span,
    pub code: String,
    pub message: String,
}

fn stub(f: &mut j::FuncDef) {
    f.body = Some(j::Body {
        doc: None,
        contracts: Vec::new(),
        stmts: vec![j::Stmt {
            kind: j::StmtKind::Unreachable,
            span: f.name_span,
        }],
    });
}

fn methods(items: &mut [j::Item]) -> impl Iterator<Item = &mut j::FuncDef> {
    items
        .iter_mut()
        .filter_map(|it| match &mut it.kind {
            j::ItemKind::Impl(i) => Some(i.fns.iter_mut().map(|(_, f)| f)),
            _ => None,
        })
        .flatten()
}

/// Stubs the methods that do what stage 0 rejects (E268).
pub(crate) fn rejected(items: &mut [j::Item], callee: &str) -> Vec<Stub> {
    methods(items)
        .filter_map(|f| {
            let what = crate::s0caps::func(f)?;
            stub(f);
            Some(Stub {
                at: f.name_span,
                code: "E268".into(),
                message: yan_diag::message("E268", &[("what", &what), ("callee", callee)]),
            })
        })
        .collect()
}

/// Stubs the methods `errors` lie in, each with its first error.
pub(crate) fn unchecked(items: &mut [j::Item], errors: &[Diagnostic]) -> Vec<Stub> {
    // A method runs from its name to the next method or item.
    let mut starts: Vec<u32> = items.iter().map(|it| it.span.line).collect();
    starts.extend(methods(items).map(|f| f.name_span.line));
    starts.sort_unstable();
    methods(items)
        .filter_map(|f| {
            let from = f.name_span.line;
            let to = starts.iter().copied().find(|&l| l > from);
            let d = errors
                .iter()
                .find(|d| d.span.line >= from && to.is_none_or(|to| d.span.line < to))?;
            stub(f);
            Some(Stub {
                at: f.name_span,
                code: d.code.clone(),
                message: d.message.clone(),
            })
        })
        .collect()
}

/// The stub that stopped a stage-0 run: the panic is its `unreachable`.
pub(crate) fn called<'a>(p: &yan_interp::Panic, stubs: &'a [Stub]) -> Option<&'a Stub> {
    if p.kind != "unreachable" {
        return None;
    }
    stubs.iter().find(|s| p.trace.iter().any(|f| f.at == s.at))
}
