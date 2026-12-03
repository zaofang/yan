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

/// Stubs the methods that do what stage 0 rejects (E268), the default bodies of trait methods
/// among them. A capability stage 0 rejects leaves every method signature, the trait's and the
/// impls', so a caller whose `uses` is inferred calls the stub without passing what it lacks
/// and the run stops at the stub, not at the unbound capability (#2320 item 8).
pub(crate) fn rejected(items: &mut [j::Item], callee: &str) -> Vec<Stub> {
    let mut out = Vec::new();
    for f in items.iter_mut().flat_map(|it| item_methods(it)) {
        let what = f.body.as_ref().and(crate::s0caps::func(f));
        crate::s0caps::drop_rejected(f);
        let Some(what) = what else {
            continue;
        };
        stub(f);
        out.push(Stub {
            at: f.name_span,
            code: "E268".into(),
            message: yan_diag::message("E268", &[("what", &what), ("callee", callee)]),
        });
    }
    out
}

/// The methods of an impl, or the method signatures of a trait with their default bodies.
fn item_methods(it: &mut j::Item) -> Vec<&mut j::FuncDef> {
    match &mut it.kind {
        j::ItemKind::Impl(i) => i.fns.iter_mut().map(|(_, f)| f).collect(),
        j::ItemKind::Trait(t) => t.sigs.iter_mut().map(|(_, f)| f).collect(),
        _ => Vec::new(),
    }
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

thread_local! {
    /// The written impls whose stage-0 runs are under way, by item position.
    static ACTIVE: std::cell::RefCell<Vec<Span>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Stubs every method of the impls a run in `it` is inside: `it` when it is an impl, and those
/// of the runs this one is nested in. A run that calls one reached its own impl (E339). Gives
/// the impls, for `within`.
pub(crate) fn inside(
    items: &mut [j::Item],
    it: &j::Item,
    callee: &str,
    out: &mut Vec<Stub>,
) -> Vec<Span> {
    let mut active = ACTIVE.with(|a| a.borrow().clone());
    if matches!(it.kind, j::ItemKind::Impl(_)) {
        active.push(it.span);
    }
    for it in items.iter_mut().filter(|it| active.contains(&it.span)) {
        let j::ItemKind::Impl(i) = &mut it.kind else {
            continue;
        };
        let tr = i.trait_.join(".");
        for (_, f) in &mut i.fns {
            stub(f);
            out.push(Stub {
                at: f.name_span,
                code: "E339".into(),
                message: yan_diag::message("E339.written", &[("tr", &tr), ("callee", callee)]),
            });
        }
    }
    active
}

/// Runs `f` with `impls` as the impls the stage-0 runs below it are inside.
pub(crate) fn within<T>(impls: Vec<Span>, f: impl FnOnce() -> T) -> T {
    let saved = ACTIVE.with(|a| std::mem::replace(&mut *a.borrow_mut(), impls));
    let out = f();
    ACTIVE.with(|a| *a.borrow_mut() = saved);
    out
}
