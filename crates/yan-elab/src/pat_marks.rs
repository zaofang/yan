//! Spelling marks on `match` patterns (#2807, #2839). Patterns carry no span, so a pattern's
//! mark is joined by the span of its `match` statement and the pattern's path below it
//! ([`crate::marks::Kind::Pat`]). Lowering builds the Yan Core pattern from the written one field
//! by field, so the two are walked side by side here, once the arm's pattern is built.

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_surface::Mark;

use crate::marks::{Kind, Pending};

/// The marks of arm `arm` of a `match` of `arms` arms at span `at`, whose written pattern
/// `written` lowered to `core`: `Keyword` on each field written `f=p`, at any depth, and
/// `Lenient("N25")` on the arm's pattern when `n25` (a variant written `case A:`) and the
/// variant is payload-less (R1366): a variant with fields written `case B:` lowers to the test
/// `B { .. }`, which prints `case B():`.
pub(crate) fn arm(
    at: Span,
    arms: usize,
    arm: usize,
    written: &j::Pat,
    core: &y::Pat,
    n25: bool,
    out: &mut Vec<Pending>,
) {
    let root = vec![yan_core::path::arm_pattern(arms, arm)];
    let with_fields =
        matches!(core, y::Pat::Ctor { fields: Some((fs, true)), .. } if fs.is_empty());
    if n25 && !with_fields {
        out.push(Pending {
            span: at,
            kind: Kind::Pat(root.clone()),
            call: None,
            mark: Mark::Lenient("N25".into()),
        });
    }
    fields(at, &root, written, core, out);
}

/// `Captured` on the pattern of arm `arm` of a `match` of `arms` arms at span `at`, whose case
/// was written `case P as n`: the arm starts with the binding of `n` to the scrutinee.
pub(crate) fn captured(at: Span, arms: usize, arm: usize, out: &mut Vec<Pending>) {
    out.push(Pending {
        span: at,
        kind: Kind::Pat(vec![yan_core::path::arm_pattern(arms, arm)]),
        call: None,
        mark: Mark::Captured,
    });
}

/// The `Keyword` marks of `written`'s fields at `path`, walking `core` beside it. Where the two
/// do not line up (lowering reported an error), nothing is marked.
fn fields(at: Span, path: &[u32], written: &j::Pat, core: &y::Pat, out: &mut Vec<Pending>) {
    let kids: Vec<(Option<&str>, &j::Pat)> = match written {
        j::Pat::Path { args: Some(ps), .. } => ps.iter().map(|(n, p)| (n.as_deref(), p)).collect(),
        j::Pat::Tuple(ps) => ps.iter().map(|p| (None, p)).collect(),
        _ => return,
    };
    let core_kids: Vec<&y::Pat> = match core {
        y::Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().map(|(_, p)| p).collect(),
        y::Pat::Tuple(ps) => ps.iter().collect(),
        _ => return,
    };
    if kids.len() != core_kids.len() {
        return;
    }
    for (k, ((name, w), c)) in kids.into_iter().zip(core_kids).enumerate() {
        let mut p = path.to_vec();
        p.push(k as u32);
        if name.is_some() {
            out.push(Pending {
                span: at,
                kind: Kind::Pat(p.clone()),
                call: None,
                mark: Mark::Keyword,
            });
        }
        fields(at, &p, w, c, out);
    }
}
