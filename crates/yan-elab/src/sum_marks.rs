//! `SumQualified` marks (#2808): a variant of the module's own sum written qualified by the
//! sum's name, `Shape.Circle(r)`. Yan Core names a variant by its sum only where two sums share
//! the name, so the spelling is a mark: on the value elaboration builds for the variant, and on
//! the pattern that names it.

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_surface::Mark;

use crate::marks::{Kind, Pending};

/// The marks of a variant value written `Sum.V(..)` at span `at`, which elaboration built as
/// `r`. A constructor is the right side of a `let`; a nullary variant's name is either that or
/// an atom an argument or a field takes, and the mark joins whichever it became.
pub(crate) fn value(at: Span, r: &y::Rhs, out: &mut Vec<Pending>) {
    let kinds: &[Kind] = match r {
        y::Rhs::Ctor(_) => &[Kind::Rhs],
        y::Rhs::Atom(y::Atom::Name(..)) => &[Kind::Rhs, Kind::Value],
        _ => &[],
    };
    for kind in kinds {
        out.push(Pending {
            span: at,
            kind: kind.clone(),
            call: None,
            mark: Mark::SumQualified,
        });
    }
}

/// The marks of arm `arm` of a `match` of `arms` arms at span `at`, whose written pattern
/// `written` lowered to `core`: one on each pattern, at any depth, written `Sum.V` where `sum`
/// says `Sum` is a sum of the module that declares `V`.
pub(crate) fn arm(
    at: Span,
    arms: usize,
    arm: usize,
    written: &j::Pat,
    core: &y::Pat,
    sum: &dyn Fn(&str, &str) -> bool,
    out: &mut Vec<Pending>,
) {
    let root = vec![yan_core::path::arm_pattern(arms, arm)];
    pat(at, &root, written, core, sum, out);
}

fn pat(
    at: Span,
    path: &[u32],
    written: &j::Pat,
    core: &y::Pat,
    sum: &dyn Fn(&str, &str) -> bool,
    out: &mut Vec<Pending>,
) {
    if let j::Pat::Path { path: p, .. } = written
        && let [t, v] = p.as_slice()
        && sum(t, v)
    {
        out.push(Pending {
            span: at,
            kind: Kind::Pat(path.to_vec()),
            call: None,
            mark: Mark::SumQualified,
        });
    }
    let kids: Vec<&j::Pat> = match written {
        j::Pat::Path { args: Some(ps), .. } => ps.iter().map(|(_, p)| p).collect(),
        j::Pat::Tuple(ps) => ps.iter().collect(),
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
    for (k, (w, c)) in kids.into_iter().zip(core_kids).enumerate() {
        let mut p = path.to_vec();
        p.push(k as u32);
        pat(at, &p, w, c, sum, out);
    }
}
