//! The marks of a `log` call's fields (#2836). `log.info(msg, key=value)` lowers each value as
//! the f-string `f"{value}"`, which the source did not write: a `str` value would carry the
//! `Interpolated` mark (R1356) that keeps a written `f"{s}"`, and print back as one.

use yan_hir as j;
use yan_surface::Mark;

use crate::marks::{Kind, Pending};

/// Drop from `marks[from..]` the `Interpolated` mark of each keyword field of `args` whose value
/// is not itself a written f-string: lowering made that f-string, not the source.
pub(crate) fn unwritten(args: &[j::Arg], marks: &mut Vec<Pending>, from: usize) {
    let made: Vec<_> = args
        .iter()
        .filter(|a| a.name.is_some())
        .filter_map(|a| match &a.kind {
            j::ArgKind::Expr(e) if !matches!(e.kind, j::ExprKind::FStr { .. }) => Some(e.span),
            _ => None,
        })
        .collect();
    let mut at = 0;
    marks.retain(|m| {
        at += 1;
        at <= from
            || !(m.kind == Kind::Value && m.mark == Mark::Interpolated && made.contains(&m.span))
    });
}
