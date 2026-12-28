//! A clamped slice back from its std call (#2835). Elaboration (`K::Slice` in yan-elab's
//! `lower/rhs.rs` and `lower/view.rs`) lowers `xs[a:b:c]` on a `list` to
//! `std.list.slice_clamped(xs, a, b, c)`, and `v[a:b]` on a `View` or a `MutView` to
//! `std.slices.slice_clamped(v, a, b)` or `std.mut_slices.slice_clamped(v, a, b)`, an absent
//! bound `None`. A written `xs.slice_clamped(a, b, c)` has the same tree and carries `Method`, so
//! the slice is the default printing and `Method` keeps the call, as `d[k]` and `d.index(k)` do.

use super::*;

/// The std modules whose `slice_clamped` a slice lowers to, with the number of bounds it takes.
const SLICED: [(&str, usize); 3] = [("list", 3), ("slices", 2), ("mut_slices", 2)];

impl Fold<'_> {
    /// `xs[a:b:c]` for a call `c` of `std.{module}.{f}` that a slice lowers to, or the method
    /// call it was written as; `None` for any other call.
    pub(super) fn clamped_slice(&mut self, c: &y::Call, module: &str, f: &str) -> R<Option<Expr>> {
        let Some(&(_, n)) = SLICED.iter().find(|(m, _)| *m == module) else {
            return Ok(None);
        };
        let vals = self.values(c);
        if f != "slice_clamped" || vals.len() != n + 1 || c.args.len() != vals.len() {
            return Ok(None);
        }
        let recv = self.atom(vals[0])?;
        if self.marks.spelling(c) == Some(Mark::Method) {
            let args = self.std_args(c, &format!("std.{module}.{f}"), 1)?;
            return Ok(Some(call(attr(recv, f), args)));
        }
        let mut bounds = Vec::with_capacity(3);
        for v in &vals[1..] {
            let b = self.atom(v)?;
            bounds.push((!matches!(b.kind, ExprKind::Lit(Lit::None))).then(|| Box::new(b)));
        }
        bounds.resize(3, None);
        let step = bounds[2].is_some();
        let parts = <[_; 3]>::try_from(bounds).expect("three bounds");
        Ok(Some(e(ExprKind::Slice(Box::new(recv), parts, step))))
    }
}
