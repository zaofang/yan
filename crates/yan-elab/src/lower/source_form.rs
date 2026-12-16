//! Borrow rules about how the source is written, which only elaboration sees (#3637 item 7).
//! Yan Core loses both: `&q.a` lowers by copy-back to a temporary of its own (R903), so
//! `&q` beside `&q.a` is no overlap there (#3633), and every closure capture carries its
//! convention, so a `var` captured by reference is a source form (#3630). The loan analysis in
//! `yan-check` owns every other borrow rule (RFC 0191 D5.1).

use super::*;

/// An `inout` argument already passed in a call: its root, the fields it projects, and whether
/// it is fields only.
pub(super) type Inout = (String, Vec<String>, bool);

impl Lower<'_, '_, '_> {
    /// E402 when the `inout` place `pl` and one already in `inouts` overlap, since one is a
    /// prefix of the other: `&q` and `&q.a` (4.3); then `pl` joins `inouts`.
    pub(super) fn inout_overlap(&mut self, inouts: &mut Vec<Inout>, pl: &Place, sp: Span) {
        let key: Vec<String> = pl
            .projs
            .iter()
            .map_while(|p| match p {
                Proj::Field(f, _) => Some(f.clone()),
                _ => None,
            })
            .collect();
        let whole = key.len() == pl.projs.len();
        let overlaps = inouts.iter().any(|(r, fs, w)| {
            *r == pl.root && ((*w && key.starts_with(fs)) || (whole && fs.starts_with(&key)))
        });
        if overlaps {
            let msg = yan_diag::message("E402.place_overlaps_another", &[("root", &pl.root)]);
            self.err("E402", sp, msg);
        }
        inouts.push((pl.root.clone(), key, whole));
    }

    /// E406 at the first `var` local the escaping lambda `e` captures, which it would capture
    /// by reference (4.6).
    pub(super) fn var_capture(&mut self, e: &j::Expr) {
        let j::ExprKind::Lambda(ps, body) = &e.kind else {
            return;
        };
        let mut hit = None;
        walk(body, &mut |x| {
            if let j::ExprKind::Name(n) = &x.kind
                && hit.is_none()
                && self.mutable.contains(n)
                && self.locals.contains_key(n)
                && !ps.contains(n)
            {
                hit = Some((n.clone(), x.span));
            }
        });
        if let Some((n, sp)) = hit {
            self.err("E406", sp, yan_diag::message("E406", &[("n", &n)]));
        }
    }
}
