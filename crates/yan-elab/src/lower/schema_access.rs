//! Explicit codec schemas name fields even when no source constructor or projection does.

use super::{Lower, Span, Ty};
use std::collections::HashSet;

impl Lower<'_, '_, '_> {
    pub(super) fn codec_fields_visible(&mut self, ty: &Ty, at: Span, wire: bool) -> bool {
        self.codec_fields(ty, at, wire, &mut HashSet::new())
    }

    fn codec_fields(&mut self, ty: &Ty, at: Span, wire: bool, seen: &mut HashSet<String>) -> bool {
        match ty {
            Ty::Data(n) if seen.insert(n.clone()) => {
                if let Some(fs) = self.g.records.get(n) {
                    let before = self.cx.diags.len();
                    if !wire || !self.g.wires.contains(n) {
                        self.name_all_fields(n, at);
                    }
                    self.cx.diags.len() == before
                        && fs.iter().all(|f| self.codec_fields(&f.ty, at, wire, seen))
                } else if let Some(vs) = self.g.sums.get(n) {
                    vs.iter()
                        .flat_map(|(_, fs)| fs)
                        .all(|f| self.codec_fields(&f.ty, at, wire, seen))
                } else {
                    true
                }
            }
            Ty::Tuple(ts) => ts.iter().all(|t| self.codec_fields(t, at, wire, seen)),
            Ty::List(t) | Ty::Option(t) | Ty::Set(t) => self.codec_fields(t, at, wire, seen),
            Ty::Dict(k, v) => {
                self.codec_fields(k, at, wire, seen) && self.codec_fields(v, at, wire, seen)
            }
            _ => true,
        }
    }
}
