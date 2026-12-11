//! Taking back what a lowering added to the module's state, so that a lowering whose result is
//! discarded leaves nothing behind and charges nothing (#3450): the next lowering of the same
//! body starts from the same diagnostics, instances, expansion counters and stage-0 allowance.

use std::collections::{HashMap, HashSet};

use yan_diag::Span;

use crate::{Cx, Globals, derived, reflect};

/// What a lowering adds to the module's state, taken before it so that the lowering can be
/// discarded: an inference lowering, or a body lowering that a retry replaces.
pub(crate) struct Pass {
    diags: usize,
    marks: usize,
    lits: usize,
    origins: usize,
    nondet_ops: usize,
    generated: usize,
    instances: HashSet<String>,
    sub_n: u32,
    unroll: yan_core::budget::Work,
    reflected: HashMap<(Span, Option<derived::Site>), Vec<reflect::Field>>,
    sequences: HashMap<(Span, Option<derived::Site>), Vec<i128>>,
    field_sites: HashSet<Span>,
}

impl Pass {
    pub(crate) fn take(g: &Globals, cx: &Cx) -> Self {
        Pass {
            diags: cx.diags.len(),
            marks: cx.marks.len(),
            lits: cx.lits.len(),
            origins: cx.origins.len(),
            nondet_ops: cx.nondet_ops,
            generated: g.generated.borrow().len(),
            instances: g.instances.borrow().keys().cloned().collect(),
            sub_n: g.sub_n.get(),
            unroll: cx.unroll.clone(),
            reflected: cx.reflected.clone(),
            sequences: cx.sequences.clone(),
            field_sites: cx.field_sites.clone(),
        }
    }

    pub(crate) fn restore(&self, g: &Globals, cx: &mut Cx) {
        cx.diags.truncate(self.diags);
        cx.marks.truncate(self.marks);
        cx.lits.truncate(self.lits);
        cx.origins.truncate(self.origins);
        cx.nondet_ops = self.nondet_ops;
        g.generated.borrow_mut().truncate(self.generated);
        g.instances
            .borrow_mut()
            .retain(|k, _| self.instances.contains(k));
        g.sub_n.set(self.sub_n);
        cx.unroll = self.unroll.clone();
        cx.reflected.clone_from(&self.reflected);
        cx.sequences.clone_from(&self.sequences);
        cx.field_sites.clone_from(&self.field_sites);
    }
}
