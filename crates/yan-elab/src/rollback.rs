//! Taking back what a lowering added to the module's state, so that a lowering whose result is
//! discarded leaves nothing behind and charges nothing (#3450): the next lowering of the same
//! body starts from the same diagnostics, instances, expansion counters and stage-0 allowance.
//! Instances are taken back by the order they were made, so taking and restoring cost what the
//! lowering added rather than the module's instance table. The `#for` sequences are not kept, as
//! only `reflect::expand` writes them, before any body is lowered.

use std::collections::HashSet;

use yan_diag::Span;

use crate::{Cx, Globals};

/// What a lowering adds to the module's state, taken before it so that the lowering can be
/// discarded: an inference lowering, or a body lowering that a retry replaces.
pub(crate) struct Pass {
    diags: usize,
    marks: usize,
    lits: usize,
    origins: usize,
    nondet_ops: usize,
    generated: usize,
    instances: usize,
    sub_n: u32,
    unroll: yan_core::budget::Work,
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
            instances: g.instance_order.borrow().len(),
            sub_n: g.sub_n.get(),
            unroll: cx.unroll.clone(),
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
        let mut instances = g.instances.borrow_mut();
        for n in g.instance_order.borrow_mut().drain(self.instances..) {
            instances.remove(&n);
        }
        drop(instances);
        g.sub_n.set(self.sub_n);
        cx.unroll = self.unroll.clone();
        cx.field_sites.clone_from(&self.field_sites);
    }
}
