//! `rt.list_at` inline (decision #3178 item 2): for a list of one slot per element, the
//! element's address from the list block's declared header ([`yan_rt::abi::LIST_PTR`],
//! [`yan_rt::abi::LIST_LEN`], [`yan_rt::abi::LIST_WORDS`]). `yan_rt_list_at` is still called
//! for wider elements, for an index out of range, where it panics, and when an arm may be
//! running, where it tracks the list.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use yan_mir::RtFn;
use yan_rt::abi::{LIST_LEN, LIST_PTR, LIST_WORDS};

use crate::{Gen, RT};

impl Gen<'_, '_> {
    /// The address of element `i` of the list block `l`: `yan_rt_list_at(l, i)`.
    pub(crate) fn list_at(&mut self, l: Value, i: Value) -> Value {
        let flags = MemFlagsData::trusted();
        let (one, check, fast, slow) = (
            self.b.create_block(),
            self.b.create_block(),
            self.b.create_block(),
            self.b.create_block(),
        );
        let done = self.b.create_block();
        let at = self.b.append_block_param(done, types::I64);
        match self.rt.arms {
            // A plain byte load: on every host it is the relaxed atomic load `arms_ran` makes.
            Some(arms) => {
                let arms = self.b.ins().symbol_value(self.rt.ptr, arms);
                let ran = self.b.ins().load(types::I8, flags, arms, 0);
                self.b.ins().brif(ran, slow, &[], one, &[]);
            }
            None => {
                self.b.ins().jump(one, &[]);
            }
        }

        // `element_word` for one slot per element: `i < len`, unsigned, so a negative `i`
        // fails as a huge one. Wider elements take the call.
        self.b.switch_to_block(one);
        let w = self.b.ins().load(types::I64, flags, l, LIST_WORDS as i32);
        let w1 = self.b.ins().icmp_imm_u(IntCC::Equal, w, 1);
        self.b.ins().brif(w1, check, &[], slow, &[]);

        self.b.switch_to_block(check);
        let len = self.b.ins().load(types::I64, flags, l, LIST_LEN as i32);
        let below = self.b.ins().icmp(IntCC::UnsignedLessThan, i, len);
        self.b.ins().brif(below, fast, &[], slow, &[]);

        self.b.switch_to_block(fast);
        let data = self.b.ins().load(types::I64, flags, l, LIST_PTR as i32);
        let off = self.b.ins().ishl_imm_u(i, 3);
        let p = self.b.ins().iadd(data, off);
        self.b.ins().jump(done, &[p.into()]);

        self.b.switch_to_block(slow);
        let f = RT
            .iter()
            .position(|x| *x == RtFn::ListAt)
            .expect("ListAt is in RT");
        let c = self.b.ins().call(self.rt.fns[f], &[l, i]);
        let p = self.b.inst_results(c)[0];
        self.b.ins().jump(done, &[p.into()]);

        self.b.switch_to_block(done);
        at
    }
}
