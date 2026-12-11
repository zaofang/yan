//! `rt.list_at` inline (decision #3178 item 2): the element's address from the list block's
//! declared header ([`yan_rt::abi::LIST_PTR`], [`yan_rt::abi::LIST_LEN`]) and the element's
//! slot count, which MIR passes as a constant (#3345). `yan_rt_list_at` is still called for an
//! index out of range, where it panics, for elements of no slots, and when an arm may be
//! running, where it tracks the list.

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, Value, types};
use yan_mir::RtFn;
use yan_rt::abi::{LIST_LEN, LIST_PTR};

use crate::{Gen, RT};

impl Gen<'_, '_> {
    /// The address of element `i` of the list block `l`, whose elements are `words` slots:
    /// `yan_rt_list_at(l, i)`.
    pub(crate) fn list_at(&mut self, l: Value, i: Value, words: i64) -> Value {
        let flags = MemFlagsData::trusted();
        let (check, fast, slow) = (
            self.b.create_block(),
            self.b.create_block(),
            self.b.create_block(),
        );
        self.b.set_cold_block(slow);
        let done = self.b.create_block();
        let at = self.b.append_block_param(done, types::I64);
        match self.rt.arms {
            // A plain byte load: on every host it is the relaxed atomic load `arms_ran` makes.
            Some(arms) if words > 0 => {
                let arms = self.b.ins().symbol_value(self.rt.ptr, arms);
                let ran = self.b.ins().load(types::I8, flags, arms, 0);
                self.b.ins().brif(ran, slow, &[], check, &[]);
            }
            _ if words > 0 => {
                self.b.ins().jump(check, &[]);
            }
            _ => {
                self.b.ins().jump(slow, &[]);
            }
        }

        // `element_word`: `i < len / words`, unsigned, so a negative `i` fails as a huge one.
        // Cranelift divides by the constant with a multiply.
        self.b.switch_to_block(check);
        let len = self.b.ins().load(types::I64, flags, l, LIST_LEN as i32);
        let n = if words == 1 {
            len
        } else {
            self.b.ins().udiv_imm_u(len, words)
        };
        let below = self.b.ins().icmp(IntCC::UnsignedLessThan, i, n);
        self.b.ins().brif(below, fast, &[], slow, &[]);

        self.b.switch_to_block(fast);
        let data = self.b.ins().load(types::I64, flags, l, LIST_PTR as i32);
        let off = self.b.ins().imul_imm_u(i, words * 8);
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
