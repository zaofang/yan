//! The blocks of top-level `Lazy` items (RFC 0139 D2, `RtFn::LazySlot`): one per item, zeroed
//! when first asked for and kept for the whole run. What they reach is not a leak (R1100): the
//! value lives until `main` returns.

use std::collections::HashSet;

use crate::mem::Byte;
use crate::{Machine, Stop, Val};

impl Machine<'_> {
    /// The block of item `index`, `words` zeroed words the first time.
    pub(crate) fn lazy_slot(&mut self, index: i128, words: i128) -> Result<Val, Stop> {
        if let Some(p) = self.lazy_slots.get(&index) {
            return Ok(Val::I(i128::from(*p)));
        }
        let n = 8 * usize::try_from(words).unwrap_or(0);
        let p = self.mem.alloc(n);
        self.mem
            .write(p, &vec![Byte::Init(0); n])
            .ok_or_else(|| Stop::Fault(format!("the block of lazy item {index}")))?;
        self.lazy_slots.insert(index, p);
        Ok(Val::I(i128::from(p)))
    }

    /// The live allocations reachable from the items' blocks: through every initialised word
    /// that is the base of a live allocation, and from a list or map handle to its data.
    pub(crate) fn lazy_reached(&self) -> HashSet<u64> {
        let mut seen: HashSet<u64> = HashSet::new();
        let mut todo: Vec<u64> = self.lazy_slots.values().copied().collect();
        while let Some(a) = todo.pop() {
            if !seen.insert(a) {
                continue;
            }
            if let Some(l) = self.lists.get(&a) {
                todo.push(l.data());
            }
            if let Some(m) = self.maps.get(&a) {
                todo.push(m.data());
            }
            let Some(bytes) = self.mem.len(a).and_then(|n| self.mem.read(a, n)) else {
                continue;
            };
            for c in bytes.chunks_exact(8) {
                let mut w = [0u8; 8];
                let init = w.iter_mut().zip(c).all(|(d, b)| match b {
                    Byte::Init(x) => {
                        *d = *x;
                        true
                    }
                    _ => false,
                });
                let w = u64::from_le_bytes(w);
                if init
                    && let Some(id) = self.mem.find(w)
                    && self.mem.base(id) == w
                    && self.mem.is_live(id)
                {
                    todo.push(w);
                }
            }
        }
        seen
    }
}
