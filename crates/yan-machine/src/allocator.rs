//! The contracts of `core.mem.Allocator` under `--ub` (5.5, R1284). The machine holds the live
//! blocks of each allocator value and looks at every call of its methods: at what `alloc` and
//! `remap` return (item 17), and at the block that `resize`, `remap` and `free` are given (item
//! 16). Two copies of an allocator are the same one, since `self` is a shared handle.

use std::collections::{BTreeMap, HashMap};

use yan_mir::Func;

use crate::{Machine, Stop, Val};

/// An allocator: its type, and the slots of its value.
type Key = (String, Vec<i128>);

/// The live blocks of an allocator, by address: the size and the alignment of each.
type Blocks = BTreeMap<u64, (u64, u64)>;

#[derive(Default)]
pub(crate) struct Allocators(HashMap<Key, Blocks>);

/// A call of an allocator's method that has not returned.
pub(crate) enum Call {
    Alloc(Key, u64, u64),
    Resize(Key, u64, u64),
    Remap(Key, u64, u64, u64),
}

fn slot(v: &Val) -> i128 {
    match *v {
        Val::F(x) => x.to_bits().into(),
        v => v.int(),
    }
}

fn broken(what: &str) -> Stop {
    Stop::Ub(
        16,
        format!("a call of an allocator breaks its contract: {what}"),
    )
}

fn wrong(of: &str, what: String) -> Stop {
    Stop::Ub(17, format!("the `Allocator` of `{of}` returned {what}"))
}

impl Machine<'_> {
    /// Looks at a call of `f` with `args`; the call to give [`Machine::allocator_returned`].
    pub(crate) fn allocator_called(
        &mut self,
        f: &Func,
        args: &[Val],
    ) -> Result<Option<Call>, Stop> {
        let Some(of) = f.allocator.as_ref().filter(|_| self.ub) else {
            return Ok(None);
        };
        let given = match f.name.as_str() {
            "alloc" => 2,
            "free" => 3,
            "resize" | "remap" => 4,
            // A method that the impl adds beside the trait's (R1289).
            _ => return Ok(None),
        };
        let (this, given) = args.split_at(args.len() - given);
        let key = (of.clone(), this.iter().map(slot).collect());
        let n: Vec<u64> = given.iter().map(|v| v.int() as u64).collect();
        let request = |size: u64, align: u64| {
            if size == 0 || size > i64::MAX as u64 {
                return Err(broken("the size is not positive"));
            }
            if !align.is_power_of_two() {
                return Err(broken(&format!("the alignment {align} is no power of two")));
            }
            match size.checked_next_multiple_of(align) {
                Some(s) if s <= i64::MAX as u64 => Ok(()),
                _ => Err(broken("the size is too large")),
            }
        };
        if f.name == "alloc" {
            request(n[0], n[1])?;
            return Ok(Some(Call::Alloc(key, n[0], n[1])));
        }
        let (block, size, align) = (n[0], n[1], n[2]);
        let held = self.allocators.0.entry(key.clone()).or_default();
        match held.get(&block) {
            Some(&(s, a)) if (s, a) == (size, align) => {}
            Some((s, a)) => {
                return Err(broken(&format!(
                    "`{}` of a block of {s} bytes aligned to {a} as one of {size} aligned to {align}",
                    f.name
                )));
            }
            None => {
                return Err(broken(&format!(
                    "`{}` of a block that this allocator does not hold",
                    f.name
                )));
            }
        }
        if f.name == "free" {
            held.remove(&block);
            return Ok(None);
        }
        request(n[3], align)?;
        Ok(Some(match f.name.as_str() {
            "resize" => Call::Resize(key, block, n[3]),
            _ => Call::Remap(key, block, n[3], align),
        }))
    }

    /// Looks at what the call `c` returned, `out`: a `bool`, or a `Result` whose first slot is 0
    /// for `Ok` and whose second is then the block.
    pub(crate) fn allocator_returned(&mut self, c: Call, out: &[Val]) -> Result<(), Stop> {
        let ok = out[0].int() == 0;
        match c {
            Call::Resize(key, block, new) => {
                if out[0].truth() {
                    let held = self.allocators.0.entry(key).or_default();
                    held.entry(block).and_modify(|b| b.0 = new);
                }
                Ok(())
            }
            Call::Alloc(key, size, align) if ok => self.block_made(key, out[1], size, align),
            Call::Remap(key, old, new, align) if ok => {
                self.allocators
                    .0
                    .entry(key.clone())
                    .or_default()
                    .remove(&old);
                let at = out[1].int() as u64;
                // The default `remap` took the block through `alloc`, which has looked at it.
                if self.allocators.0[&key].get(&at) == Some(&(new, align)) {
                    return Ok(());
                }
                self.block_made(key, out[1], new, align)
            }
            Call::Alloc(..) | Call::Remap(..) => Ok(()),
        }
    }

    fn block_made(&mut self, key: Key, p: Val, size: u64, align: u64) -> Result<(), Stop> {
        let at = p.int() as u64;
        if !at.is_multiple_of(align) {
            return Err(wrong(
                &key.0,
                format!("a block that is not aligned to {align}"),
            ));
        }
        if !matches!(p, Val::P(_, prov) if prov != 0) || !self.mem.contains(at, size as usize) {
            return Err(wrong(
                &key.0,
                format!("a block of {size} bytes that is not inside one live allocation"),
            ));
        }
        let held = self.allocators.0.entry(key.clone()).or_default();
        // The held blocks are apart, so the last one that starts before the end reaches furthest.
        if let Some((from, (n, _))) = held.range(..at + size).next_back()
            && from + n > at
        {
            return Err(wrong(&key.0, "a block that overlaps a live one".into()));
        }
        held.insert(at, (size, align));
        Ok(())
    }
}
