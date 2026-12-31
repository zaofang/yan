//! Top-level `Lazy` items in native code (RFC 0139 D2). Each item has a block the runtime keeps
//! for the process, by the item's index in the module: zeroed words the first time native code
//! asks for it, the state word and the value's words. The blocks the item's initializer takes and
//! has not freed when it returns, and the item's own block, hold its value, which lives until
//! `main` returns, so the `live: N` report does not count them (R1100).

use crate::os::HashSet;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::os::{Mutex, PoisonError};
use core::cell::Cell;
use core::sync::atomic::{AtomicBool, Ordering::Relaxed};

static SLOTS: Mutex<Vec<usize>> = Mutex::new(Vec::new());
/// The blocks that hold the value of some item.
static HELD: Held = Held::new();

crate::os::per_thread! {
    /// How many initializers this thread is running.
    static RUNNING: Cell<u32> = const { Cell::new(0) };
}

/// A set of blocks, with a flag set once one is held, so a program without items never takes
/// the lock to free a block.
struct Held {
    set: Mutex<Option<HashSet<usize>>>,
    any: AtomicBool,
}

impl Held {
    const fn new() -> Self {
        Held {
            set: Mutex::new(None),
            any: AtomicBool::new(false),
        }
    }

    fn hold(&self, p: usize) {
        self.any.store(true, Relaxed);
        let mut set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
        set.get_or_insert_with(HashSet::new).insert(p);
    }

    fn free(&self, p: usize) {
        if self.any.load(Relaxed) {
            let mut set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
            if let Some(s) = set.as_mut() {
                s.remove(&p);
            }
        }
    }

    fn len(&self) -> usize {
        if !self.any.load(Relaxed) {
            return 0;
        }
        let set = self.set.lock().unwrap_or_else(PoisonError::into_inner);
        set.as_ref().map_or(0, HashSet::len)
    }
}

/// The block of item `index`, `words` zeroed words the first time any thread asks.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_lazy_slot(index: u64, words: u64) -> *mut u64 {
    let mut slots = SLOTS.lock().unwrap_or_else(PoisonError::into_inner);
    let i = index as usize;
    if slots.len() <= i {
        slots.resize(i + 1, 0);
    }
    if slots[i] == 0 {
        let p = crate::abi::yan_rt_alloc(words) as usize;
        HELD.hold(p);
        slots[i] = p;
    }
    slots[i] as *mut u64
}

/// An initializer starts (`1`) or has returned (`0`) on this thread.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_lazy_init(start: u64) {
    // The value lives for the whole run, so no handler of `alloc` serves it.
    crate::bound::lazy(start);
    RUNNING.with(|r| {
        r.set(if start != 0 {
            r.get() + 1
        } else {
            r.get().saturating_sub(1)
        })
    });
}

/// Whether an initializer is running on this thread. An arm that it starts on a thread of its own
/// runs it too.
pub(crate) fn running() -> bool {
    RUNNING.with(Cell::get) > 0
}

/// `heap::block_taken`: a block an initializer takes may hold its item's value.
pub(crate) fn taken(p: usize) {
    if running() {
        HELD.hold(p);
    }
}

/// `heap::block_freed`: a freed block holds nothing.
pub(crate) fn freed(p: usize) {
    HELD.free(p);
}

/// How many live blocks hold the value of an item.
pub(crate) fn held() -> usize {
    HELD.len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_slot_is_made_once_and_zeroed() {
        let slot = yan_rt_lazy_slot(7, 2) as usize;
        assert_eq!(yan_rt_lazy_slot(7, 2) as usize, slot);
        // SAFETY: the block has two zeroed words.
        assert_eq!(unsafe { *(slot as *const u64) }, 0);
    }

    #[test]
    fn a_held_block_is_freed_once() {
        let held = Held::new();
        assert_eq!(held.len(), 0);
        held.hold(0x10);
        held.hold(0x20);
        held.free(0x20);
        held.free(0x30);
        assert_eq!(held.len(), 1);
        held.free(0x10);
        assert_eq!(held.len(), 0);
    }

    #[test]
    fn only_an_initializer_holds_what_it_takes() {
        assert!(!running());
        yan_rt_lazy_init(1);
        assert!(running());
        yan_rt_lazy_init(0);
        assert!(!running());
    }
}
