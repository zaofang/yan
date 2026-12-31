//! `Arena` (4.7, 5.5) in native code: a block holding the slots `alloc` handed out, each with the
//! thunk that drops its value, freed together with it.

use crate::abi::{yan_rt_alloc, yan_rt_free_env};
#[allow(unused_imports)]
use crate::os::prelude::*;

/// A slot and its `Drop` thunk, 0 when the slot holds no heap blocks.
type Slots = Vec<(*mut u64, u64)>;

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_arena_new() -> *mut Slots {
    let a = Box::into_raw(Box::<Slots>::default());
    crate::heap::block_taken(a as usize, crate::heap::release_box::<Slots>);
    a
}

/// # Safety
/// `a` is from [`yan_rt_arena_new`] and not yet freed; `drop` is 0 or a `Drop` thunk for the
/// value the slot will hold.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_arena_alloc(a: *mut Slots, words: u64, drop: u64) -> *mut u64 {
    let slot = yan_rt_alloc(words);
    // SAFETY: the caller's contract.
    unsafe { (*a).push((slot, drop)) };
    slot
}

/// # Safety
/// `a` is from [`yan_rt_arena_new`], and no `Ref` into it is used afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_arena_free(a: *mut Slots) {
    crate::heap::block_freed(a as usize);
    // SAFETY: the caller's contract.
    let slots = unsafe { Box::from_raw(a) };
    for (s, drop) in slots.into_iter() {
        if drop != 0 {
            // SAFETY: a `Drop` thunk compiled for the value in `s`, which it reads and drops.
            let drop: extern "C" fn(u64, u64, u64) = unsafe { core::mem::transmute(drop as usize) };
            drop(0, 0, s as u64);
        }
        // SAFETY: each slot is from `yan_rt_alloc` and owned by the arena.
        unsafe { yan_rt_free_env(s) };
    }
}
