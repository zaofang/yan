//! Host memory for a run whose own memory is abstract (RFC 0237): blocks that stand for its
//! allocations while C runs, and the memory that C allocated.

use std::cell::UnsafeCell;

/// A host block of `size` bytes, which C may write through the pointers it was given.
pub struct Block {
    words: Box<[UnsafeCell<u64>]>,
    size: usize,
}

impl Block {
    /// A block of zero bytes, 8-aligned. It has a byte past its end, so the address one past the
    /// end is no other block's.
    pub fn new(size: usize) -> Block {
        Block {
            words: (0..size / 8 + 1).map(|_| UnsafeCell::new(0)).collect(),
            size,
        }
    }

    pub fn base(&self) -> u64 {
        self.words.as_ptr() as u64
    }

    pub fn len(&self) -> usize {
        self.size
    }

    pub fn is_empty(&self) -> bool {
        self.size == 0
    }

    #[allow(unsafe_code)]
    pub fn bytes(&self) -> Vec<u8> {
        // SAFETY: the block has `size` initialized bytes, and this thread is not in C.
        unsafe { std::slice::from_raw_parts(self.words.as_ptr().cast(), self.size) }.to_vec()
    }

    /// Replaces the block's bytes by `bytes`, which are as many.
    #[allow(unsafe_code)]
    pub fn fill(&self, bytes: &[u8]) {
        assert_eq!(bytes.len(), self.size);
        // SAFETY: as in `bytes`; the cells allow the write.
        unsafe {
            let to = self.words.as_ptr().cast::<u8>().cast_mut();
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), to, self.size);
        }
    }
}

/// The `n` bytes, 8 or fewer, at `addr` in C's memory, zero-extended. As with [`super::call`], the
/// running program's `unsafe` block asserts that they are readable.
#[allow(unsafe_code)]
pub fn read(addr: u64, n: usize) -> u64 {
    let mut w = [0u8; 8];
    assert!(n <= w.len());
    // SAFETY: the program's contract, as for native code.
    unsafe { std::ptr::copy_nonoverlapping(addr as *const u8, w.as_mut_ptr(), n) };
    u64::from_le_bytes(w)
}

/// Writes the low `n` bytes, 8 or fewer, of `v` at `addr` in C's memory, which the running
/// program's `unsafe` block asserts are writable.
#[allow(unsafe_code)]
pub fn write(addr: u64, n: usize, v: u64) {
    let w = v.to_le_bytes();
    assert!(n <= w.len());
    // SAFETY: the program's contract, as for native code.
    unsafe { std::ptr::copy_nonoverlapping(w.as_ptr(), addr as *mut u8, n) };
}
