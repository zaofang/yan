//! The slots of a list block with a declared layout, so native code reads them in place
//! (decision #3178 item 2): `ptr`, then `len`, then `cap`, as a `Vec<u64>`'s raw parts. Reads go
//! through the slice; changes go through [`Words::vec`], which hands out the `Vec` and stores its
//! parts back when it is dropped, unwinding included.

use std::mem::ManuallyDrop;
use std::ops::{Deref, DerefMut};

#[repr(C)]
pub struct Words {
    ptr: *mut u64,
    len: usize,
    cap: usize,
}

// SAFETY: `Words` owns its buffer as a `Vec<u64>` does.
unsafe impl Send for Words {}
// SAFETY: as above; shared access only reads.
unsafe impl Sync for Words {}

/// Byte offsets of the fields native code reads.
pub const PTR: usize = std::mem::offset_of!(Words, ptr);
pub const LEN: usize = std::mem::offset_of!(Words, len);

impl Words {
    pub fn new() -> Self {
        Vec::new().into()
    }

    /// The slots as a `Vec`, to change them; stored back when the guard drops. `self` is empty
    /// meanwhile, so a guard that is never dropped leaks the slots and frees nothing twice.
    pub fn vec(&mut self) -> WordsMut<'_> {
        let v = std::mem::take(self).into_vec();
        WordsMut {
            words: self,
            v: ManuallyDrop::new(v),
        }
    }

    /// `n` more zero slots at the end, written in place; growing the buffer goes through a `Vec`.
    /// One slot, a push onto a list of one-slot elements, is a single store.
    #[inline]
    pub fn extend_zeroed(&mut self, n: usize) {
        if self.cap - self.len < n {
            self.grow(n);
        }
        // SAFETY: the buffer has room for `n` more words past `len`. Past one slot, all but the
        // last word are cleared at once and the last is stored apart, as `Vec::resize` does.
        unsafe {
            let p = self.ptr.add(self.len);
            if n > 1 {
                std::ptr::write_bytes(p, 0, n - 1);
            }
            if n > 0 {
                p.add(n - 1).write(0);
            }
        }
        self.len += n;
    }

    /// Room for `n` more words.
    #[cold]
    #[inline(never)]
    fn grow(&mut self, n: usize) {
        // SAFETY: the parts came from a `Vec<u64>`. `reserve` frees nothing when it fails, so
        // the parts stay valid until they are replaced.
        let mut v = ManuallyDrop::new(unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) });
        v.reserve(n);
        (self.ptr, self.len, self.cap) = (v.as_mut_ptr(), v.len(), v.capacity());
    }

    pub fn into_vec(self) -> Vec<u64> {
        let w = ManuallyDrop::new(self);
        // SAFETY: the parts came from a `Vec<u64>`, and `w` is not dropped.
        unsafe { Vec::from_raw_parts(w.ptr, w.len, w.cap) }
    }
}

impl Default for Words {
    fn default() -> Self {
        Self::new()
    }
}

impl From<Vec<u64>> for Words {
    fn from(v: Vec<u64>) -> Self {
        let mut v = ManuallyDrop::new(v);
        Words {
            ptr: v.as_mut_ptr(),
            len: v.len(),
            cap: v.capacity(),
        }
    }
}

impl FromIterator<u64> for Words {
    fn from_iter<I: IntoIterator<Item = u64>>(it: I) -> Self {
        it.into_iter().collect::<Vec<_>>().into()
    }
}

impl Deref for Words {
    type Target = [u64];
    fn deref(&self) -> &[u64] {
        // SAFETY: `ptr` holds `len` initialized words (dangling and 0 when empty).
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

impl DerefMut for Words {
    fn deref_mut(&mut self) -> &mut [u64] {
        // SAFETY: as in `deref`, and `self` is borrowed mutably.
        unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
    }
}

impl Drop for Words {
    fn drop(&mut self) {
        // SAFETY: the parts came from a `Vec<u64>`.
        drop(unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) });
    }
}

impl Clone for Words {
    fn clone(&self) -> Self {
        self.to_vec().into()
    }
}

impl std::fmt::Debug for Words {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self[..].fmt(f)
    }
}

impl PartialEq for Words {
    fn eq(&self, o: &Self) -> bool {
        self[..] == o[..]
    }
}

/// [`Words::vec`]'s guard.
pub struct WordsMut<'a> {
    words: &'a mut Words,
    v: ManuallyDrop<Vec<u64>>,
}

impl Deref for WordsMut<'_> {
    type Target = Vec<u64>;
    fn deref(&self) -> &Vec<u64> {
        &self.v
    }
}

impl DerefMut for WordsMut<'_> {
    fn deref_mut(&mut self) -> &mut Vec<u64> {
        &mut self.v
    }
}

impl Drop for WordsMut<'_> {
    fn drop(&mut self) {
        let v = &mut self.v;
        (self.words.ptr, self.words.len, self.words.cap) = (v.as_mut_ptr(), v.len(), v.capacity());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changes_through_the_guard_are_kept() {
        let mut w = Words::new();
        for i in 0..100 {
            w.vec().push(i);
        }
        assert_eq!(w.len(), 100);
        assert_eq!(w[99], 99);
        w.extend_zeroed(2);
        w.extend_zeroed(1);
        assert_eq!((w.len(), w[100], w[101], w[102]), (103, 0, 0, 0));
        w.vec().truncate(3);
        assert_eq!(&w[..], &[0, 1, 2]);
        let c = w.clone();
        assert_eq!(c.into_vec(), vec![0, 1, 2]);
    }

    #[test]
    fn a_panic_under_the_guard_keeps_the_parts() {
        let mut w: Words = vec![1, 2].into();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut v = w.vec();
            v.extend(0..1000);
            panic!("after a reallocation");
        }));
        assert!(r.is_err());
        assert_eq!(w.len(), 1002);
        assert_eq!(w[1001], 999);
    }

    #[test]
    fn a_forgotten_guard_leaves_an_empty_list() {
        let mut w: Words = vec![1, 2].into();
        let mut v = w.vec();
        v.extend(0..1000);
        std::mem::forget(v);
        assert!(w.is_empty());
        w.vec().push(7);
        assert_eq!(&w[..], &[7]);
    }
}
