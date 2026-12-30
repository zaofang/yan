//! A list block: its elements' slots and their count. Native code reads the pointer and the count
//! in place (decision #3178 item 2). An element of no slots takes no space, so the count is kept
//! rather than derived from the slots (#1522).

use std::borrow::Cow;
use std::mem::ManuallyDrop;
use std::ops::{Deref, DerefMut};

#[repr(C)]
pub struct List {
    ptr: *mut u64,
    len: usize,
    /// Of the buffer, in slots.
    cap: usize,
    /// Slots per element.
    words: usize,
    /// A `deque`'s `maxlen`, or -1 (`yan_rt::dq`).
    pub(crate) limit: i64,
}

// SAFETY: `List` owns its buffer as a `Vec<u64>` does.
unsafe impl Send for List {}
// SAFETY: as above; shared access only reads.
unsafe impl Sync for List {}

/// Byte offsets of the fields native code reads.
pub const LIST_PTR: usize = std::mem::offset_of!(List, ptr);
pub const LIST_LEN: usize = std::mem::offset_of!(List, len);

impl List {
    pub fn new(words: usize) -> Self {
        Self::of(words, Vec::new())
    }

    /// A list of the elements whose images are `slots`, [`List::stride`] apart.
    pub fn of(words: usize, slots: Vec<u64>) -> Self {
        let mut l = List {
            ptr: std::ptr::dangling_mut(),
            len: 0,
            cap: 0,
            words,
            limit: -1,
        };
        l.put(slots);
        l
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn words(&self) -> usize {
        self.words
    }

    /// Slots between the images of two elements in [`List::slots`] and [`List::edit`]: an element
    /// of no slots has an image of one, so that images count elements.
    pub fn stride(&self) -> usize {
        self.words.max(1)
    }

    /// The elements' images.
    pub fn slots(&self) -> Cow<'_, [u64]> {
        if self.words == 0 {
            return vec![0; self.len].into();
        }
        // SAFETY: `ptr` holds `len` elements of `words` initialized slots (dangling when empty).
        unsafe { std::slice::from_raw_parts(self.ptr, self.len * self.words) }.into()
    }

    /// The images as a `Vec`, to change them; stored back when the guard drops, unwinding
    /// included. The list is empty meanwhile, so a guard that is never dropped leaks the slots and
    /// frees nothing twice.
    pub fn edit(&mut self) -> Edit<'_> {
        let v = self.take();
        Edit {
            list: self,
            v: ManuallyDrop::new(v),
        }
    }

    /// The image of an element whose slots are at `x`.
    ///
    /// # Safety
    /// `x` holds the slots of an element.
    pub(crate) unsafe fn image<'a>(&self, x: *const u64) -> &'a [u64] {
        if self.words == 0 {
            return &[0];
        }
        // SAFETY: the caller's contract.
        unsafe { std::slice::from_raw_parts(x, self.words) }
    }

    /// The slots of the element with image `e` into `out`.
    ///
    /// # Safety
    /// `out` has room for an element.
    pub(crate) unsafe fn give(&self, e: &[u64], out: *mut u64) {
        // SAFETY: the caller's contract; an image has at least `words` slots.
        unsafe { std::ptr::copy_nonoverlapping(e.as_ptr(), out, self.words) };
    }

    /// The slots of a new last element, zero, valid until the list next grows.
    #[inline]
    pub(crate) fn push(&mut self) -> *mut u64 {
        let (at, w) = (self.len * self.words, self.words);
        if self.cap - at < w {
            self.grow();
        }
        self.len += 1;
        // SAFETY: the buffer has room for `w` more slots past `at`. Past one slot, all but the
        // last are cleared at once and the last is stored apart, as `Vec::resize` does.
        unsafe {
            let p = self.ptr.add(at);
            if w > 1 {
                std::ptr::write_bytes(p, 0, w - 1);
            }
            if w > 0 {
                p.add(w - 1).write(0);
            }
            p
        }
    }

    /// Room for one more element.
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let n = self.len * self.words;
        // SAFETY: the parts came from a `Vec<u64>`. `reserve` frees nothing when it fails, so
        // the parts stay valid until they are replaced.
        let mut v = ManuallyDrop::new(unsafe { Vec::from_raw_parts(self.ptr, n, self.cap) });
        v.reserve(self.words);
        (self.ptr, self.cap) = (v.as_mut_ptr(), v.capacity());
    }

    /// The slots of element `i`, which is in range.
    pub(crate) fn at(&mut self, i: usize) -> *mut u64 {
        debug_assert!(i < self.len);
        // SAFETY: within the buffer.
        unsafe { self.ptr.add(i * self.words) }
    }

    pub(crate) fn data(&mut self) -> *mut u64 {
        self.ptr
    }

    /// The images, leaving the list empty.
    fn take(&mut self) -> Vec<u64> {
        let n = std::mem::take(&mut self.len);
        let cap = std::mem::take(&mut self.cap);
        let p = std::mem::replace(&mut self.ptr, std::ptr::dangling_mut());
        if self.words == 0 {
            return vec![0; n];
        }
        // SAFETY: the parts came from a `Vec<u64>`, and `self` no longer holds them.
        unsafe { Vec::from_raw_parts(p, n * self.words, cap) }
    }

    /// Stores images in an empty list.
    fn put(&mut self, v: Vec<u64>) {
        debug_assert_eq!((self.cap, v.len() % self.stride()), (0, 0));
        self.len = v.len() / self.stride();
        if self.words > 0 {
            let mut v = ManuallyDrop::new(v);
            (self.ptr, self.cap) = (v.as_mut_ptr(), v.capacity());
        }
    }
}

impl Drop for List {
    fn drop(&mut self) {
        drop(self.take());
    }
}

impl Clone for List {
    fn clone(&self) -> Self {
        let mut l = Self::of(self.words, self.slots().into_owned());
        l.limit = self.limit;
        l
    }
}

/// [`List::edit`]'s guard.
pub struct Edit<'a> {
    list: &'a mut List,
    v: ManuallyDrop<Vec<u64>>,
}

impl Deref for Edit<'_> {
    type Target = Vec<u64>;
    fn deref(&self) -> &Vec<u64> {
        &self.v
    }
}

impl DerefMut for Edit<'_> {
    fn deref_mut(&mut self) -> &mut Vec<u64> {
        &mut self.v
    }
}

impl Drop for Edit<'_> {
    fn drop(&mut self) {
        let v = std::mem::take(&mut *self.v);
        self.list.put(v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changes_through_the_guard_are_kept() {
        let mut l = List::new(1);
        for i in 0..100 {
            l.edit().push(i);
        }
        assert_eq!((l.len(), l.slots()[99]), (100, 99));
        // SAFETY: a new element of one slot.
        unsafe { l.push().write(7) };
        assert_eq!((l.len(), l.slots()[100]), (101, 7));
        l.edit().truncate(3);
        assert_eq!(l.clone().slots()[..], [0, 1, 2]);
    }

    #[test]
    fn a_wide_element_is_zeroed_when_pushed() {
        let mut l = List::of(3, vec![1; 9]);
        l.edit().truncate(3);
        l.push();
        assert_eq!((l.len(), &*l.slots()), (2, &[1, 1, 1, 0, 0, 0][..]));
    }

    #[test]
    fn elements_of_no_slots_are_counted() {
        let mut l = List::new(0);
        for _ in 0..3 {
            l.push();
        }
        assert_eq!((l.len(), l.slots().len()), (3, 3));
        l.edit().pop();
        assert_eq!((l.len(), l.clone().len()), (2, 2));
        assert!(!l.is_empty());
    }

    #[test]
    fn a_panic_under_the_guard_keeps_the_parts() {
        let mut l = List::of(1, vec![1, 2]);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut v = l.edit();
            v.extend(0..1000);
            panic!("after a reallocation");
        }));
        assert!(r.is_err());
        assert_eq!((l.len(), l.slots()[1001]), (1002, 999));
    }

    #[test]
    fn a_forgotten_guard_leaves_an_empty_list() {
        let mut l = List::of(1, vec![1, 2]);
        let mut v = l.edit();
        v.extend(0..1000);
        std::mem::forget(v);
        assert!(l.is_empty());
        l.edit().push(7);
        assert_eq!(l.slots()[..], [7]);
    }
}
