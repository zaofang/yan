//! A list block: its elements, laid out as [`Stored`] says, and their count. Native code reads the
//! pointer and the count in place (decision #3178 item 2). An element can take no space, so the
//! count is kept rather than derived from the bytes (#4661).
//!
//! The block has room for a few words behind the header, where the first elements are until they need more. So a short
//! list is one block, and the first elements of one that has just been found are near what found them.

#[allow(unused_imports)]
use crate::os::prelude::*;
use alloc::borrow::Cow;
use core::alloc::Layout;
use core::mem::{ManuallyDrop, MaybeUninit};
use core::ops::{Deref, DerefMut};

use crate::elem::{Elem, Stored};

#[repr(C)]
pub struct List {
    ptr: *mut u8,
    len: usize,
    /// Of the buffer, in words.
    cap: usize,
    /// Bytes per element.
    size: u32,
    /// The words of [`List::in_block`]'s block behind this, and 0 outside one.
    room: u32,
    elem: Option<&'static Elem>,
    /// A `deque`'s `maxlen`, or -1 (`yan_rt::dq`).
    pub(crate) limit: i64,
}

// SAFETY: `List` owns its buffer as a `Vec` does.
unsafe impl Send for List {}
// SAFETY: as above; shared access only reads.
unsafe impl Sync for List {}

/// Byte offsets of the fields native code reads.
pub const LIST_PTR: usize = core::mem::offset_of!(List, ptr);
pub const LIST_LEN: usize = core::mem::offset_of!(List, len);
// Where the release generator finds `size`, of four bytes (`selfhost/llvm/src/listat.yn`).
const _: () = assert!(core::mem::offset_of!(List, size) == 3 * size_of::<usize>());

/// The buffer: words, so that every element is aligned, of which the elements' bytes are
/// initialized.
type Buf = Vec<MaybeUninit<u64>>;

/// The words behind the header of a list that starts empty.
const ROOM: usize = 6;
/// The most words behind a header, for a list whose length is known.
const MOST: usize = 26;

/// The block of a list with `room` words behind it.
fn block(room: usize) -> Layout {
    Layout::from_size_align(size_of::<List>() + 8 * room, align_of::<List>())
        .expect("a small block")
}

impl List {
    /// A block for this list, which [`List::free_block`] frees. Nothing moves the list out of it.
    pub(crate) fn in_block(self) -> *mut List {
        let room = if (self.cap, self.len) == (0, 0) && self.size > 0 {
            ROOM
        } else {
            0
        };
        self.with_room(room)
    }

    /// The block of a list of `len` elements that are all zero.
    pub(crate) fn filled_block(of: Stored, len: usize) -> *mut List {
        let words = len.saturating_mul(of.size()).div_ceil(8);
        if words == 0 || words > MOST {
            return List::filled(of, len).in_block();
        }
        let p = List::new(of).with_room(words);
        // SAFETY: the block has room for `words` words behind the header.
        unsafe {
            (*p).cap = words;
            (*p).ptr.write_bytes(0, 8 * words);
            (*p).len = len;
        }
        p
    }

    /// A block for this list with `room` words behind it, which its `cap` does not count yet.
    fn with_room(mut self, room: usize) -> *mut List {
        // SAFETY: the layout has a header's size at least.
        unsafe {
            let p: *mut List = alloc::alloc::alloc(block(room)).cast();
            if p.is_null() {
                alloc::alloc::handle_alloc_error(block(room));
            }
            if room > 0 {
                (self.ptr, self.room) = (p.add(1).cast(), room as u32);
            }
            p.write(self);
            p
        }
    }

    /// Frees a list and its block.
    ///
    /// # Safety
    /// `p` came from [`List::in_block`], and nothing uses it afterwards.
    pub(crate) unsafe fn free_block(p: *mut List) {
        // SAFETY: the caller's contract; the layout is the one it was made with.
        unsafe {
            (*p).free();
            let room = (*p).room as usize;
            alloc::alloc::dealloc(p.cast(), block(room));
        }
    }

    /// Counts the room in the list's own block, if `bytes` bytes of first elements fit there. A handler of `alloc` is
    /// asked for them even so (R1286), since a program sees that a list without elements has no memory for one.
    fn take_room(&mut self, bytes: usize) {
        let room = self.room as usize;
        if self.home() && self.cap == 0 && bytes <= 8 * room && !crate::bound::handled() {
            self.cap = room;
        }
    }

    /// Whether the elements are in the list's own block, or none has been there yet.
    #[inline]
    fn home(&self) -> bool {
        self.room > 0 && self.ptr.addr() == (&raw const *self).addr() + size_of::<List>()
    }

    /// The elements in a buffer with room for `more` more words, or `None` when the heap has none. The list doesn't
    /// have the buffer yet.
    fn moved(&self, more: usize, fails: bool) -> Option<ManuallyDrop<Buf>> {
        let used = (self.len * self.size()).div_ceil(8);
        let (mut v, n) = (Buf::new(), used.checked_add(more)?);
        match fails {
            true => v.try_reserve(n).ok()?,
            false => v.reserve(n),
        }
        // SAFETY: the elements take `used` words, and another buffer has room for them.
        unsafe { core::ptr::copy_nonoverlapping(self.ptr.cast(), v.as_mut_ptr(), used) };
        Some(ManuallyDrop::new(v))
    }

    pub fn new(of: Stored) -> Self {
        List {
            ptr: core::ptr::dangling_mut::<u64>().cast(),
            len: 0,
            cap: 0,
            size: u32::try_from(of.size()).expect("an element of less than 4 GiB"),
            room: 0,
            elem: of.elem,
            limit: -1,
        }
    }

    /// A list of `len` elements that are all zero.
    pub(crate) fn filled(of: Stored, len: usize) -> Self {
        let mut v = ManuallyDrop::new(vec![0u64; (len * of.size()).div_ceil(8)]);
        List {
            ptr: v.as_mut_ptr().cast(),
            len,
            cap: v.capacity(),
            ..List::new(of)
        }
    }

    /// A list of the elements whose images are `slots`, [`List::stride`] apart.
    pub fn of(of: Stored, slots: Vec<u64>) -> Self {
        let mut l = List::new(of);
        l.put(slots);
        l
    }

    /// A list of images of `words` slots each.
    pub fn images(words: usize, slots: Vec<u64>) -> Self {
        Self::of(Stored::images(words), slots)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    /// Bytes per element.
    fn size(&self) -> usize {
        self.size as usize
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn stored(&self) -> Stored {
        Stored {
            slots: self.words(),
            elem: self.elem,
        }
    }

    /// Slots per element.
    pub fn words(&self) -> usize {
        self.elem.map_or(self.size() / 8, |e| e.slots.len())
    }

    /// Slots between the images of two elements in [`List::slots`] and [`List::edit`]: an element
    /// of no slots has an image of one, so that images count elements.
    pub fn stride(&self) -> usize {
        self.words().max(1)
    }

    fn bytes(&self) -> &[u8] {
        // SAFETY: `ptr` holds `len` initialized elements (dangling when empty).
        unsafe { core::slice::from_raw_parts(self.ptr, self.len * self.size()) }
    }

    fn bytes_mut(&mut self) -> &mut [u8] {
        // SAFETY: as in `bytes`, and `self` is borrowed mutably.
        unsafe { core::slice::from_raw_parts_mut(self.ptr, self.len * self.size()) }
    }

    /// The elements' images.
    pub fn slots(&self) -> Cow<'_, [u64]> {
        match self.elem {
            _ if self.size() == 0 => vec![0; self.len * self.stride()].into(),
            None => {
                // SAFETY: the elements are initialized words.
                unsafe { core::slice::from_raw_parts(self.ptr.cast(), self.len * self.size() / 8) }
                    .into()
            }
            Some(e) => {
                let mut out = Vec::with_capacity(self.len * self.stride());
                for b in self.bytes().chunks_exact(self.size()) {
                    e.unpack(b, &mut out);
                }
                out.into()
            }
        }
    }

    /// The images as a `Vec`, to change them; stored back when the guard drops, unwinding
    /// included. The list is empty meanwhile, so a guard that is never dropped leaks the slots and
    /// frees nothing twice. It costs the length of a list that does not hold images.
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
        if self.words() == 0 {
            return &[0];
        }
        // SAFETY: the caller's contract.
        unsafe { core::slice::from_raw_parts(x, self.words()) }
    }

    /// The slots of the element with image `e` into `out`.
    ///
    /// # Safety
    /// `out` has room for an element's slots.
    pub(crate) unsafe fn give(&self, e: &[u64], out: *mut u64) {
        // SAFETY: the caller's contract; an image has at least `words` slots.
        unsafe { core::ptr::copy_nonoverlapping(e.as_ptr(), out, self.words()) };
    }

    /// A new last element, zero, valid until the list next grows.
    #[inline]
    pub(crate) fn push(&mut self) -> *mut u8 {
        let (at, n) = (self.len * self.size(), self.size());
        if 8 * self.cap - at < n {
            self.grow();
        }
        self.len += 1;
        // SAFETY: the buffer has room for `n` more bytes past `at`, a multiple of `n`. One scalar,
        // the common case, is a single store.
        unsafe {
            let p = self.ptr.add(at);
            match n {
                8 => p.cast::<u64>().write(0),
                4 => p.cast::<u32>().write(0),
                1 => p.write(0),
                _ => core::ptr::write_bytes(p, 0, n),
            }
            p
        }
    }

    /// Room for one more element.
    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        self.take_room(self.size());
        if 8 * self.cap - self.len * self.size() >= self.size() {
            return;
        }
        if self.home() {
            let v = self.moved(self.cap.max(self.size().div_ceil(8)), false);
            let mut v = v.expect("room, or the end of the program");
            (self.ptr, self.cap) = (v.as_mut_ptr().cast(), v.capacity());
            return;
        }
        let used = (self.len * self.size()).div_ceil(8);
        // SAFETY: the parts came from a `Buf`. `reserve` frees nothing when it fails, so the parts
        // stay valid until they are replaced.
        let mut v =
            ManuallyDrop::new(unsafe { Buf::from_raw_parts(self.ptr.cast(), used, self.cap) });
        v.reserve(self.size().div_ceil(8));
        (self.ptr, self.cap) = (v.as_mut_ptr().cast(), v.capacity());
    }

    /// Whether there is room for `n` more elements, made here if the heap has it; when it has not,
    /// the list is as it was.
    pub(crate) fn try_reserve(&mut self, n: usize) -> bool {
        let used = (self.len * self.size()).div_ceil(8);
        let Some(more) = n.checked_mul(self.size()) else {
            return false;
        };
        self.take_room(more);
        if self.home() {
            if 8 * self.cap - self.len * self.size() >= more {
                return true;
            }
            let v = crate::bound::may_fail(|| self.moved(more.div_ceil(8), true));
            let Some(mut v) = v else {
                return false;
            };
            (self.ptr, self.cap) = (v.as_mut_ptr().cast(), v.capacity());
            return true;
        }
        // SAFETY: as in `grow`.
        let mut v =
            ManuallyDrop::new(unsafe { Buf::from_raw_parts(self.ptr.cast(), used, self.cap) });
        let ok = crate::bound::may_fail(|| v.try_reserve(more.div_ceil(8))).is_ok();
        (self.ptr, self.cap) = (v.as_mut_ptr().cast(), v.capacity());
        ok
    }

    /// Element `i`, which is in range.
    pub(crate) fn at(&mut self, i: usize) -> *mut u8 {
        debug_assert!(i < self.len);
        // SAFETY: within the buffer.
        unsafe { self.ptr.add(i * self.size()) }
    }

    pub(crate) fn data(&mut self) -> *mut u8 {
        self.ptr
    }

    /// A new element `i`, zero; later ones shift up.
    pub(crate) fn insert(&mut self, i: usize) -> *mut u8 {
        self.push();
        let (n, i) = (self.size(), i * self.size());
        self.bytes_mut()[i..].rotate_right(n);
        self.at(i.checked_div(n).unwrap_or(0))
    }

    pub(crate) fn remove(&mut self, i: usize) {
        let (n, i) = (self.size(), i * self.size());
        self.bytes_mut()[i..].rotate_left(n);
        self.len -= 1;
    }

    pub(crate) fn reverse(&mut self) {
        let (n, len) = (self.size(), self.len);
        let bytes = self.bytes_mut();
        for i in 0..len / 2 {
            let (a, b) = bytes.split_at_mut((len - 1 - i) * n);
            a[i * n..(i + 1) * n].swap_with_slice(&mut b[..n]);
        }
    }

    /// A list of the elements `from..to`, which are in range.
    pub(crate) fn range(&self, from: usize, to: usize) -> List {
        let (mut l, bytes) = (
            List::new(self.stored()),
            &self.bytes()[from * self.size()..],
        );
        let n = (to - from) * self.size();
        let mut v = ManuallyDrop::new(Buf::with_capacity(n.div_ceil(8)));
        // SAFETY: `n` bytes of the elements, into a buffer with room for them.
        unsafe { core::ptr::copy_nonoverlapping(bytes[..n].as_ptr(), v.as_mut_ptr().cast(), n) };
        (l.ptr, l.cap, l.len) = (v.as_mut_ptr().cast(), v.capacity(), to - from);
        l
    }

    /// The elements `n` times over, or `None` when no buffer can hold them. Elements of zero bytes come
    /// from memory the system has zeroed.
    pub(crate) fn repeat(&self, n: usize) -> Option<List> {
        let one = self.bytes();
        let size = crate::heap::checked_size(one.len(), n, isize::MAX as usize)?;
        let len = self.len.checked_mul(n)?;
        let mut l = List::new(self.stored());
        let words = size.div_ceil(8);
        let mut v = if one.iter().all(|&b| b == 0) {
            let mut zeros = ManuallyDrop::new(vec![0u64; words]);
            // SAFETY: the parts of a `Vec<u64>`, which has the layout of a `Buf`.
            ManuallyDrop::new(unsafe {
                Buf::from_raw_parts(zeros.as_mut_ptr().cast(), 0, zeros.capacity())
            })
        } else {
            let mut v = ManuallyDrop::new(Buf::with_capacity(words));
            let to: *mut u8 = v.as_mut_ptr().cast();
            let mut done = one.len().min(size);
            // SAFETY: the buffer has room for `size` bytes, of which the first `done` are written.
            unsafe {
                core::ptr::copy_nonoverlapping(one.as_ptr(), to, done);
                while done < size {
                    let more = done.min(size - done);
                    core::ptr::copy_nonoverlapping(to, to.add(done), more);
                    done += more;
                }
            }
            v
        };
        (l.ptr, l.cap, l.len) = (v.as_mut_ptr().cast(), v.capacity(), len);
        Some(l)
    }

    /// A list of the elements at `indices`, which are in range.
    pub(crate) fn pick(&self, indices: impl IntoIterator<Item = usize>) -> List {
        let (mut l, n) = (List::new(self.stored()), self.size());
        for i in indices {
            let at = l.push();
            let e = &self.bytes()[i * n..(i + 1) * n];
            // SAFETY: a new element, in another list's buffer.
            unsafe { core::ptr::copy_nonoverlapping(e.as_ptr(), at, n) };
        }
        l
    }

    /// The elements in the order of permutation `p`.
    pub(crate) fn permute(&mut self, p: &[usize]) {
        let to = ManuallyDrop::new(self.pick(p.iter().copied()));
        self.free();
        (self.ptr, self.len, self.cap) = (to.ptr, to.len, to.cap);
    }

    /// Holds the elements as `of` says from now on.
    pub(crate) fn store_as(&mut self, of: Stored) {
        debug_assert_eq!(self.words(), of.slots);
        let v = self.take();
        let of = List::new(of);
        (self.size, self.elem) = (of.size, of.elem);
        self.put(v);
    }

    /// The images, leaving the list empty.
    fn take(&mut self) -> Vec<u64> {
        if self.elem.is_some() || self.size() == 0 || self.home() {
            let v = self.slots().into_owned();
            self.free();
            return v;
        }
        let n = core::mem::take(&mut self.len) * self.size() / 8;
        let cap = core::mem::take(&mut self.cap);
        let p = core::mem::replace(&mut self.ptr, core::ptr::dangling_mut::<u64>().cast());
        // SAFETY: the parts came from a `Vec` of words, all initialized, and `self` no longer
        // holds them.
        unsafe { Vec::from_raw_parts(p.cast(), n, cap) }
    }

    /// Stores images in an empty list.
    fn put(&mut self, v: Vec<u64>) {
        let stride = self.stride();
        debug_assert_eq!((self.len, v.len() % stride), (0, 0));
        let n = v.len() / stride;
        match self.elem {
            _ if self.size() == 0 => self.len = n,
            None => {
                self.free();
                let mut v = ManuallyDrop::new(v);
                (self.ptr, self.cap, self.len) = (v.as_mut_ptr().cast(), v.capacity(), n);
            }
            Some(e) => {
                for image in v.chunks_exact(stride) {
                    let at = self.push();
                    // SAFETY: a new element of `size` bytes, which nothing else borrows.
                    e.pack(image, unsafe {
                        core::slice::from_raw_parts_mut(at, self.size())
                    });
                }
            }
        }
    }

    /// Has the `n` elements at `p` from now on, which it neither frees nor grows in place: its
    /// capacity is 0.
    ///
    /// # Safety
    /// The list is empty, and `p` has `n` of its elements, aligned, that outlive it.
    pub(crate) unsafe fn lend(&mut self, p: *mut u8, n: usize) {
        debug_assert_eq!(self.len, 0);
        self.free();
        if n > 0 {
            (self.ptr, self.len, self.cap) = (p, n, 0);
        }
    }

    /// Frees the buffer, leaving the list empty.
    fn free(&mut self) {
        self.len = 0;
        if self.home() {
            return;
        }
        let cap = core::mem::take(&mut self.cap);
        let p = core::mem::replace(&mut self.ptr, core::ptr::dangling_mut::<u64>().cast());
        // SAFETY: the parts came from a `Buf`, and `self` no longer holds them.
        drop(unsafe { Buf::from_raw_parts(p.cast(), 0, cap) });
    }
}

impl Drop for List {
    fn drop(&mut self) {
        // Its first elements may still lie in the block that it was moved out of.
        assert!(self.room == 0, "a list left its block");
        self.free();
    }
}

impl Clone for List {
    fn clone(&self) -> Self {
        let mut l = self.range(0, self.len);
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
        let v = core::mem::take(&mut *self.v);
        self.list.put(v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changes_through_the_guard_are_kept() {
        let mut l = List::new(Stored::images(1));
        for i in 0..100 {
            l.edit().push(i);
        }
        assert_eq!((l.len(), l.slots()[99]), (100, 99));
        // SAFETY: a new element of one slot.
        unsafe { l.push().cast::<u64>().write(7) };
        assert_eq!((l.len(), l.slots()[100]), (101, 7));
        l.edit().truncate(3);
        assert_eq!(l.clone().slots()[..], [0, 1, 2]);
    }

    #[test]
    fn a_wide_element_is_zeroed_when_pushed() {
        let mut l = List::images(3, vec![1; 9]);
        l.edit().truncate(3);
        l.push();
        assert_eq!((l.len(), &*l.slots()), (2, &[1, 1, 1, 0, 0, 0][..]));
    }

    #[test]
    fn elements_of_no_slots_are_counted() {
        let mut l = List::new(Stored::images(0));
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
        let mut l = List::images(1, vec![1, 2]);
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
        let mut l = List::images(1, vec![1, 2]);
        let mut v = l.edit();
        v.extend(0..1000);
        core::mem::forget(v);
        assert!(l.is_empty());
        l.edit().push(7);
        assert_eq!(l.slots()[..], [7]);
    }

    /// `(bool, i32)`, the `i32` first.
    fn packed() -> Stored {
        Stored::new(2, "8 4u1 0i4")
    }

    #[test]
    fn a_packed_list_gives_images_and_takes_them_back() {
        let images = |n: i64| (0..n).flat_map(|i| [i as u64 & 1, -i as u64]).collect();
        let mut l = List::of(packed(), images(5));
        assert_eq!((l.len(), l.words(), l.data() as usize % 8), (5, 2, 0));
        assert_eq!(l.bytes()[8..13], [0xff, 0xff, 0xff, 0xff, 1]);
        assert_eq!(*l.slots(), images(5));
        l.edit().truncate(6);
        assert_eq!((l.len(), l.clone().slots()), (3, images(3).into()));
        l.store_as(Stored::images(2));
        assert_eq!((l.bytes().len(), &*l.slots()), (48, &*images(3)));
    }

    #[test]
    fn elements_move_whole() {
        for of in [packed(), Stored::images(2)] {
            let mut l = List::of(of, vec![0, 1, 0, 2, 0, 3]);
            let second = |l: &List| l.slots().chunks(2).map(|e| e[1]).collect::<Vec<_>>();
            l.insert(1);
            assert_eq!(second(&l), [1, 0, 2, 3]);
            l.insert(4);
            assert_eq!(second(&l), [1, 0, 2, 3, 0]);
            l.remove(1);
            l.remove(3);
            l.reverse();
            assert_eq!(second(&l), [3, 2, 1]);
            l.permute(&[2, 0, 1]);
            assert_eq!(second(&l), [1, 3, 2]);
            assert_eq!(second(&l.pick([1, 1])), [3, 3]);
        }
    }
}
