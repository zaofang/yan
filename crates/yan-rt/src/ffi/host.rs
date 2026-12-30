//! Host memory for a run whose own memory is abstract (RFC 0237): blocks that stand for its
//! allocations while C runs, the memory that C allocated, and the functions C calls back.

use std::cell::{Cell, UnsafeCell};
use std::ptr::NonNull;

use super::{CALLBACK_INTS, FLOATS};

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

/// One call that C makes of a function of the program.
pub struct Entered {
    /// The context the function was passed with.
    pub ctx: i64,
    /// C calls the function that drops the context, not the callback.
    pub release: bool,
    /// The integer registers before the context.
    pub ints: Vec<i64>,
    pub floats: [f64; FLOATS],
}

/// Runs what C calls; its result is the bits of the result register.
pub type Handler<'a> = dyn FnMut(Entered) -> u64 + 'a;

thread_local! {
    /// The handler of the innermost C call this thread is in, until C calls it.
    static HANDLER: Cell<Option<NonNull<Handler<'static>>>> = const { Cell::new(None) };
}

/// Makes the C call `f`, during which C's calls of an [`entry`] run `h`. They come one inside the
/// other: while `h` runs, only a C call it makes itself has a handler.
#[allow(unsafe_code)]
pub fn with_handler<T>(h: &mut Handler<'_>, f: impl FnOnce() -> T) -> T {
    let h: NonNull<Handler<'_>> = NonNull::from(h);
    // SAFETY: only the lifetime changes, and the pointer leaves the cell before `h` ends.
    let h = unsafe { std::mem::transmute::<NonNull<Handler<'_>>, NonNull<Handler<'static>>>(h) };
    struct Restore(Option<NonNull<Handler<'static>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            HANDLER.set(self.0);
        }
    }
    let _outer = Restore(HANDLER.replace(Some(h)));
    f()
}

#[allow(unsafe_code)]
fn enter(n: usize, release: bool, ints: [i64; CALLBACK_INTS + 1], floats: [f64; FLOATS]) -> u64 {
    let Some(h) = HANDLER.take() else {
        // C called outside every extern call of this thread: from a thread it started, or after
        // `main` returned. There is no program to run it in.
        eprintln!("tool failure: C called back into the program from outside an extern call");
        std::process::abort()
    };
    let e = Entered {
        ctx: ints[n],
        release,
        ints: ints[..n].to_vec(),
        floats,
    };
    // SAFETY: `with_handler` is on this thread's stack with its exclusive borrow of the handler,
    // and the cell is empty until this call returns, so this is the only use of it.
    let r = unsafe { (*h.as_ptr())(e) };
    HANDLER.set(Some(h));
    r
}

macro_rules! entries {
    ($name:ident, $ret:ty, |$r:ident| $out:expr) => {
        #[allow(clippy::too_many_arguments)]
        extern "C" fn $name<const N: usize, const RELEASE: bool>(
            a: i64,
            b: i64,
            c: i64,
            d: i64,
            e: i64,
            f: i64,
            s: f64,
            t: f64,
            u: f64,
            v: f64,
            w: f64,
            x: f64,
            y: f64,
            z: f64,
        ) -> $ret {
            let $r = enter(N, RELEASE, [a, b, c, d, e, f], [s, t, u, v, w, x, y, z]);
            $out
        }
    };
}
entries!(int_entry, u64, |r| r);
entries!(float_entry, f64, |r| f64::from_bits(r));

/// The address C gets for a callback of `n` integer parameters, or for the function that drops a
/// context. It has the registers' own signature, as an extern call has, so one entry serves every
/// signature with its context in the same register.
pub fn entry(n: usize, float: bool) -> usize {
    macro_rules! table {
        ($f:ident) => {
            [
                $f::<0, false> as *const () as usize,
                $f::<1, false> as *const () as usize,
                $f::<2, false> as *const () as usize,
                $f::<3, false> as *const () as usize,
                $f::<4, false> as *const () as usize,
                $f::<5, false> as *const () as usize,
            ]
        };
    }
    let table: [usize; CALLBACK_INTS + 1] = match float {
        true => table!(float_entry),
        false => table!(int_entry),
    };
    table[n]
}

pub fn release_entry() -> usize {
    int_entry::<0, true> as *const () as usize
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
