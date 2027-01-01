//! The board of a program for `freestanding` that `yan build` makes for an x86-64 Linux host
//! (17.1, RFC 0256): an executable that no loader and no library helps. It asks the kernel for the
//! board's memory as it starts and for its end, and everything a compiler expects of a C library is
//! here.

use core::arch::{asm, global_asm};
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

/// The memory of the board, for the program to use as it likes: zeroed bytes at a fixed address.
const RAM: usize = 0x2000_0000;
const RAM_SIZE: usize = 256 << 20;

const MMAP: usize = 9;
const EXIT_GROUP: usize = 231;
/// Readable and writable; private, anonymous, without swap of its own, and nowhere else.
const PROTECTION: usize = 1 | 2;
const KIND: usize = 0x02 | 0x20 | 0x4000 | 0x10_0000;

/// # Safety
/// `number` is one of the calls above, which touch no memory that exists.
unsafe fn call(number: usize, a: usize, b: usize, c: usize, d: usize) -> usize {
    let r;
    // SAFETY: the caller's contract. Neither call reads a file, so the last two arguments are none.
    unsafe {
        asm!("syscall", inlateout("rax") number => r, in("rdi") a, in("rsi") b, in("rdx") c,
            in("r10") d, in("r8") -1, in("r9") 0, lateout("rcx") _, lateout("r11") _,
            options(nostack));
    }
    r
}

pub(crate) fn exit(status: i32) -> ! {
    loop {
        // SAFETY: the process ends.
        unsafe { call(EXIT_GROUP, status as usize, 0, 0, 0) };
    }
}

// The kernel starts a program here, with the stack at a multiple of 16 and no return address.
global_asm!(
    ".globl _start",
    "_start: xor ebp, ebp",
    "call {start}",
    start = sym start,
);

extern "C" fn start() -> ! {
    unsafe extern "C" {
        fn main() -> i32;
    }
    // SAFETY: nothing is at the address, which the kernel checks, and `main` is the program's.
    unsafe {
        if call(MMAP, RAM, RAM_SIZE, PROTECTION, KIND) != RAM {
            exit(crate::abort::IN_HANDLER)
        }
        exit(main())
    }
}

/// The memory that the runtime keeps its own state in. An unused page costs nothing on a host.
const ROOM: usize = 16 << 20;

#[repr(align(4096))]
struct Room(UnsafeCell<[u8; ROOM]>);

// SAFETY: [`Pages`] gives each byte of it out once.
unsafe impl Sync for Room {}

static MEMORY: Room = Room(UnsafeCell::new([0; ROOM]));
static USED: AtomicUsize = AtomicUsize::new(0);

pub(crate) struct Pages;

// SAFETY: each block is a part of `MEMORY` that no other block has, and none is given back.
unsafe impl dlmalloc::Allocator for Pages {
    fn alloc(&self, size: usize) -> (*mut u8, usize, u32) {
        let at = USED.load(Relaxed);
        let size = size.next_multiple_of(self.page_size());
        if size > ROOM - at {
            return (core::ptr::null_mut(), 0, 0);
        }
        USED.store(at + size, Relaxed);
        // SAFETY: `at + size` is at most `ROOM`.
        (unsafe { MEMORY.0.get().cast::<u8>().add(at) }, size, 0)
    }

    fn remap(&self, _: *mut u8, _: usize, _: usize, _: bool) -> *mut u8 {
        core::ptr::null_mut()
    }

    fn free_part(&self, _: *mut u8, _: usize, _: usize) -> bool {
        false
    }

    fn free(&self, _: *mut u8, _: usize) -> bool {
        false
    }

    fn can_release_part(&self, _: u32) -> bool {
        false
    }

    fn allocates_zeros(&self) -> bool {
        true
    }

    fn page_size(&self) -> usize {
        4096
    }
}

/// Every x86-64 processor can start the program; one that lacks an instruction of x86-64-v3 stops
/// it there, since a board has nowhere to say why.
#[unsafe(no_mangle)]
extern "C" fn yan_rt_processor() {}

/// # Safety
/// As C's `memcpy`.
#[unsafe(no_mangle)]
unsafe extern "C" fn memcpy(to: *mut u8, from: *const u8, n: usize) -> *mut u8 {
    // SAFETY: the caller's contract.
    unsafe {
        asm!("rep movsb", inout("rcx") n => _, inout("rdi") to => _, inout("rsi") from => _,
            options(nostack, preserves_flags));
    }
    to
}

/// # Safety
/// As C's `memmove`.
#[unsafe(no_mangle)]
unsafe extern "C" fn memmove(to: *mut u8, from: *const u8, n: usize) -> *mut u8 {
    if to.addr().wrapping_sub(from.addr()) >= n {
        // SAFETY: a copy from the start reads each byte before it writes there.
        return unsafe { memcpy(to, from, n) };
    }
    // SAFETY: the caller's contract; `n` is above 0 here. A copy from the end reads each byte first.
    unsafe {
        asm!("std", "rep movsb", "cld", inout("rcx") n => _, inout("rdi") to.add(n - 1) => _,
            inout("rsi") from.add(n - 1) => _, options(nostack));
    }
    to
}

/// # Safety
/// As C's `memset`.
#[unsafe(no_mangle)]
unsafe extern "C" fn memset(to: *mut u8, byte: i32, n: usize) -> *mut u8 {
    // SAFETY: the caller's contract.
    unsafe {
        asm!("rep stosb", inout("rcx") n => _, inout("rdi") to => _, in("al") byte as u8,
            options(nostack, preserves_flags));
    }
    to
}

/// # Safety
/// As C's `memcmp`.
#[unsafe(no_mangle)]
unsafe extern "C" fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    for i in 0..n {
        // SAFETY: the caller's contract. A volatile read keeps this from being a call of itself.
        let (x, y) = unsafe { (a.add(i).read_volatile(), b.add(i).read_volatile()) };
        if x != y {
            return i32::from(x) - i32::from(y);
        }
    }
    0
}

/// # Safety
/// As C's `bcmp`.
#[unsafe(no_mangle)]
unsafe extern "C" fn bcmp(a: *const u8, b: *const u8, n: usize) -> i32 {
    // SAFETY: the caller's contract.
    unsafe { memcmp(a, b, n) }
}

// `core` is built to unwind, and no panic of this program does.
#[unsafe(no_mangle)]
extern "C" fn rust_eh_personality() {}
#[unsafe(no_mangle)]
extern "C" fn _Unwind_Resume() -> ! {
    exit(crate::abort::IN_HANDLER)
}
