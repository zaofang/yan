//! What a run has to say after a stack overflow: the trace file of a recording, or how far a replay got. The handler of
//! the fault may not allocate or take a lock, and no `atexit` function runs after it, so a thread that waits from the
//! start of the run does the work while the handler waits for it.

use std::io::ErrorKind::Interrupted;
use std::sync::atomic::{AtomicI32, Ordering::SeqCst};

/// The end that the handler writes to, and the one that it reads the thread's answer from; -1 until [`watch`].
static ASK: AtomicI32 = AtomicI32::new(-1);
static ANSWER: AtomicI32 = AtomicI32::new(-1);

/// How long the handler waits, in milliseconds: the overflow may have stopped its thread with the lock of the heap.
const LIMIT: libc::c_int = 30_000;

fn pipe() -> std::io::Result<[i32; 2]> {
    let mut ends = [-1; 2];
    // SAFETY: `ends` holds two descriptors.
    unsafe {
        if libc::pipe(ends.as_mut_ptr()) != 0 {
            return Err(std::io::Error::last_os_error());
        }
        for end in ends {
            libc::fcntl(end, libc::F_SETFD, libc::FD_CLOEXEC);
        }
    }
    Ok(ends)
}

/// Calls `f` on a thread of its own when a stack overflows.
pub(crate) fn watch(f: extern "C" fn()) -> std::io::Result<()> {
    let ([asked, ask], [answer, answered]) = (pipe()?, pipe()?);
    std::thread::Builder::new().spawn(move || {
        let mut byte = 0u8;
        // SAFETY: one byte is read into `byte` and written from it, at descriptors that stay open.
        unsafe {
            loop {
                match libc::read(asked, (&raw mut byte).cast(), 1) {
                    1 => break,
                    -1 if std::io::Error::last_os_error().kind() == Interrupted => {}
                    _ => return,
                }
            }
            f();
            libc::write(answered, (&raw const byte).cast(), 1);
        }
    })?;
    ANSWER.store(answer, SeqCst);
    ASK.store(ask, SeqCst);
    Ok(())
}

/// A stack overflowed on this thread, whose process ends when this is back. Safe in a signal handler.
// Only Linux tells an overflow from another fault (`stack_guard`).
#[cfg_attr(not(target_os = "linux"), allow(dead_code))]
pub(crate) fn say() {
    let ask = ASK.load(SeqCst);
    // The other thread could not have the state that this one holds.
    if ask < 0 || crate::replay::held() {
        return;
    }
    let mut answer = libc::pollfd {
        fd: ANSWER.load(SeqCst),
        events: libc::POLLIN,
        revents: 0,
    };
    // SAFETY: `write` and `poll` are async-signal-safe, and both pointers are valid.
    unsafe {
        libc::write(ask, [0u8].as_ptr().cast(), 1);
        libc::poll(&raw mut answer, 1, LIMIT);
    }
}
