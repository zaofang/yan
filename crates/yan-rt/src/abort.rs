//! How a panicking program ends (8.3): with the report on standard error, or, on platform
//! `freestanding`, with the `abort` handler that the program's manifest names (17.1, RFC 0251).

use crate::os::OnceLock;
#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::Cell;
use core::sync::atomic::{AtomicBool, Ordering};

/// The exit status of a run on a host whose handler panicked.
pub const IN_HANDLER: i32 = 134;

/// The kind of a panic that leaves no stack to call a handler on.
pub const NO_STACK: &str = "stack";

/// The compiled entry of a handler: the addresses of the kind and of the message, each a `Str`
/// block, and of the handler's closure, as compiled code takes them.
pub type Handler = unsafe extern "C" fn(kind: u64, message: u64, context: u64);

static HANDLER: OnceLock<(Handler, usize)> = OnceLock::new();

/// `call`, with the closure `context`, is the program's `abort` handler. The first one stays.
///
/// # Safety
/// `call` is the compiled entry of the closure in `context`, which is never freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_abort_bind(call: u64, context: *mut u64) {
    let call = core::ptr::with_exposed_provenance::<()>(call as usize);
    // SAFETY: the caller's contract.
    let call = unsafe { core::mem::transmute::<*const (), Handler>(call) };
    let _ = HANDLER.set((call, context.expose_provenance()));
}

crate::os::per_thread! {
    /// Whether the handler runs on this thread, or on the one that started the tasks of this one.
    static HANDLING: Cell<bool> = const { Cell::new(false) };
}

#[cfg(feature = "hosted")]
/// Whether what runs here is part of the handler, which a task it starts is too ([`handle`]).
pub(crate) fn handling() -> bool {
    HANDLING.get()
}

/// Whether what this thread runs from here on is part of the handler.
pub(crate) fn handle(on: bool) {
    HANDLING.set(on);
}

/// Whether the program has a handler.
pub fn bound() -> bool {
    HANDLER.get().is_some()
}

/// Ends the program for a panic of `kind` with `message`, whose exit status is `code`.
pub(crate) fn end(kind: &str, message: &str, code: i32) -> ! {
    // With one thread a second panic is the handler's, or one of what comes before it.
    #[cfg(not(feature = "hosted"))]
    if PANICKED.swap(true, Ordering::SeqCst) {
        crate::os::exit(IN_HANDLER)
    }
    first(kind, message, code)
}

static PANICKED: AtomicBool = AtomicBool::new(false);

/// The rest of [`end`]. In a program without an operating system it is entered once, which the
/// bound of its stack counts on (`crates/yan-stack/src/runtime.rs`).
#[inline(never)]
fn first(kind: &str, message: &str, code: i32) -> ! {
    crate::held::release_all();
    crate::os::flush();
    let Some((call, context)) = HANDLER.get() else {
        #[cfg(feature = "hosted")]
        if crate::testhost::panicked(kind, message) {
            crate::os::exit(code)
        }
        crate::os::eprintln!("panic({kind}): {message}");
        crate::os::exit(code)
    };
    #[cfg(feature = "hosted")]
    if PANICKED.swap(true, Ordering::SeqCst) {
        if handling() {
            crate::os::exit(IN_HANDLER)
        }
        // Another task panicked first: the program ends when the handler of that panic is done.
        crate::os::wait_for_the_end()
    }
    handle(true);
    if kind != NO_STACK {
        // The handler may keep the text for as long as the program runs.
        let text = |s: &str| Box::into_raw(Box::new(s.to_owned())).expose_provenance() as u64;
        let (k, m, context) = (text(kind), text(message), *context as u64);
        crate::abi::end_costs();
        crate::bound::host(|| {
            // SAFETY: `yan_rt_abort_bind`'s caller gave the entry and its closure, and neither
            // `String` is ever freed.
            unsafe { call(k, m, context) };
        });
        crate::held::release_all();
        crate::os::flush();
    }
    #[cfg(feature = "hosted")]
    crate::testhost::panicked(kind, message);
    crate::os::exit(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::sync::mpsc::channel;
    use std::time::Duration;

    /// Runs this test again in a process of its own, where `ends` ends the program.
    fn status(test: &str, ends: fn() -> !) -> Option<i32> {
        const CHILD: &str = "YAN_RT_ABORT_CHILD";
        if std::env::var_os(CHILD).is_some() {
            ends()
        }
        let mut child = Command::new(std::env::current_exe().unwrap());
        child.args([test, "--exact", "--nocapture"]).env(CHILD, "1");
        child.output().unwrap().status.code()
    }

    fn bind(call: Handler) {
        // SAFETY: neither handler reads its closure.
        unsafe { yan_rt_abort_bind(call as usize as u64, std::ptr::null_mut()) };
    }

    #[test]
    fn a_second_task_that_panics_waits_for_the_handler_of_the_first() {
        unsafe extern "C" fn slow(_: u64, _: u64, _: u64) {
            let (tell, told) = channel();
            std::thread::spawn(move || {
                tell.send(()).unwrap();
                end("value", "the second", 101)
            });
            told.recv().unwrap();
            std::thread::sleep(Duration::from_millis(100));
        }
        let code = status(
            "abort::tests::a_second_task_that_panics_waits_for_the_handler_of_the_first",
            || {
                bind(slow);
                end("value", "the first", 101)
            },
        );
        assert_eq!(code, Some(101));
    }

    #[test]
    fn a_panic_of_the_handler_ends_the_program_at_once() {
        unsafe extern "C" fn panics(_: u64, _: u64, _: u64) {
            end("value", "in the handler", 101)
        }
        let code = status(
            "abort::tests::a_panic_of_the_handler_ends_the_program_at_once",
            || {
                bind(panics);
                end("value", "the first", 101)
            },
        );
        assert_eq!(code, Some(IN_HANDLER));
    }
}
