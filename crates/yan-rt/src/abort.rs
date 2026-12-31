//! How a panicking program ends (8.3): with the report on standard error, or, on platform
//! `freestanding`, with the `abort` handler that the program's manifest names (17.1, RFC 0251).

use std::io::Write;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};

/// The exit status of a run on a host whose handler panicked.
pub const IN_HANDLER: i32 = 134;

/// The kind of a panic that leaves no stack to call a handler on.
pub const NO_STACK: &str = "stack";

/// The compiled entry of a handler: the kind and the message, each a `Str` block, and the
/// handler's closure.
pub type Handler =
    unsafe extern "C" fn(kind: *const String, message: *const String, context: *mut u64);

static HANDLER: OnceLock<(Handler, usize)> = OnceLock::new();

/// `call`, with the closure `context`, is the program's `abort` handler. The first one stays.
///
/// # Safety
/// `call` is the compiled entry of the closure in `context`, which is never freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_abort_bind(call: Handler, context: *mut u64) {
    let _ = HANDLER.set((call, context.expose_provenance()));
}

/// Whether the program has a handler.
pub fn bound() -> bool {
    HANDLER.get().is_some()
}

/// Ends the program for a panic of `kind` with `message`, whose exit status is `code`.
pub(crate) fn end(kind: &str, message: &str, code: i32) -> ! {
    static PANICKED: AtomicBool = AtomicBool::new(false);
    crate::held::release_all();
    let _ = std::io::stdout().flush();
    let Some((call, context)) = HANDLER.get() else {
        eprintln!("panic({kind}): {message}");
        std::process::exit(code)
    };
    if PANICKED.swap(true, Ordering::SeqCst) {
        std::process::exit(IN_HANDLER)
    }
    if kind != NO_STACK {
        // The handler may keep the text for as long as the program runs.
        let text = |s: &str| -> &'static String { Box::leak(Box::new(s.to_owned())) };
        let (kind, message) = (text(kind), text(message));
        let context = std::ptr::with_exposed_provenance_mut(*context);
        crate::abi::end_costs();
        crate::bound::host(|| {
            // SAFETY: `yan_rt_abort_bind`'s caller gave the entry and its closure, and neither
            // `String` is ever freed.
            unsafe { call(kind, message, context) };
        });
        crate::held::release_all();
        let _ = std::io::stdout().flush();
    }
    std::process::exit(code)
}
