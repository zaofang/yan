//! What a `no_std` program needs of the language: what a panic of the runtime itself does.

/// A bug of the runtime ends the program as a panic of it does. Its text is not put together, which
/// would take more stack than the rest of the runtime.
#[panic_handler]
fn panicked(info: &core::panic::PanicInfo<'_>) -> ! {
    let text = info.message().as_str();
    crate::abort::end("internal", text.unwrap_or("a bug of the runtime"), 101)
}

/// C's `nan`, which clang calls for a tag that is no number, as CORE-MATH has. The tag is not kept:
/// every kernel gives the canonical NaN (`crate::nan::canon`).
#[unsafe(no_mangle)]
extern "C" fn nan(_tag: *const core::ffi::c_char) -> f64 {
    f64::NAN
}

/// `std.io.read_line` of a program that has no host: its input is at the end. A program binds its
/// own `io` (17.1), so only the path that a handler takes the place of calls this.
#[unsafe(no_mangle)]
extern "C" fn yan_rt_read_line() -> *mut alloc::string::String {
    core::ptr::null_mut()
}

/// `std.io.read_all`, as [`yan_rt_read_line`].
#[unsafe(no_mangle)]
extern "C" fn yan_rt_read_all() -> *mut alloc::string::String {
    crate::abi::str_block("")
}
