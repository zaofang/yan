//! What a `no_std` program needs of the language: what a panic of the runtime itself does.

use alloc::string::ToString;

/// A bug of the runtime ends the program as a panic of it does.
#[panic_handler]
fn panicked(info: &core::panic::PanicInfo<'_>) -> ! {
    crate::abort::end("internal", &info.message().to_string(), 101)
}

/// C's `nan`, which clang calls for a tag that is no number, as CORE-MATH has. The tag is not kept:
/// every kernel gives the canonical NaN (`crate::nan::canon`).
#[unsafe(no_mangle)]
extern "C" fn nan(_tag: *const core::ffi::c_char) -> f64 {
    f64::NAN
}
