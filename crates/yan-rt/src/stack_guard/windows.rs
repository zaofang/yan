//! The end of a thread's stack on Windows, which raises an exception of its own for an overflow
//! once its guard page is hit, on what is left of the same stack.

use std::cell::Cell;
use std::sync::Once;

use windows_sys::Win32::Foundation::EXCEPTION_STACK_OVERFLOW;
use windows_sys::Win32::Storage::FileSystem::WriteFile;
use windows_sys::Win32::System::Console::{GetStdHandle, STD_ERROR_HANDLE};
use windows_sys::Win32::System::Diagnostics::Debug::{
    AddVectoredExceptionHandler, EXCEPTION_CONTINUE_SEARCH, EXCEPTION_POINTERS,
};
use windows_sys::Win32::System::Threading::{
    GetCurrentProcess, GetCurrentThreadStackLimits, SetThreadStackGuarantee, TerminateProcess,
};

use super::{EXIT, KIND, RED_ZONE};

/// The stack that the system keeps for the handler.
const KEPT: u32 = 32 << 10;

thread_local! {
    /// The lowest stack pointer at which a Yan call may still start, 0 until computed.
    static FLOOR: Cell<usize> = const { Cell::new(0) };
}

pub(super) fn install() {
    static ONCE: Once = Once::new();
    ONCE.call_once(|| {
        // First, so that it is before the one that Rust's own `main` has.
        // SAFETY: the handler allocates nothing and needs less stack than is kept for it.
        unsafe { AddVectoredExceptionHandler(1, Some(on_exception)) };
    });
    enter_thread();
}

pub(super) fn enter_thread() {
    let mut kept = KEPT;
    // SAFETY: it reads and writes the local.
    unsafe { SetThreadStackGuarantee(&raw mut kept) };
}

/// The lowest stack pointer at which a Yan call may start on this thread, computed once.
pub(super) fn floor() -> usize {
    let f = FLOOR.with(Cell::get);
    if f != 0 {
        return f;
    }
    let (mut low, mut high) = (0, 0);
    // SAFETY: it writes the two locals.
    unsafe { GetCurrentThreadStackLimits(&raw mut low, &raw mut high) };
    let f = low + KEPT as usize + RED_ZONE.min((high - low) / 8);
    FLOOR.with(|c| c.set(f));
    f
}

unsafe extern "system" fn on_exception(what: *mut EXCEPTION_POINTERS) -> i32 {
    // SAFETY: the system passes a valid record.
    if unsafe { (*(*what).ExceptionRecord).ExceptionCode } != EXCEPTION_STACK_OVERFLOW {
        return EXCEPTION_CONTINUE_SEARCH;
    }
    if !crate::abort::bound() {
        // The line of 8.3, `panic(stack): message`.
        let text = crate::panic_text::generic(KIND);
        for p in ["panic", "(", KIND, "): ", text, "\n"] {
            let mut n = 0;
            // SAFETY: `p` is valid for its length, and the call writes the local.
            unsafe {
                WriteFile(
                    GetStdHandle(STD_ERROR_HANDLE),
                    p.as_ptr(),
                    p.len() as u32,
                    &raw mut n,
                    std::ptr::null_mut(),
                )
            };
        }
    }
    // SAFETY: it ends the process; no Yan drop runs after a panic (8.3).
    unsafe { TerminateProcess(GetCurrentProcess(), EXIT as u32) };
    EXCEPTION_CONTINUE_SEARCH
}

#[cfg(test)]
mod tests {
    use crate::stack_guard::{enter_thread, install, near_end};

    #[inline(never)]
    fn down(until: &dyn Fn() -> bool, n: u64) -> u64 {
        let page = std::hint::black_box([n; 512]);
        if until() {
            return page[0];
        }
        down(until, n + 1) + std::hint::black_box(page)[1]
    }

    /// `down` on a thread as Yan starts one.
    fn on_a_thread(until: impl Fn() -> bool + Send + 'static) {
        let run = move || {
            let _stack = enter_thread();
            assert!(!near_end());
            assert!(down(&until, 1) > 0);
        };
        let size = std::thread::Builder::new().stack_size(8 << 20);
        size.spawn(run).unwrap().join().unwrap();
    }

    #[test]
    fn the_end_of_the_stack_is_seen_before_it_comes() {
        on_a_thread(near_end);
    }

    #[test]
    fn an_overflow_is_a_stack_panic() {
        const ME: &str = "YAN_TEST_OVERFLOW";
        if std::env::var_os(ME).is_some() {
            install();
            on_a_thread(|| false);
        }
        let name = std::thread::current().name().unwrap().to_owned();
        let mut again = std::process::Command::new(std::env::current_exe().unwrap());
        let got = again
            .args([&name, "--exact"])
            .env(ME, "1")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&got.stderr);
        assert_eq!(got.status.code(), Some(101), "{said}");
        assert!(said.contains("panic(stack): "), "{said}");
    }
}
