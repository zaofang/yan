//! Stack overflow on hosted targets (RFC 0210): a panic of kind `stack`, never undefined
//! behaviour, on every backend.
//!
//! Native code runs with a guard region below the stack of the main thread and of every thread
//! Yan starts, and touches every page of a frame larger than a page in order (Cranelift's inline
//! stack probes), so an overflow always faults in the guard first. [`install`] puts a SIGSEGV
//! and SIGBUS handler on an alternate signal stack; a fault inside the faulting thread's guard
//! region writes the panic line of 8.3 and exits with status 101, and any other fault restores
//! the disposition that was there before and returns, so it repeats and ends the process as it
//! did before (RFC 0210 D2).
//!
//! The interpreter and the checked machine are Rust code that recurses once per Yan call: they
//! ask [`near_end`] at each call and raise the same panic as a regular one, with its frames,
//! before the host stack runs out (RFC 0210 D3). The handler backs them up.
//!
//! Linux and Windows are the targets where the end of the stack is known; Windows also tells an
//! overflow from another fault itself. Elsewhere [`near_end`] is always false
//! and the handler cannot tell an overflow from another fault: it writes one line saying that
//! the process died of a fault it could not classify, and ends the process by that signal (fail
//! loud, RFC 0210 D2).
// The red zone is known on these two only.
#![cfg_attr(
    not(any(target_os = "linux", windows)),
    allow(dead_code, unused_imports)
)]

/// The panic kind of an overflow (8.3).
pub const KIND: &str = "stack";

/// The exit status of a `stack` panic: that of every panic but `shutdown`.
const EXIT: i32 = 101;

/// The host stack kept free below the point where the interpreter or the machine raises the
/// panic: room for the deepest Rust recursion between two Yan calls and for the panic path.
const RED_ZONE: usize = 512 << 10;

/// The size of the alternate signal stack a thread gets when it has none.
#[cfg(unix)]
const ALT_STACK: usize = 64 << 10;

/// Install the fault handler once per process and record the calling thread's guard region.
/// Native executables call it at start (`yan_rt_signals`), and `yan run` before it runs a
/// program, never while it compiles one, so an overflow of the toolchain itself keeps the
/// toolchain's own report.
pub fn install() {
    #[cfg(any(unix, windows))]
    imp::install();
}

/// Record the calling thread's guard region and give it an alternate signal stack if it has
/// none: every thread Yan starts calls it first. The stack it makes lives as long as the guard
/// value.
pub fn enter_thread() -> ThreadGuard {
    #[cfg(unix)]
    {
        imp::enter_thread()
    }
    #[cfg(not(unix))]
    {
        #[cfg(windows)]
        imp::enter_thread();
        ThreadGuard { _alt: None }
    }
}

/// The alternate signal stack [`enter_thread`] made for this thread, freed when the thread is
/// done with it.
pub struct ThreadGuard {
    #[cfg(unix)]
    _alt: Option<imp::AltStack>,
    #[cfg(not(unix))]
    _alt: Option<()>,
}

/// Whether the calling thread has less than the red zone of host stack left: the interpreter
/// and the machine raise the `stack` panic at a Yan call when it does. Always false on a target
/// whose stack bounds are not known.
#[inline]
pub fn near_end() -> bool {
    #[cfg(any(target_os = "linux", windows))]
    {
        let sp = std::hint::black_box(0u8);
        let sp = std::ptr::addr_of!(sp) as usize;
        let floor = imp::floor();
        floor != 0 && sp < floor
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    {
        false
    }
}

#[cfg(windows)]
#[path = "stack_guard/windows.rs"]
mod imp;

#[cfg(unix)]
mod imp {
    use std::cell::Cell;
    use std::sync::Once;
    use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

    use super::{ALT_STACK, EXIT, KIND, RED_ZONE, ThreadGuard};

    thread_local! {
        /// The calling thread's guard region `[lo, hi)`, `(0, 0)` until [`enter_thread`] or
        /// [`install`] records it. Const-initialised with no destructor, so the handler reads it
        /// without allocating.
        static GUARD: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
        /// The lowest stack pointer at which a Yan call may still start, 0 until computed.
        static FLOOR: Cell<usize> = const { Cell::new(0) };
    }

    /// The SIGSEGV and SIGBUS dispositions before [`install`], restored for a fault that is not
    /// an overflow.
    static mut PREV: [std::mem::MaybeUninit<libc::sigaction>; 2] =
        [std::mem::MaybeUninit::uninit(); 2];
    static INSTALLED: AtomicBool = AtomicBool::new(false);

    const SIGNALS: [libc::c_int; 2] = [libc::SIGSEGV, libc::SIGBUS];

    pub(super) fn install() {
        static ONCE: Once = Once::new();
        ONCE.call_once(|| {
            // SAFETY: `act` is a valid disposition whose handler is async-signal-safe; `PREV`
            // is written once, here, before any fault can read it.
            unsafe {
                let mut act: libc::sigaction = std::mem::zeroed();
                act.sa_sigaction = on_fault as *const () as usize;
                act.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
                libc::sigemptyset(&raw mut act.sa_mask);
                let prev = &raw mut PREV;
                for (i, s) in SIGNALS.into_iter().enumerate() {
                    libc::sigaction(s, &raw const act, (*prev)[i].as_mut_ptr());
                }
            }
            INSTALLED.store(true, SeqCst);
        });
        // The installing thread's alternate stack outlives it: it is the main thread.
        std::mem::forget(enter_thread());
    }

    pub(super) fn enter_thread() -> ThreadGuard {
        #[cfg(target_os = "linux")]
        if let Some((lo, hi)) = linux::guard() {
            GUARD.with(|g| g.set((lo, hi)));
        }
        ThreadGuard {
            _alt: AltStack::make(),
        }
    }

    /// The lowest stack pointer at which a Yan call may start on this thread, computed once.
    #[cfg(target_os = "linux")]
    pub(super) fn floor() -> usize {
        let f = FLOOR.with(Cell::get);
        if f != 0 {
            return f;
        }
        let f = linux::usable().map_or(usize::MAX, |(lo, size)| {
            lo.saturating_add(RED_ZONE.min(size / 8))
        });
        FLOOR.with(|c| c.set(f));
        f
    }

    /// An alternate signal stack this module mapped, with a guard page below it.
    pub(super) struct AltStack {
        base: *mut libc::c_void,
        len: usize,
    }

    impl AltStack {
        /// A new alternate stack for the calling thread, or `None` when it already has one.
        fn make() -> Option<AltStack> {
            // SAFETY: querying and setting the calling thread's alternate stack with valid
            // pointers; the mapping is owned by the returned value.
            unsafe {
                let mut old: libc::stack_t = std::mem::zeroed();
                if libc::sigaltstack(std::ptr::null(), &raw mut old) != 0 {
                    return None;
                }
                if old.ss_flags & libc::SS_DISABLE == 0 {
                    return None;
                }
                let page = page_size();
                let size = ALT_STACK.max(libc::SIGSTKSZ);
                let len = size + page;
                let base = libc::mmap(
                    std::ptr::null_mut(),
                    len,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_ANON,
                    -1,
                    0,
                );
                if base == libc::MAP_FAILED {
                    return None;
                }
                libc::mprotect(base, page, libc::PROT_NONE);
                let st = libc::stack_t {
                    ss_sp: base.cast::<u8>().add(page).cast(),
                    ss_flags: 0,
                    ss_size: size,
                };
                if libc::sigaltstack(&raw const st, std::ptr::null_mut()) != 0 {
                    libc::munmap(base, len);
                    return None;
                }
                Some(AltStack { base, len })
            }
        }
    }

    impl Drop for AltStack {
        fn drop(&mut self) {
            // SAFETY: the thread stops using the stack before unmapping it.
            unsafe {
                let off = libc::stack_t {
                    ss_sp: std::ptr::null_mut(),
                    ss_flags: libc::SS_DISABLE,
                    ss_size: ALT_STACK.max(libc::SIGSTKSZ),
                };
                libc::sigaltstack(&raw const off, std::ptr::null_mut());
                libc::munmap(self.base, self.len);
            }
        }
    }

    fn page_size() -> usize {
        // SAFETY: a plain query.
        usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) }).unwrap_or(4096)
    }

    /// Write `parts` to stderr.
    fn write_err(parts: &[&[u8]]) {
        write_to(2, parts);
    }

    /// Write `parts` to `fd` with `write(2)`, which is async-signal-safe.
    fn write_to(fd: libc::c_int, parts: &[&[u8]]) {
        for p in parts {
            // SAFETY: `p` is valid for its length.
            unsafe {
                libc::write(fd, p.as_ptr().cast(), p.len());
            }
        }
    }

    /// The fault address of `info`, or `None` for a signal another process or `raise` sent,
    /// which no access caused.
    #[cfg(target_os = "linux")]
    fn fault_addr(info: *mut libc::siginfo_t) -> Option<usize> {
        // SAFETY: the kernel passes a valid `siginfo_t` for SIGSEGV and SIGBUS.
        unsafe { ((*info).si_code > 0).then(|| (*info).si_addr() as usize) }
    }

    /// Ends the process after an overflow.
    #[cfg(target_os = "linux")]
    fn end() -> ! {
        crate::last_words::say();
        // SAFETY: `_exit` is async-signal-safe; no Yan drop runs after a panic (8.3).
        unsafe { libc::_exit(EXIT) }
    }

    extern "C" fn on_fault(sig: libc::c_int, info: *mut libc::siginfo_t, _: *mut libc::c_void) {
        #[cfg(target_os = "linux")]
        {
            let (lo, hi) = GUARD.with(Cell::get);
            if fault_addr(info).is_some_and(|addr| lo <= addr && addr < hi) {
                let text = crate::panic_text::generic(KIND);
                if let Some(host) = crate::testhost::descriptor() {
                    let sizes = [KIND, text].map(|t| (t.len() as u64).to_le_bytes());
                    let [kind, message] = &sizes;
                    // A `testhost::Message::Panic`.
                    write_to(
                        host,
                        &[b"p", kind, KIND.as_bytes(), message, text.as_bytes()],
                    );
                    end()
                }
                if crate::abort::bound() {
                    end()
                }
                // The line of 8.3, `panic(stack): message`.
                write_err(&[
                    b"panic",
                    b"(",
                    KIND.as_bytes(),
                    b"): ",
                    text.as_bytes(),
                    b"\n",
                ]);
                end()
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (info, EXIT, KIND);
            write_err(&[
                b"fatal: a memory fault, which may be a stack overflow; this target cannot tell \
                  them apart yet (RFC 0210 D2)\n",
            ]);
        }
        if !INSTALLED.load(SeqCst) {
            return;
        }
        let i = usize::from(sig != libc::SIGSEGV);
        // SAFETY: `PREV[i]` was written by `install` before the handler was set; `sigaction` is
        // async-signal-safe. Returning re-runs the faulting access under that disposition.
        unsafe {
            let prev = &raw const PREV;
            libc::sigaction(sig, (*prev)[i].as_ptr(), std::ptr::null_mut());
        }
    }

    #[cfg(target_os = "linux")]
    mod linux {
        /// The calling thread's stack as `(lowest address, size)` and its guard size, from
        /// glibc's view of the thread.
        fn bounds() -> Option<(usize, usize, usize)> {
            // SAFETY: `attr` is initialised by `pthread_getattr_np` before it is read and
            // destroyed after.
            unsafe {
                let mut attr: libc::pthread_attr_t = std::mem::zeroed();
                if libc::pthread_getattr_np(libc::pthread_self(), &raw mut attr) != 0 {
                    return None;
                }
                let mut addr: *mut libc::c_void = std::ptr::null_mut();
                let mut size = 0usize;
                let mut guard = 0usize;
                let ok =
                    libc::pthread_attr_getstack(&raw const attr, &raw mut addr, &raw mut size) == 0;
                libc::pthread_attr_getguardsize(&raw const attr, &raw mut guard);
                libc::pthread_attr_destroy(&raw mut attr);
                ok.then_some((addr as usize, size, guard))
            }
        }

        fn is_main() -> bool {
            // SAFETY: plain queries.
            unsafe { libc::getpid() == libc::gettid() }
        }

        /// The main thread's stack grows on demand up to its rlimit, and the kernel keeps a gap
        /// of `stack_guard_gap` pages (256 by default) below it: an overflow faults just under
        /// the lowest address glibc reports.
        const MAIN_GAP: usize = 1 << 20;

        /// The guard region `[lo, hi)` of the calling thread: below its stack on the main
        /// thread, the guard pages glibc put at the low end of the mapping on any other. glibc
        /// before 2.27 counted the guard inside the reported stack and later ones put it below,
        /// so a thread's region is a guard's size on either side of the reported low end, as
        /// Rust's own handler takes it.
        pub(super) fn guard() -> Option<(usize, usize)> {
            let (lo, _, guard) = bounds()?;
            let page = super::page_size();
            if is_main() {
                Some((lo.saturating_sub(MAIN_GAP), lo + page))
            } else {
                let g = guard.max(page);
                Some((lo.saturating_sub(g), lo + g))
            }
        }

        /// The part of the calling thread's stack a program may use, `(lowest address, size)`.
        pub(super) fn usable() -> Option<(usize, usize)> {
            let (lo, size, guard) = bounds()?;
            if is_main() {
                Some((lo, size))
            } else {
                // Either glibc layout: past a guard's size above the reported low end.
                Some((lo + guard, size.saturating_sub(guard)))
            }
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;
    use std::process::{Command, Output};

    /// What a child run of this test binary does, named by `YAN_STACK_GUARD_CHILD`.
    const CHILD: &str = "YAN_STACK_GUARD_CHILD";

    #[inline(never)]
    #[allow(unconditional_recursion)]
    fn recurse(n: u64) -> u64 {
        let pad = std::hint::black_box([n as u8; 256]);
        recurse(std::hint::black_box(n + 1)) + u64::from(pad[1])
    }

    /// Run `test` in a child process with `CHILD` set to `what`.
    fn child(test: &str, what: &str) -> Output {
        Command::new(std::env::current_exe().unwrap())
            .args(["--exact", test, "--nocapture", "--test-threads=1"])
            .env(CHILD, what)
            .output()
            .unwrap()
    }

    /// The child's half of the tests below: one fault, after the handler is installed.
    #[test]
    fn child_side() {
        let Ok(what) = std::env::var(CHILD) else {
            return;
        };
        install();
        match what.as_str() {
            "overflow" => {
                recurse(0);
            }
            "worker" => {
                std::thread::Builder::new()
                    .stack_size(1 << 20)
                    .spawn(|| {
                        let _g = enter_thread();
                        recurse(0)
                    })
                    .unwrap()
                    .join()
                    .unwrap();
            }
            "fault" => {
                // SAFETY: none; the write faults on purpose, far from any stack.
                unsafe { std::ptr::write_volatile(std::ptr::without_provenance_mut::<u8>(16), 1) }
            }
            _ => unreachable!(),
        }
    }

    fn stack_panic(o: &Output) {
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(o.status.code(), Some(EXIT), "{err}");
        assert!(
            err.contains("panic(stack): the stack overflowed\n"),
            "{err}"
        );
    }

    /// An overflow of the thread that installed the handler is a `stack` panic, status 101.
    #[test]
    fn an_overflow_is_a_stack_panic() {
        stack_panic(&child("stack_guard::tests::child_side", "overflow"));
    }

    /// So is one on a thread that entered the guard.
    #[test]
    fn a_worker_overflow_is_a_stack_panic() {
        stack_panic(&child("stack_guard::tests::child_side", "worker"));
    }

    /// Any other fault ends the process as before: by SIGSEGV, with no panic line.
    #[test]
    fn another_fault_keeps_its_signal() {
        let o = child("stack_guard::tests::child_side", "fault");
        let err = String::from_utf8_lossy(&o.stderr);
        assert_eq!(o.status.signal(), Some(libc::SIGSEGV), "{err}");
        assert!(!err.contains("panic(stack)"), "{err}");
    }

    /// A thread's floor sits inside its stack, below the caller's frame.
    #[test]
    fn the_floor_is_inside_the_stack() {
        let t = std::thread::Builder::new()
            .stack_size(8 << 20)
            .spawn(|| {
                let _g = enter_thread();
                let floor = imp::floor();
                let here = std::hint::black_box(0u8);
                let here = std::ptr::addr_of!(here) as usize;
                assert!(floor < here, "floor {floor:#x} above the frame {here:#x}");
                assert!(here - floor < 8 << 20);
                assert!(!near_end());
            })
            .unwrap();
        t.join().unwrap();
    }

    /// Deep recursion reaches the red zone before the guard.
    #[test]
    fn recursion_reaches_the_red_zone() {
        fn down(n: u64) -> u64 {
            if near_end() {
                return n;
            }
            let pad = std::hint::black_box([0u8; 512]);
            down(n + 1) + u64::from(pad[0])
        }
        let t = std::thread::Builder::new()
            .stack_size(4 << 20)
            .spawn(|| down(0))
            .unwrap();
        assert!(t.join().unwrap() > 100);
    }
}
