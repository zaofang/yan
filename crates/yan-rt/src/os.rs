//! What the runtime asks of the platform, in one place. With `hosted` it is `std`. Without it the
//! program has the machine to itself (17.1): one thread, no clock, no files, and the memory and the
//! `abort` handler that the program brings.

#[cfg(feature = "hosted")]
mod imp {
    pub(crate) use std::collections::{HashMap, HashSet, hash_map};
    pub(crate) use std::hash::RandomState;
    pub(crate) use std::sync::{Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
    pub(crate) use std::thread_local as per_thread;

    use std::io::Write;

    /// Gives the program's output to the host.
    pub(crate) fn flush() {
        let _ = std::io::stdout().flush();
    }

    /// Ends the program with an exit status.
    pub(crate) fn exit(status: i32) -> ! {
        crate::pool::close();
        #[cfg(windows)]
        #[allow(unsafe_code)]
        {
            unsafe extern "C" {
                #[link_name = "exit"]
                fn c_exit(status: core::ffi::c_int) -> !;
            }
            flush();
            // `std` ends a Windows process without what `atexit` was given, such as a recording.
            // SAFETY: what runs at the end is ready for it on any thread.
            unsafe { c_exit(status) }
        }
        #[cfg(not(windows))]
        std::process::exit(status)
    }

    /// Runs nothing more on this thread: another one ends the program.
    pub(crate) fn wait_for_the_end() -> ! {
        loop {
            std::thread::park();
        }
    }

    pub(crate) use crate::small::System;
    pub(crate) use std::eprintln;

    pub(crate) use std::thread::ThreadId;

    pub(crate) fn thread() -> ThreadId {
        std::thread::current().id()
    }

    static START: std::sync::LazyLock<std::time::Instant> =
        std::sync::LazyLock::new(std::time::Instant::now);

    /// The nanoseconds since some moment of this run, which never go back.
    pub(crate) fn monotonic() -> i128 {
        START.elapsed().as_nanos() as i128
    }

    /// The nanoseconds since the start of 1970, UTC.
    pub(crate) fn wall() -> i128 {
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as i128)
    }

    pub(crate) fn sleep(ns: u64) {
        std::thread::sleep(std::time::Duration::from_nanos(ns));
    }

    /// Eight bytes of the operating system's generator.
    pub(crate) fn random() -> [u8; 8] {
        let mut b = [0u8; 8];
        getrandom::fill(&mut b).expect("the OS generator");
        b
    }

    /// The program's arguments, without its own name.
    pub(crate) fn args() -> Vec<String> {
        std::env::args().skip(1).collect()
    }

    /// The environment variable `name`, unset if it is no text.
    pub(crate) fn var(name: &str) -> Option<String> {
        std::env::var(name).ok()
    }

    /// The environment variables that are text.
    pub(crate) fn vars() -> Vec<(String, String)> {
        std::env::vars_os()
            .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
            .collect()
    }

    /// The name of the local zone, as `/etc/localtime` links to it.
    pub(crate) fn zone() -> Option<String> {
        let p = std::fs::read_link("/etc/localtime").ok()?;
        Some(p.to_str()?.split_once("zoneinfo/")?.1.to_owned())
    }

    /// Writes `bytes` to standard output, or ends the program where it cannot.
    pub(crate) fn out(bytes: &[u8]) {
        let mut o = std::io::stdout().lock();
        if o.write_all(bytes).and_then(|()| o.flush()).is_err() {
            exit(1);
        }
    }

    /// Writes `bytes` to standard error.
    pub(crate) fn err(bytes: &[u8]) {
        let _ = std::io::stderr().write_all(bytes);
    }
}

#[cfg(not(feature = "hosted"))]
mod imp {
    #![allow(unsafe_code)]

    pub(crate) use hashbrown::{DefaultHashBuilder as RandomState, HashMap, HashSet, hash_map};

    use alloc::alloc::{GlobalAlloc, Layout};
    use alloc::string::String;
    use alloc::vec::Vec;
    use core::cell::{Cell, RefCell, RefMut, UnsafeCell};
    use core::marker::PhantomData;
    use core::ops::{Deref, DerefMut};
    use once::Once;

    mod once {
        use core::cell::OnceCell;

        /// A cell written once.
        pub(crate) struct Once<T>(OnceCell<T>);

        // SAFETY: the program has one thread.
        unsafe impl<T> Sync for Once<T> {}

        impl<T> Once<T> {
            pub(crate) const fn new() -> Self {
                Self(OnceCell::new())
            }

            pub(crate) fn get(&self) -> Option<&T> {
                self.0.get()
            }

            pub(crate) fn set(&self, v: T) -> Result<(), T> {
                self.0.set(v)
            }

            pub(crate) fn get_or_init(&self, f: impl FnOnce() -> T) -> &T {
                self.0.get_or_init(f)
            }
        }
    }

    pub(crate) type OnceLock<T> = Once<T>;

    /// The heap of a WebAssembly module is the memory after its data, which grows by an instruction,
    /// and elsewhere what the board gives ([`crate::board::Pages`]). It serves what the runtime
    /// keeps for itself; a program for `freestanding` binds a handler of `alloc`
    /// for its own values (R1616).
    pub(crate) struct System;

    #[cfg(target_arch = "wasm32")]
    type Dlmalloc = dlmalloc::Dlmalloc;
    #[cfg(not(target_arch = "wasm32"))]
    type Dlmalloc = dlmalloc::Dlmalloc<crate::board::Pages>;

    struct Heap(UnsafeCell<Dlmalloc>);

    // SAFETY: the program has one thread.
    unsafe impl Sync for Heap {}

    #[cfg(target_arch = "wasm32")]
    static HEAP: Heap = Heap(UnsafeCell::new(Dlmalloc::new()));
    #[cfg(not(target_arch = "wasm32"))]
    static HEAP: Heap = Heap(UnsafeCell::new(Dlmalloc::new_with_allocator(
        crate::board::Pages,
    )));

    // SAFETY: `dlmalloc` keeps the contract, and no call of it is inside another.
    unsafe impl GlobalAlloc for System {
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            unsafe { (*HEAP.0.get()).malloc(l.size(), l.align()) }
        }

        unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
            unsafe { (*HEAP.0.get()).calloc(l.size(), l.align()) }
        }

        unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
            unsafe { (*HEAP.0.get()).free(p, l.size(), l.align()) }
        }

        unsafe fn realloc(&self, p: *mut u8, l: Layout, size: usize) -> *mut u8 {
            unsafe { (*HEAP.0.get()).realloc(p, l.size(), l.align(), size) }
        }
    }

    /// A lock of a program with one thread: taking it twice is a bug of the runtime.
    #[derive(Default)]
    pub(crate) struct Mutex<T>(RefCell<T>);

    // SAFETY: the program has one thread.
    unsafe impl<T> Sync for Mutex<T> {}

    /// The other half of `std`'s signature. No lock is ever poisoned: a panic ends the program.
    #[derive(Debug)]
    pub(crate) struct PoisonError<T>(T);

    impl<T> PoisonError<T> {
        pub(crate) fn into_inner(self) -> T {
            self.0
        }
    }

    pub(crate) struct MutexGuard<'a, T>(RefMut<'a, T>);

    impl<T> core::fmt::Debug for MutexGuard<'_, T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("MutexGuard")
        }
    }

    impl<T> Deref for MutexGuard<'_, T> {
        type Target = T;
        fn deref(&self) -> &T {
            &self.0
        }
    }

    impl<T> DerefMut for MutexGuard<'_, T> {
        fn deref_mut(&mut self) -> &mut T {
            &mut self.0
        }
    }

    /// Nothing waits on one: what a thread would wait for is its own to do.
    pub(crate) struct Condvar;

    impl Condvar {
        pub(crate) const fn new() -> Self {
            Condvar
        }

        pub(crate) fn notify_all(&self) {}

        pub(crate) fn wait<'a, T>(
            &self,
            _: MutexGuard<'a, T>,
        ) -> Result<MutexGuard<'a, T>, PoisonError<MutexGuard<'a, T>>> {
            unreachable!("the one thread waits for itself")
        }
    }

    impl<T> Mutex<T> {
        pub(crate) const fn new(v: T) -> Self {
            Self(RefCell::new(v))
        }

        pub(crate) fn lock(&self) -> Result<MutexGuard<'_, T>, PoisonError<MutexGuard<'_, T>>> {
            Ok(MutexGuard(self.0.borrow_mut()))
        }
    }

    /// How a [`Local`] starts. A type for each keeps its first use a plain call, whose stack the
    /// bound of 17.1 can see.
    pub(crate) trait Start<T> {
        fn start() -> T;
    }

    /// `std::thread::LocalKey` of a program with one thread.
    pub(crate) struct Local<T, S>(Once<T>, PhantomData<fn() -> S>);

    impl<T, S: Start<T>> Local<T, S> {
        pub(crate) const fn new() -> Self {
            Self(Once::new(), PhantomData)
        }

        pub(crate) fn with<R>(&self, f: impl FnOnce(&T) -> R) -> R {
            f(self.0.get_or_init(S::start))
        }

        pub(crate) fn try_with<R>(&self, f: impl FnOnce(&T) -> R) -> Result<R, ()> {
            Ok(self.with(f))
        }
    }

    impl<T, S: Start<Cell<T>>> Local<Cell<T>, S> {
        pub(crate) fn get(&self) -> T
        where
            T: Copy,
        {
            self.with(Cell::get)
        }

        pub(crate) fn set(&self, v: T) {
            self.with(|c| c.set(v));
        }

        pub(crate) fn replace(&self, v: T) -> T {
            self.with(|c| c.replace(v))
        }
    }

    impl<T, S: Start<RefCell<T>>> Local<RefCell<T>, S> {
        pub(crate) fn with_borrow_mut<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
            self.with(|c| f(&mut c.borrow_mut()))
        }

        pub(crate) fn take(&self) -> T
        where
            T: Default,
        {
            self.with(RefCell::take)
        }
    }

    /// `std::thread_local!` of a program with one thread.
    macro_rules! per_thread {
        ($($(#[$m:meta])* $v:vis static $n:ident: $t:ty = $e:expr;)*) => {
            $(
                #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
                $v struct $n {}
                impl crate::os::Start<$t> for $n {
                    fn start() -> $t {
                        $e
                    }
                }
                $(#[$m])* $v static $n: crate::os::Local<$t, $n> = crate::os::Local::new();
            )*
        };
    }
    pub(crate) use per_thread;

    pub(crate) fn flush() {}

    /// The machine stops: no code of the program runs again.
    pub(crate) fn exit(status: i32) -> ! {
        #[cfg(target_arch = "wasm32")]
        {
            let _ = status;
            core::arch::wasm32::unreachable()
        }
        #[cfg(not(target_arch = "wasm32"))]
        crate::board::exit(status)
    }

    /// A line of the runtime's own has nowhere to go.
    macro_rules! eprintln {
        ($($t:tt)*) => {{
            let _ = ::core::format_args!($($t)*);
        }};
    }
    pub(crate) use eprintln;

    /// The one thread.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub(crate) struct ThreadId;

    pub(crate) fn thread() -> ThreadId {
        ThreadId
    }

    // No clock: a program reads one through a handler of `time` that it binds.
    pub(crate) fn monotonic() -> i128 {
        0
    }

    pub(crate) fn wall() -> i128 {
        0
    }

    pub(crate) fn sleep(_ns: u64) {}

    pub(crate) fn random() -> [u8; 8] {
        crate::actor::unsupported("the random source of the platform")
    }

    pub(crate) fn args() -> Vec<String> {
        Vec::new()
    }

    pub(crate) fn var(_name: &str) -> Option<String> {
        None
    }

    pub(crate) fn vars() -> Vec<(String, String)> {
        Vec::new()
    }

    pub(crate) fn zone() -> Option<String> {
        None
    }

    // The program writes through a handler of `io` that it binds.
    pub(crate) fn out(_bytes: &[u8]) {}

    pub(crate) fn err(_bytes: &[u8]) {}
}

pub(crate) use imp::*;

/// The operations of a float that `core` leaves to `std`, each exact or correctly rounded.
#[cfg(not(feature = "hosted"))]
pub(crate) trait Float {
    fn ceil(self) -> f64;
    fn floor(self) -> f64;
    fn mul_add(self, y: f64, z: f64) -> f64;
    fn powi(self, n: i32) -> f64;
    fn round(self) -> f64;
    fn round_ties_even(self) -> f64;
    fn sqrt(self) -> f64;
    fn trunc(self) -> f64;
}

#[cfg(not(feature = "hosted"))]
impl Float for f64 {
    fn ceil(self) -> f64 {
        libm::ceil(self)
    }

    fn floor(self) -> f64 {
        libm::floor(self)
    }

    fn mul_add(self, y: f64, z: f64) -> f64 {
        libm::fma(self, y, z)
    }

    /// The steps of `std`'s, so every power is the same float.
    fn powi(self, n: i32) -> f64 {
        let (mut a, mut b, mut r) = (self, n, 1.0);
        loop {
            if b & 1 != 0 {
                r *= a;
            }
            b /= 2;
            if b == 0 {
                return if n < 0 { 1.0 / r } else { r };
            }
            a *= a;
        }
    }

    fn round(self) -> f64 {
        libm::round(self)
    }

    fn round_ties_even(self) -> f64 {
        libm::roundeven(self)
    }

    fn sqrt(self) -> f64 {
        libm::sqrt(self)
    }

    fn trunc(self) -> f64 {
        libm::trunc(self)
    }
}

/// What `std`'s prelude has and `core`'s does not.
pub(crate) mod prelude {
    #[cfg(not(feature = "hosted"))]
    pub(crate) use super::Float as _;
    pub(crate) use alloc::borrow::ToOwned;
    pub(crate) use alloc::boxed::Box;
    pub(crate) use alloc::string::{String, ToString};
    pub(crate) use alloc::vec::Vec;
    pub(crate) use alloc::{format, vec};
}
