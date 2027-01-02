//! The CPU time of the calling thread, for the wall-clock profile's off-CPU split (R307): the
//! time a thread spends blocked is its wall time less its CPU time (Gregg, off-CPU analysis).

/// Nanoseconds of CPU the calling thread has used, from `CLOCK_THREAD_CPUTIME_ID` or `GetThreadTimes`; `None` where
/// the platform has no per-thread CPU clock.
pub fn thread_ns() -> Option<u64> {
    imp::thread_ns()
}

#[cfg(unix)]
#[allow(unsafe_code)]
mod imp {
    pub fn thread_ns() -> Option<u64> {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `ts` is a valid, writable `timespec` for the call's duration.
        let rc = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) };
        if rc != 0 {
            return None;
        }
        let secs = u64::try_from(ts.tv_sec).ok()?;
        let nanos = u64::try_from(ts.tv_nsec).ok()?;
        secs.checked_mul(1_000_000_000)?.checked_add(nanos)
    }
}

#[cfg(windows)]
#[allow(unsafe_code)]
mod imp {
    use windows_sys::Win32::Foundation::FILETIME;
    use windows_sys::Win32::System::Threading::{GetCurrentThread, GetThreadTimes};

    pub fn thread_ns() -> Option<u64> {
        let mut t = [FILETIME::default(); 4];
        let [made, ended, kernel, user] = &mut t;
        // SAFETY: each pointer is to a local that the call writes.
        let ok = unsafe { GetThreadTimes(GetCurrentThread(), made, ended, kernel, user) };
        // A `FILETIME` counts 100 ns.
        let ns = |t: &FILETIME| {
            (u64::from(t.dwHighDateTime) << 32 | u64::from(t.dwLowDateTime)).checked_mul(100)
        };
        (ok != 0)
            .then(|| ns(&t[2])?.checked_add(ns(&t[3])?))
            .flatten()
    }
}

#[cfg(not(any(unix, windows)))]
mod imp {
    pub fn thread_ns() -> Option<u64> {
        None
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn the_thread_clock_moves_with_work_and_not_with_sleep() {
        let Some(a) = super::thread_ns() else {
            return;
        };
        let mut x = 0u64;
        // Windows counts a thread's time by the tick of its clock, 16 ms.
        for i in 0..if cfg!(windows) {
            200_000_000
        } else {
            2_000_000u64
        } {
            x = std::hint::black_box(x.wrapping_add(i));
        }
        let b = super::thread_ns().expect("the clock read once");
        assert!(b > a, "{a} {b} {x}");
        std::thread::sleep(std::time::Duration::from_millis(50));
        let c = super::thread_ns().expect("the clock read once");
        // Sleeping uses no CPU: far less than the 50 ms it took.
        assert!(c - b < 25_000_000, "{b} {c}");
    }
}
