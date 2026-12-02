//! The CPU time of the calling thread, for the wall-clock profile's off-CPU split (R307): the
//! time a thread spends blocked is its wall time less its CPU time (Gregg, off-CPU analysis).

/// Nanoseconds of CPU the calling thread has used, from `CLOCK_THREAD_CPUTIME_ID`; `None` where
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

#[cfg(not(unix))]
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
        for i in 0..2_000_000u64 {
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
