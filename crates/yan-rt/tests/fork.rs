//! A process that C forks has none of the pool's workers, so a block there starts its own (RFC 0278 D5).
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]

extern "C-unwind" fn adds_one(frame: *mut u64) -> i64 {
    // SAFETY: the frame has a word after its sixteen code addresses.
    unsafe { (*frame.add(16) as *const std::sync::atomic::AtomicU64).as_ref() }
        .expect("a count")
        .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    0
}

fn block() -> u64 {
    let count = std::sync::atomic::AtomicU64::new(0);
    let mut frame = [adds_one as *const () as u64; 17];
    frame[16] = &raw const count as u64;
    // SAFETY: sixteen arms, which permit unwinding.
    assert_eq!(
        unsafe { yan_rt::pool::yan_rt_pool_run(frame.as_mut_ptr(), 16) },
        0
    );
    count.into_inner()
}

/// Right after a block its workers are still on their way back, and hold what the next block needs.
#[test]
fn a_forked_process_starts_workers_of_its_own() {
    // SAFETY: nothing reads the environment at the same time, and each child runs a block and ends.
    unsafe {
        std::env::set_var("YAN_THREADS", "16");
        for _ in 0..2000 {
            assert_eq!(block(), 16);
            let child = libc::fork();
            if child == 0 {
                libc::alarm(20);
                libc::_exit(block() as i32);
            }
            let mut status = 0;
            assert_eq!(libc::waitpid(child, &raw mut status, 0), child);
            assert!(libc::WIFEXITED(status), "{status}");
            assert_eq!(libc::WEXITSTATUS(status), 16);
        }
    }
}
