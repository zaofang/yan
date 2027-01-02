//! A process that C forks has none of the pool's workers, so a block there starts its own (RFC 0278 D5).
#![cfg(target_os = "linux")]
#![allow(unsafe_code)]

extern "C-unwind" fn nine(frame: *mut u64) -> i64 {
    // SAFETY: the frame has a word after its two code addresses.
    unsafe { (*frame.add(2) as *const std::sync::atomic::AtomicU64).as_ref() }
        .expect("a count")
        .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    0
}

fn block() -> u64 {
    let count = std::sync::atomic::AtomicU64::new(0);
    let code = nine as *const () as u64;
    let mut frame = [code, code, &raw const count as u64];
    // SAFETY: two arms, which permit unwinding.
    assert_eq!(
        unsafe { yan_rt::pool::yan_rt_pool_run(frame.as_mut_ptr(), 2) },
        0
    );
    count.into_inner()
}

#[test]
fn a_forked_process_starts_workers_of_its_own() {
    assert_eq!(block(), 2);
    // SAFETY: the child runs a block and ends.
    unsafe {
        let child = libc::fork();
        if child == 0 {
            libc::alarm(20);
            libc::_exit(block() as i32);
        }
        let mut status = 0;
        assert_eq!(libc::waitpid(child, &raw mut status, 0), child);
        assert!(libc::WIFEXITED(status), "{status}");
        assert_eq!(libc::WEXITSTATUS(status), 2);
    }
}
