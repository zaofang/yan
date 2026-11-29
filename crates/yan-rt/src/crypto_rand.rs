//! The OS CSPRNG behind the `crypto_rand` capability (7.1). Unlike `rand`, it has no seed and no
//! stream: every call asks the operating system.

/// Fills `buf` from the OS generator; `false` when the OS refuses.
pub fn fill_bytes(buf: &mut [u8]) -> bool {
    getrandom::fill(buf).is_ok()
}

/// # Safety
/// `b` is a `bytes` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_crypto_fill(b: *mut Vec<u8>) {
    // SAFETY: the caller's contract.
    if !fill_bytes(unsafe { &mut *b }) {
        crate::abi::panic("crypto_rand");
    }
}

/// A new `bytes` block of `n` bytes from the OS generator.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_crypto_bytes(n: i64) -> *mut Vec<u8> {
    let Ok(n) = usize::try_from(n) else {
        crate::abi::panic("value");
    };
    let mut buf = vec![0u8; n];
    if !fill_bytes(&mut buf) {
        crate::abi::panic("crypto_rand");
    }
    crate::abi::leak(buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn draw(n: usize) -> Vec<u8> {
        let mut b = vec![0u8; n];
        assert!(fill_bytes(&mut b));
        b
    }

    #[test]
    fn draws_do_not_repeat() {
        let draws: std::collections::HashSet<_> = (0..1000).map(|_| draw(32)).collect();
        assert_eq!(draws.len(), 1000);
    }

    #[test]
    fn the_native_entries_fill_and_allocate() {
        let b = yan_rt_crypto_bytes(32);
        // SAFETY: `b` is the fresh block `yan_rt_crypto_bytes` returned.
        unsafe {
            assert_eq!((*b).len(), 32);
            assert_ne!(*b, [0u8; 32]);
            yan_rt_crypto_fill(b);
            crate::bytes::yan_rt_bytes_free(b);
        }
    }

    #[test]
    fn fills_the_whole_buffer() {
        assert_ne!(draw(64), [0u8; 64]);
    }
}
