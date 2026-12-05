//! Where the interpreter's `io.read_line` and `io.read_all` read: the process's stdin, or the
//! bytes a caller of [`crate::run_with_input`] gives for the run (#2915).

use std::cell::RefCell;
use std::io::{BufRead, Cursor};

thread_local! {
    /// The input standing for stdin during a [`with`] call on this thread.
    static INPUT: RefCell<Option<Cursor<Vec<u8>>>> = const { RefCell::new(None) };
}

/// Run `f` with `input` standing for stdin on this thread; the previous input comes back after,
/// even when `f` unwinds.
pub(crate) fn with<T>(input: &[u8], f: impl FnOnce() -> T) -> T {
    struct Restore(Option<Cursor<Vec<u8>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let prev = self.0.take();
            INPUT.with(|i| *i.borrow_mut() = prev);
        }
    }
    let prev = INPUT.with(|i| i.borrow_mut().replace(Cursor::new(input.to_vec())));
    let _restore = Restore(prev);
    f()
}

/// `g` of the input standing for stdin, or of the process's stdin when there is none.
fn reading<T>(g: impl FnOnce(&mut dyn BufRead) -> T) -> T {
    INPUT.with(|i| match i.borrow_mut().as_mut() {
        Some(c) => g(c),
        None => g(&mut std::io::stdin().lock()),
    })
}

/// The next line, as [`yan_rt::abi::read_line`].
pub(crate) fn read_line() -> std::io::Result<Option<String>> {
    reading(|r| yan_rt::abi::read_line_from(r))
}

/// The rest of the input, as [`yan_rt::abi::read_all`].
pub(crate) fn read_all() -> std::io::Result<String> {
    reading(|r| yan_rt::abi::read_all_from(r))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn given_input_stands_for_stdin_and_is_restored() {
        with(b"a\r\nb", || {
            assert_eq!(read_line().ok(), Some(Some("a".to_owned())));
            with(b"", || assert_eq!(read_line().ok(), Some(None)));
            assert_eq!(read_all().ok(), Some("b".to_owned()));
        });
        assert!(INPUT.with(|i| i.borrow().is_none()));
    }
}
