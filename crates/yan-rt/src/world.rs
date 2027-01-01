//! What a C program lets the exports of a library do (12.7, R672, RFC 0266). C makes a `yan_world`
//! that grants nothing, adds grants, and passes it to each export that uses a capability. There
//! each one becomes a handler: the host's, or one that reaches the granted part of it.

use std::collections::BTreeSet;
use std::ffi::{CStr, c_char};

use crate::abi::panic_with;
use crate::{envhandler, fshandler};

/// The build of the runtime, which tells how a [`World`] lies in memory.
const MADE_BY: u64 = {
    let b = crate::stamp::STAMP.as_bytes();
    let (mut h, mut i) = (0xcbf2_9ce4_8422_2325_u64, 0);
    while i < b.len() {
        h = (h ^ b[i] as u64).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h
};

/// The grants of one world. It owns the handlers that it gives, so they go when it does.
#[repr(C)]
pub struct World {
    /// [`MADE_BY`], first in every build. A program that links two shared libraries of Yan makes its worlds with the
    /// functions of one of them, and passes them to the exports of both.
    made_by: u64,
    /// The capabilities granted whole, by the name that `uses` has for each.
    whole: BTreeSet<String>,
    /// The directories that `fs` reads, and the handler that reads no other.
    dirs: Vec<String>,
    fs: Option<fshandler::Granted>,
    /// The variables that `env` reaches, and the handler for them.
    vars: Vec<String>,
    env: Option<envhandler::Granted>,
}

impl World {
    /// The handler of `cap`, if it is granted. A capability with no operation of the host's has the
    /// same word, which nothing reads.
    fn handler(&self, cap: &str) -> Option<u64> {
        if self.whole.contains(cap) {
            return Some(0);
        }
        match cap {
            "fs" => self.fs.as_ref().map(fshandler::Granted::handler),
            "env" => self.env.as_ref().map(envhandler::Granted::handler),
            _ => None,
        }
    }
}

/// The text of a grant that C passes.
///
/// # Safety
/// `s` is null or a NUL-terminated string.
unsafe fn named(s: *const c_char) -> String {
    let text = if s.is_null() {
        None
    } else {
        // SAFETY: the caller's contract.
        unsafe { CStr::from_ptr(s) }.to_str().ok()
    };
    match text {
        Some(t) if !t.is_empty() => t.to_owned(),
        _ => panic_with(
            "conversion",
            "the grant that C passed is no text or an empty one",
        ),
    }
}

/// A world that grants nothing.
#[unsafe(no_mangle)]
pub extern "C" fn yan_world_new() -> *mut World {
    Box::into_raw(Box::new(World {
        made_by: MADE_BY,
        whole: BTreeSet::new(),
        dirs: Vec::new(),
        fs: None,
        vars: Vec::new(),
        env: None,
    }))
}

/// Frees a world. A null one is none.
///
/// # Safety
/// `w` is null or came from [`yan_world_new`], and no call uses it.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_world_free(w: *mut World) {
    if !w.is_null() {
        // SAFETY: the caller's contract.
        drop(unsafe { Box::from_raw(w) });
    }
}

/// Grants the capability `cap`, as `uses` names it, whole.
///
/// # Safety
/// `w` came from [`yan_world_new`], no call uses it, and `cap` is a NUL-terminated string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_world_allow(w: *mut World, cap: *const c_char) {
    // SAFETY: the caller's contract.
    let (w, cap) = unsafe { (&mut *w, named(cap)) };
    w.whole.insert(cap);
}

/// Grants `fs` for reading the directory `dir` and what is below it, and for nothing else that `fs` may ever do.
///
/// # Safety
/// As for [`yan_world_allow`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_world_allow_read(w: *mut World, dir: *const c_char) {
    // SAFETY: the caller's contract.
    let (w, dir) = unsafe { (&mut *w, named(dir)) };
    w.dirs.push(dir);
    w.fs = Some(fshandler::Granted::new(w.dirs.clone()));
}

/// Grants `env` for the variable `var`.
///
/// # Safety
/// As for [`yan_world_allow`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_world_allow_var(w: *mut World, var: *const c_char) {
    // SAFETY: the caller's contract.
    let (w, var) = unsafe { (&mut *w, named(var)) };
    w.vars.push(var);
    w.env = Some(envhandler::Granted::new(w.vars.clone()));
}

/// The handler of the capability `cap` that an export uses, by the grants of `w`; a `contract` panic
/// where there is none.
///
/// # Safety
/// `w` is null or a live world, and `cap` a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_world_handler(w: *const World, cap: *const String) -> u64 {
    // SAFETY: the caller's contract. Of a world of another build only the first word is read.
    let (w, cap) = unsafe {
        if !w.is_null() && w.cast::<u64>().read() != MADE_BY {
            panic_with(
                "contract",
                "the `yan_world` that C passed is of a library that another yan built",
            )
        }
        (w.as_ref(), &*cap)
    };
    match w.and_then(|w| w.handler(cap)) {
        Some(h) => h,
        None => panic_with(
            "contract",
            &format!("the `yan_world` that C passed does not grant `{cap}`"),
        ),
    }
}

/// The names that C has of a library with an export that uses a capability.
pub const SYMBOLS: [&str; 5] = [
    "yan_world_allow",
    "yan_world_allow_read",
    "yan_world_allow_var",
    "yan_world_free",
    "yan_world_new",
];

#[cfg(test)]
mod tests {
    use super::*;

    /// Worlds that come and go, and threads that come and go with one world, leave nothing behind: every handler
    /// is the world's own.
    #[test]
    fn a_handler_is_the_worlds_on_every_thread() {
        for _ in 0..1000 {
            let w = yan_world_new();
            // SAFETY: one live world, and literals.
            unsafe {
                yan_world_allow_read(w, c"/srv".as_ptr());
                yan_world_allow_var(w, c"HOME".as_ptr());
                let (fs, env) = ((*w).handler("fs"), (*w).handler("env"));
                let of = &*w;
                let other = std::thread::scope(|s| {
                    s.spawn(|| (of.handler("fs"), of.handler("env"))).join()
                });
                assert_eq!(other.unwrap(), (fs, env));
                assert_eq!(envhandler::parent(env.unwrap()), Some(0));
                yan_world_free(w);
            }
        }
        // What `env.only` registers next has the first place after the host's.
        assert!(envhandler::only(0, Vec::new()) < 100);
    }

    #[test]
    fn a_world_has_what_it_was_given() {
        let w = yan_world_new();
        // SAFETY: one live world, and literals.
        let w = unsafe {
            assert_eq!((*w).handler("io"), None);
            yan_world_allow(w, c"io".as_ptr());
            yan_world_allow_read(w, c"/srv".as_ptr());
            &*w
        };
        assert_eq!(w.handler("io"), Some(0));
        assert_eq!(w.handler("env"), None);
        let fs = w.handler("fs").unwrap();
        assert_eq!(fshandler::parent(fs), Some(0));
        assert_eq!(w.handler("fs"), Some(fs));
        let other = std::thread::scope(|s| s.spawn(|| w.handler("fs").is_some()).join());
        assert!(other.unwrap());
        // SAFETY: the world is used no more.
        unsafe { yan_world_free(core::ptr::from_ref(w).cast_mut()) };
    }
}
