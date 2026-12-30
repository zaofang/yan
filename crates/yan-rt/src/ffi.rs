//! Calls of foreign-library functions (12.1, 12.2) with integer, pointer, C-string and `f64`
//! arguments: the interpreter calls `call` and native code calls `yan_rt_ffi_call` and
//! `yan_rt_ffi_call_f64`, so both backends reach the symbol the same way.
//!
//! The System V x86-64 and AAPCS64 conventions assign integer and floating arguments to separate
//! register files in declaration order, so a function of up to `INTS` integers and `FLOATS`
//! floats is called through one signature that fills every register. AAPCS64 has eight integer
//! registers; System V has six and passes the seventh and eighth on the stack in order, where a
//! callee with seven or eight integer parameters reads them.

#[cfg(unix)]
use std::collections::HashMap;
use std::ffi::CString;
#[cfg(unix)]
use std::ffi::c_void;
#[cfg(unix)]
use std::sync::Mutex;

pub mod views;

pub const INTS: usize = 8;
pub const FLOATS: usize = 8;

/// The result type code: low 7 bits the width, bit 7 set for signed; 0 for no result.
pub fn int_kind(bits: u8, signed: bool) -> u8 {
    bits | (u8::from(signed) << 7)
}

/// The `kind` word native code passes: the result type code in the low byte, then one bit per
/// integer slot that holds a `*const String` to pass as a C string, then the `check` bits.
pub fn kind_word(kind: u8, cstr_mask: u32, check: i64) -> i64 {
    i64::from(kind) | i64::from(cstr_mask) << 8 | check
}

/// `check` bit: save the thread's error slot right after the call, for `last_code` (RFC 0135 D1).
pub const SAVE: i64 = 1 << 16;
/// `check` bit: zero the error slot just before the call (the bare `@errno` form).
pub const CLEAR: i64 = 1 << 17;
/// `check` bit: the slot is `GetLastError`, not `errno` (D2). Checks reject it off Windows, where
/// no foreign library loads anyway.
pub const LAST_ERROR: i64 = 1 << 18;
const CHECKS: i64 = SAVE | CLEAR | LAST_ERROR;

thread_local! {
    static CODE: std::cell::Cell<i32> = const { std::cell::Cell::new(0) };
}

/// The error slot as the last call made with `SAVE` on this thread left it.
pub fn last_code() -> i32 {
    CODE.with(std::cell::Cell::get)
}

#[cfg(any(target_os = "linux", target_os = "android"))]
pub(crate) fn errno_slot() -> *mut i32 {
    // SAFETY: returns the calling thread's `errno`.
    unsafe { libc::__errno_location() }
}

#[cfg(any(target_os = "macos", target_os = "ios", target_os = "freebsd"))]
pub(crate) fn errno_slot() -> *mut i32 {
    // SAFETY: as above.
    unsafe { libc::__error() }
}

/// Runs `f`, the foreign call, between the slot writes and reads that `check` asks for, so no
/// other code runs between the call and the read.
#[cfg(unix)]
#[allow(unsafe_code)]
fn checked<T>(check: i64, f: impl FnOnce() -> T) -> T {
    if check & CHECKS == 0 {
        return f();
    }
    let slot = errno_slot();
    if check & CLEAR != 0 {
        // SAFETY: `slot` is this thread's `errno`.
        unsafe { *slot = 0 };
    }
    let r = f();
    // SAFETY: as above.
    let code = unsafe { *slot };
    CODE.with(|c| c.set(code));
    r
}

#[cfg(not(unix))]
fn checked<T>(_check: i64, f: impl FnOnce() -> T) -> T {
    f()
}

/// A NUL-terminated copy of `s` for one call; interior NUL cannot cross as a `CStr` (12.3).
pub fn c_string(s: &str) -> Result<CString, String> {
    CString::new(s).map_err(|_| "a `CStr` argument with an interior NUL".to_owned())
}

type IntFn = extern "C" fn(
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
) -> i64;
type FloatFn = extern "C" fn(
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    i64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
    f64,
) -> f64;

#[cfg(unix)]
static SYMBOLS: Mutex<Option<HashMap<(String, String), usize>>> = Mutex::new(None);

/// A link name is a bare library name: a `/` would make `dlopen` load a path relative to the cwd.
/// The extern-block check (E919) and every lookup use this one test.
pub fn valid_link(link: &str) -> bool {
    !link.is_empty()
        && link
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
        && !link.starts_with('.')
}

#[cfg(unix)]
fn open(link: &str) -> *mut c_void {
    // Dev symlinks (`libm.so`) are absent on many hosts; the versioned names are tried next.
    for name in [
        format!("lib{link}.so"),
        format!("lib{link}.so.6"),
        format!("lib{link}.so.1"),
        format!("lib{link}.dylib"),
    ] {
        let c = CString::new(name).expect("no NUL in a library name");
        // SAFETY: `c` is a valid NUL-terminated string.
        let h = unsafe { libc::dlopen(c.as_ptr(), libc::RTLD_NOW | libc::RTLD_LOCAL) };
        if !h.is_null() {
            return h;
        }
    }
    std::ptr::null_mut()
}

#[cfg(not(unix))]
fn symbol(link: &str, _sym: &str) -> Result<usize, String> {
    Err(format!("cannot load library `{link}` on this target"))
}

#[cfg(unix)]
fn symbol(link: &str, sym: &str) -> Result<usize, String> {
    let mut g = SYMBOLS.lock().unwrap_or_else(|e| e.into_inner());
    let cache = g.get_or_insert_with(HashMap::new);
    let key = (link.to_owned(), sym.to_owned());
    if let Some(&a) = cache.get(&key) {
        return Ok(a);
    }
    if !valid_link(link) {
        return Err(format!("cannot load library `{link}`"));
    }
    let h = open(link);
    if h.is_null() {
        return Err(format!("cannot load library `{link}`"));
    }
    let c = CString::new(sym).map_err(|_| format!("bad symbol `{sym}`"))?;
    // SAFETY: `h` is a live handle and `c` is NUL-terminated.
    let p = unsafe { libc::dlsym(h, c.as_ptr()) };
    if p.is_null() {
        return Err(format!("`{link}` has no symbol `{sym}`"));
    }
    cache.insert(key, p as usize);
    Ok(p as usize)
}

/// Narrow the raw register `v` to the result type `kind`.
pub fn narrow(v: i64, kind: u8) -> i64 {
    let bits = u32::from(kind & 0x7f);
    if bits == 0 || bits >= 64 {
        return v;
    }
    let shift = 64 - bits;
    if kind & 0x80 != 0 {
        (v << shift) >> shift
    } else {
        ((v as u64) << shift >> shift) as i64
    }
}

/// Calls `sym` of the library linked as `link`; the integer result is narrowed to `kind`. `check`
/// holds the `SAVE`, `CLEAR` and `LAST_ERROR` bits.
#[allow(unsafe_code)]
pub fn call(
    link: &str,
    sym: &str,
    kind: u8,
    check: i64,
    ints: [i64; INTS],
    floats: [f64; FLOATS],
) -> Result<i64, String> {
    let a = symbol(link, sym)?;
    // SAFETY: the declaration in the extern block asserts the symbol's signature (12.1); extra
    // register arguments are ignored by a callee that does not read them.
    let f = unsafe { std::mem::transmute::<usize, IntFn>(a) };
    let r = checked(check, || {
        f(
            ints[0], ints[1], ints[2], ints[3], ints[4], ints[5], ints[6], ints[7], floats[0],
            floats[1], floats[2], floats[3], floats[4], floats[5], floats[6], floats[7],
        )
    });
    Ok(narrow(r, kind))
}

/// As `call` for a function returning `f64`.
#[allow(unsafe_code)]
pub fn call_f64(
    link: &str,
    sym: &str,
    check: i64,
    ints: [i64; INTS],
    floats: [f64; FLOATS],
) -> Result<f64, String> {
    let a = symbol(link, sym)?;
    // SAFETY: as in `call`.
    let f = unsafe { std::mem::transmute::<usize, FloatFn>(a) };
    Ok(checked(check, || {
        f(
            ints[0], ints[1], ints[2], ints[3], ints[4], ints[5], ints[6], ints[7], floats[0],
            floats[1], floats[2], floats[3], floats[4], floats[5], floats[6], floats[7],
        )
    }))
}

/// `() -> i64`: `last_code` for native code.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_ffi_code() -> i64 {
    i64::from(last_code())
}

fn fatal(m: &str) -> ! {
    use std::io::Write;
    crate::held::release_all();
    let _ = std::io::stdout().flush();
    eprintln!("yan: {m}");
    std::process::exit(1)
}

/// Replaces each slot of `mask` in `ints`, a `*const String`, with a C copy that `keep` holds.
///
/// # Safety
/// Each masked slot holds a pointer to a live `String`.
unsafe fn c_args(ints: &mut [i64; INTS], mask: i64, keep: &mut Vec<CString>) -> Result<(), String> {
    for (i, slot) in ints.iter_mut().enumerate() {
        if mask >> i & 1 == 1 {
            // SAFETY: the caller's contract.
            let s = unsafe { &*(*slot as *const String) };
            let c = c_string(s)?;
            *slot = c.as_ptr() as i64;
            keep.push(c);
        }
    }
    Ok(())
}

macro_rules! entry {
    ($name:ident, $ret:ty, |$link:ident, $sym:ident, $kind:ident, $ints:ident, $floats:ident| $call:expr) => {
        /// # Safety
        /// `link` and `sym` point to live `String`s, and so does each slot `kind` marks as a C
        /// string.
        #[allow(clippy::too_many_arguments)]
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            link: *const String,
            sym: *const String,
            kind: i64,
            i0: i64,
            i1: i64,
            i2: i64,
            i3: i64,
            i4: i64,
            i5: i64,
            i6: i64,
            i7: i64,
            f0: f64,
            f1: f64,
            f2: f64,
            f3: f64,
            f4: f64,
            f5: f64,
            f6: f64,
            f7: f64,
        ) -> $ret {
            // SAFETY: the caller passes live strings.
            let ($link, $sym) = unsafe { (&*link, &*sym) };
            let $kind = (kind as u8, kind & CHECKS);
            let mut $ints = [i0, i1, i2, i3, i4, i5, i6, i7];
            let $floats = [f0, f1, f2, f3, f4, f5, f6, f7];
            let mut keep = Vec::new();
            // SAFETY: the caller's contract.
            if let Err(m) = unsafe { c_args(&mut $ints, kind >> 8 & 0xff, &mut keep) } {
                fatal(&m);
            }
            match $call {
                Ok(v) => v,
                Err(m) => fatal(&m),
            }
        }
    };
}

entry!(yan_rt_ffi_call, i64, |link, sym, kind, ints, floats| call(
    link, sym, kind.0, kind.1, ints, floats
));
entry!(yan_rt_ffi_call_f64, f64, |link, sym, kind, ints, floats| {
    call_f64(link, sym, kind.1, ints, floats)
});

/// As `yan_rt_ffi_call`, for an extern with `View` or `MutView` parameters (12.5): `plan` is the
/// [`views::Plan::encode`] text, and each integer slot it names as a view holds a `List` block,
/// which the call packs and, for a `MutView`, writes back in place. A count that cannot be made
/// panics before the call (`contract` for unequal lengths, `conversion` for one too long).
/// Interim, #1524 item 2: deleted at L4 with [`views`].
///
/// # Safety
/// `link`, `sym` and `plan` point to live `String`s, each slot `kind` marks as a C string to a
/// live `String`, and each view slot of the plan to a live `List` block that nothing else borrows.
#[allow(clippy::too_many_arguments)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_ffi_call_views(
    link: *const String,
    sym: *const String,
    kind: i64,
    plan: *const String,
    i0: i64,
    i1: i64,
    i2: i64,
    i3: i64,
    i4: i64,
    i5: i64,
    i6: i64,
    i7: i64,
    f0: f64,
    f1: f64,
    f2: f64,
    f3: f64,
    f4: f64,
    f5: f64,
    f6: f64,
    f7: f64,
) -> i64 {
    // SAFETY: the caller passes live strings.
    let (link, sym, plan) = unsafe { (&*link, &*sym, &*plan) };
    let plan = views::Plan::decode(plan).unwrap_or_else(|m| fatal(&m));
    let mut ints = [i0, i1, i2, i3, i4, i5, i6, i7];
    let floats = [f0, f1, f2, f3, f4, f5, f6, f7];
    let mut keep = Vec::new();
    // SAFETY: the caller's contract.
    if let Err(m) = unsafe { c_args(&mut ints, kind >> 8 & 0xff, &mut keep) } {
        fatal(&m);
    }
    // The words are copied out, so two views of one list never alias, and copied back for a
    // `MutView`.
    let lists: Vec<(*mut crate::abi::List, bool)> = plan
        .views()
        .map(|(i, _, mutable)| (ints[i] as *mut crate::abi::List, mutable))
        .collect();
    let mut owned: Vec<Vec<u64>> = Vec::new();
    for ((l, _), (_, elem, _)) in lists.iter().zip(plan.views()) {
        // SAFETY: the caller's contract: a view slot holds a live `List` block.
        let l = unsafe { &**l };
        if l.words() != elem.words {
            fatal(&format!(
                "a view of `{sym}` has {}-slot elements, not {}",
                l.words(),
                elem.words
            ));
        }
        owned.push(l.slots().into_owned());
    }
    let mut data: Vec<&mut [u64]> = owned.iter_mut().map(|d| &mut d[..]).collect();
    let r = match views::call(
        link,
        sym,
        kind as u8,
        kind & CHECKS,
        &plan,
        ints,
        floats,
        &mut data,
    ) {
        Ok(Ok(v)) => v,
        Ok(Err(r)) => crate::abi::panic(r.kind()),
        Err(m) => fatal(&m),
    };
    for ((l, mutable), d) in lists.into_iter().zip(owned) {
        if mutable {
            // SAFETY: the caller's contract: nothing else borrows the block during the call.
            *unsafe { &mut *l }.edit() = d;
        }
    }
    r
}

#[cfg(all(test, unix))]
mod link_tests {
    use super::{int_kind, kind_word, symbol, valid_link, yan_rt_ffi_call};

    #[test]
    fn link_names_are_bare() {
        for ok in ["c", "m", "z", "stdc++", "foo-2.1", "a_b"] {
            assert!(valid_link(ok), "{ok}");
        }
        for bad in ["", "../evil", "/tmp/x", "./x", ".hidden", "a/b", "a b"] {
            assert!(!valid_link(bad), "{bad}");
        }
    }

    #[test]
    fn a_path_is_never_handed_to_dlopen() {
        assert_eq!(
            symbol("../evil", "f"),
            Err("cannot load library `../evil`".to_owned())
        );
    }

    /// A slot the kind word marks crosses as a C string: `strncmp(s, t, n)` and `strlen(s)` read
    /// the copies, and the unmarked slot stays an integer.
    #[test]
    #[allow(unsafe_code)]
    fn marked_slots_cross_as_c_strings() {
        let (link, strncmp, strlen) = ("c".to_owned(), "strncmp".to_owned(), "strlen".to_owned());
        let (a, b) = ("yan".to_owned(), "yak".to_owned());
        let p = |s: &String| s as *const String as i64;
        let kind = kind_word(int_kind(32, true), 0b011, 0);
        // SAFETY: every pointer is to a live `String`.
        let same = unsafe {
            yan_rt_ffi_call(
                &link,
                &strncmp,
                kind,
                p(&a),
                p(&b),
                2,
                0,
                0,
                0,
                0,
                0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
            )
        };
        assert_eq!(same, 0);
        let kind = kind_word(0, 0b1, 0);
        // SAFETY: as above.
        let len = unsafe {
            yan_rt_ffi_call(
                &link,
                &strlen,
                kind,
                p(&a),
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
                0.0,
            )
        };
        assert_eq!(len, 3);
    }

    /// The error slot is read right after the call: `strtol` past `i64` sets `ERANGE` with every
    /// result valid, so the slot is cleared first; `open` of a missing file returns -1 and sets
    /// `ENOENT`.
    #[test]
    fn the_error_slot_is_saved_after_the_call() {
        use super::{CLEAR, SAVE, c_string, call, last_code};
        let big = c_string("99999999999999999999999").expect("no NUL");
        let mut ints = [0; super::INTS];
        ints[0] = big.as_ptr() as i64;
        ints[2] = 10;
        let r = call(
            "c",
            "strtol",
            int_kind(64, true),
            SAVE | CLEAR,
            ints,
            [0.0; 8],
        );
        assert_eq!((r, last_code()), (Ok(i64::MAX), libc::ERANGE));
        let ok = c_string("12").expect("no NUL");
        ints[0] = ok.as_ptr() as i64;
        let r = call(
            "c",
            "strtol",
            int_kind(64, true),
            SAVE | CLEAR,
            ints,
            [0.0; 8],
        );
        assert_eq!((r, last_code()), (Ok(12), 0));
        let missing = c_string("/nonexistent/yan-errno").expect("no NUL");
        let mut ints = [0; super::INTS];
        ints[0] = missing.as_ptr() as i64;
        let r = call("c", "open", int_kind(32, true), SAVE, ints, [0.0; 8]);
        assert_eq!((r, last_code()), (Ok(-1), libc::ENOENT));
    }

    #[test]
    fn an_interior_nul_cannot_cross() {
        assert!(super::c_string("a\0b").is_err());
    }
}
