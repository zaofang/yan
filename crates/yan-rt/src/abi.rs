//! The C-ABI entry points native code calls (R561).

use crate::os::HashMap;
use crate::os::Mutex;
#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::RefCell;
use core::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use crate::elem::Stored;
#[cfg(feature = "hosted")]
pub use crate::hostabi::*;

/// # Safety
/// `ptr` points to `len` bytes of UTF-8.
unsafe fn text<'a>(ptr: *const u8, len: usize) -> &'a str {
    // SAFETY: the caller's contract.
    unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr, len)) }
}

/// `n`, a count that the program gives, as a size: 0 for a negative one, and the largest size for one
/// that the target's addresses do not reach.
pub(crate) fn size(n: i64) -> usize {
    usize::try_from(n.max(0)).unwrap_or(usize::MAX)
}

/// `std.io.print`: the text and a newline on stdout.
///
/// # Safety
/// `ptr` points to `len` bytes of UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_print(ptr: *const u8, len: u64) {
    // SAFETY: forwarded.
    let s = unsafe { text(ptr, len as usize) };
    crate::held::write_line(crate::held::Stream::Out, s);
}

/// `std.io.eprint`: the text and a newline on stderr.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_eprint_str(s: *const String) {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    crate::held::write_line(crate::held::Stream::Err, s);
}

/// The exit status of a panic of `kind`: 134 for the abort that ends a drain (9.4), else 101.
pub fn panic_exit(kind: &str) -> i32 {
    if kind == "shutdown" { 134 } else { 101 }
}

/// A panic raised at site `ptr[..len]`, a kind of 8.3 or a site key of
/// [`crate::panic_text`]: reported on stderr with the message the site and the operand fields
/// set before the call give, exit status [`panic_exit`]. A `diverged` panic after a replayed
/// operation diverged names that divergence (R1202), which only the runtime holds.
///
/// In a pool arm this unwinds to the worker boundary. Runtime entry points that can
/// raise a Yan panic use `C-unwind` for the same reason.
///
/// # Safety
/// `ptr` points to `len` bytes of UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_panic(ptr: *const u8, len: u64) -> ! {
    // SAFETY: forwarded.
    let key = unsafe { text(ptr, len as usize) };
    // The program's own handler of `alloc` may have nothing left for the text.
    let _heap = crate::bound::on_host();
    if key == "diverged"
        && let Some((index, message)) = crate::replay::divergence_text()
    {
        set_panic_fields(vec![("index", PanicOperand::Int(index as i128))]);
        panic_with(key, &message)
    }
    let fields = panic_fields();
    let (kind, message) = crate::panic_text::describe(key, &fields);
    panic_with(kind, &message)
}

/// A panic of `kind` with `message`: reported on stderr, exit status [`panic_exit`].
pub(crate) fn panic_with(kind: &str, message: &str) -> ! {
    let code = panic_exit(kind);
    crate::pool::arm_failed(kind, message, code);
    crate::abort::end(kind, message, code)
}

/// Set the operand fields (R796) of the panic about to be raised with [`panic_with`], for a
/// site whose message names a value the fields leave out, such as text.
pub(crate) fn set_panic_fields(fields: Vec<(&'static str, PanicOperand)>) {
    if crate::pool::on_worker() {
        WORKER_PANIC_FIELDS.with(|slot| *slot.borrow_mut() = fields);
    } else {
        *PANIC_FIELDS.lock().expect("not poisoned") = fields;
    }
}

/// A panic operand, as in the interpreter's `Operand`: an integer or a type name.
#[derive(Debug, Clone, PartialEq)]
pub enum PanicOperand {
    Int(i128),
    /// A `uint128` operand, whose values above `2**127 - 1` an [`PanicOperand::Int`] cannot hold
    /// (#2935).
    Uint(u128),
    Float(f64),
    Bool(bool),
    /// An item identity hash (R882).
    Hash([u8; 32]),
    Type(String),
}

static PANIC_FIELDS: Mutex<Vec<(&'static str, PanicOperand)>> = Mutex::new(Vec::new());

crate::os::per_thread! {
    // A sibling must not overwrite these between decoding the operands and formatting the panic.
    static WORKER_PANIC_FIELDS: core::cell::RefCell<Vec<(&'static str, PanicOperand)>> =
        const { core::cell::RefCell::new(Vec::new()) };
}

/// The operand fields of the panic being reported (R796, R883).
pub fn panic_fields() -> Vec<(&'static str, PanicOperand)> {
    if crate::pool::on_worker() {
        WORKER_PANIC_FIELDS.with(|slot| slot.borrow().clone())
    } else {
        PANIC_FIELDS.lock().expect("not poisoned").clone()
    }
}

fn ops_fields(
    kind: &str,
    bits: u64,
    signed: u64,
    a: i64,
    b: i64,
) -> Vec<(&'static str, PanicOperand)> {
    let wide = |x: i64| {
        if signed == 0 && bits == 64 {
            i128::from(x as u64)
        } else {
            i128::from(x)
        }
    };
    let mut f = Vec::new();
    match kind {
        "overflow" => {
            let ty = format!("{}{bits}", if signed != 0 { 'i' } else { 'u' });
            f.push(("type", PanicOperand::Type(ty)));
            f.push(("left", PanicOperand::Int(wide(a))));
            f.push(("right", PanicOperand::Int(wide(b))));
        }
        "div_zero" => {
            f.push(("dividend", PanicOperand::Int(wide(a))));
            f.push(("divisor", PanicOperand::Int(wide(b))));
        }
        "bounds" => {
            f.push(("index", PanicOperand::Int(wide(a))));
            f.push(("length", PanicOperand::Int(wide(b))));
        }
        _ => {}
    }
    f
}

/// A panic of kind `ptr[..len]` with integer operands `a` and `b` of the integer type of `bits`
/// width and signedness `signed`: `overflow` carries `type`, `left`, `right`; `div_zero` carries
/// `dividend`, `divisor`; `bounds` carries `index`, `length`; the rest carry none. Reported as [`yan_rt_panic`].
///
/// # Safety
/// `ptr` points to `len` bytes of UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_panic_ops(
    ptr: *const u8,
    len: u64,
    bits: u64,
    signed: u64,
    a: i64,
    b: i64,
) -> ! {
    // SAFETY: forwarded.
    let key = unsafe { text(ptr, len as usize) };
    let kind = crate::panic_text::kind_of(key).unwrap_or(key);
    let f = ops_fields(kind, bits, signed, a, b);
    set_panic_fields(f);
    // SAFETY: forwarded.
    unsafe { yan_rt_panic(ptr, len) }
}

/// The payload of a `bounds` panic for a dict or sorted-dict key that is not held (R884), the
/// one representation every backend builds: `key_hash`, the first 64 bits of BLAKE3 over the
/// key's canonical encoding ([`crate::keyhash::hash`]) as an unsigned integer, then `key_type`,
/// the key's static type as Yan Core prints it (`i64`, `Str`, `Tuple(i64, Str)`), as R1495 names
/// a key it does not show by value.
pub fn key_fields(hash: u64, ty: &str) -> Vec<(&'static str, PanicOperand)> {
    vec![
        ("key_hash", PanicOperand::Int(i128::from(hash))),
        ("key_type", PanicOperand::Type(ty.to_owned())),
    ]
}

/// # Safety
/// `rec` points to `3 * n` words as for [`yan_rt_panic_fields`].
unsafe fn decode_fields(n: u64, rec: *const u64) -> Vec<(&'static str, PanicOperand)> {
    // SAFETY: the caller's contract.
    let words = unsafe { core::slice::from_raw_parts(rec, 3 * n as usize) };
    words
        .chunks(3)
        .map(|w| {
            // SAFETY: a name is a live `Str` block, which lives for the whole run.
            let name: &'static str = Box::leak(
                unsafe { &*(w[0] as *const String) }
                    .clone()
                    .into_boxed_str(),
            );
            let v = match w[1] {
                0 => PanicOperand::Int(i128::from(w[2] as i64)),
                1 => PanicOperand::Int(i128::from(w[2])),
                2 => PanicOperand::Float(f64::from_bits(w[2])),
                // SAFETY: a `Str` block of 64 hex digits.
                4 => PanicOperand::Hash(unhex(unsafe { &*(w[2] as *const String) })),
                _ => PanicOperand::Bool(w[2] != 0),
            };
            (name, v)
        })
        .collect()
}

fn unhex(s: &str) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (o, p) in out.iter_mut().zip(s.as_bytes().chunks(2)) {
        *o = u8::from_str_radix(core::str::from_utf8(p).unwrap_or("0"), 16).unwrap_or(0);
    }
    out
}

/// A panic of kind `ptr[..len]` with `n` named scalar operands: `rec` holds `n` triples of a
/// `Str` block (the name), a tag (0 signed, 1 unsigned, 2 float bits, 3 bool, 4 hex hash `Str` block) and the value.
/// `msg` is null, for the message the site and the fields give, or a `Str` block with the
/// message itself (an `assert`'s line and sides, R885).
///
/// # Safety
/// `ptr` points to `len` bytes of UTF-8; `rec` to `3 * n` words whose first of each triple is a
/// live `Str` block; `msg` is null or a live `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_panic_fields(
    ptr: *const u8,
    len: u64,
    n: u64,
    rec: *const u64,
    msg: *const String,
) -> ! {
    // SAFETY: the caller's contract.
    let f = unsafe { decode_fields(n, rec) };
    set_panic_fields(f);
    if msg.is_null() {
        // SAFETY: forwarded.
        unsafe { yan_rt_panic(ptr, len) }
    }
    // SAFETY: the caller's contract.
    let (key, msg) = unsafe { (text(ptr, len as usize), &*msg) };
    panic_with(crate::panic_text::raised_kind(key), msg)
}

/// The message of an `assert` panic at `line` (R885): with the sides `left` and `right`, `Str`
/// blocks of each side as `codes` names it (`yan_rt::panic_text::Side::code`, the left side's in
/// the low byte and the right side's in the next), or with neither when both are null.
///
/// # Safety
/// `left` and `right` are both null or both live `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_assert_text(
    line: i64,
    left: *const String,
    right: *const String,
    codes: i64,
) -> *mut String {
    use crate::panic_text::Side;
    let sides = (!left.is_null() && !right.is_null()).then(|| {
        // SAFETY: the caller's contract.
        let (l, r) = unsafe { ((*left).as_str(), (*right).as_str()) };
        [Side::decode(codes & 0xff, l), Side::decode(codes >> 8, r)]
    });
    str_block(&crate::panic_text::assert(line, sides))
}

// `Str` and `List` values in native code are pointers to these blocks; `drop` (5.4) frees them.

pub use crate::listblock::{LIST_LEN, LIST_PTR, List};

/// A block for `x`. A [`List`] has one of its own kind: [`leak_list`].
pub(crate) fn leak<T>(x: T) -> *mut T {
    debug_assert!(!core::any::type_name::<T>().ends_with("listblock::List"));
    let p = Box::into_raw(Box::new(x));
    crate::heap::block_taken(p as usize, crate::heap::release_box::<T>);
    p
}

pub(crate) fn leak_list(list: List) -> *mut List {
    list_block(list.in_block())
}

fn list_block(p: *mut List) -> *mut List {
    // SAFETY: what frees it is the block's own.
    crate::heap::block_taken(p as usize, |p| unsafe { List::free_block(p as *mut List) });
    // SAFETY: a freshly allocated runtime list, untracked by block_freed before being freed.
    unsafe { crate::pool::track_container(p as usize, crate::pool::Container::List) };
    p
}

pub(crate) fn panic(kind: &str) -> ! {
    // SAFETY: a str is valid UTF-8.
    unsafe { yan_rt_panic(kind.as_ptr(), kind.len() as u64) }
}

/// A `Str` block for `s`, owned by the program from now on.
pub fn str_block(s: &str) -> *mut String {
    leak(s.to_owned())
}

/// The blocks of literals, in runs that each have room for twice as many as the one before. A run never
/// moves, so its address tells a literal from any other block, which every free of a `Str` does.
static LITERALS: Mutex<Vec<Vec<String>>> = Mutex::new(Vec::new());
/// Where the runs start, and 0 after the last.
static RUNS: [AtomicUsize; 40] = [const { AtomicUsize::new(0) }; 40];

/// How many blocks run `k` has room for.
const fn run_len(k: usize) -> usize {
    256 << k
}

/// Whether `s` is the block of a literal.
#[inline]
pub(crate) fn is_static(s: *const String) -> bool {
    for (k, run) in RUNS.iter().enumerate() {
        let at = run.load(Relaxed);
        if at == 0 {
            return false;
        }
        if (s as usize).wrapping_sub(at) < run_len(k) * size_of::<String>() {
            return true;
        }
    }
    false
}

/// A `Str` block for a literal. It lives for the whole run, is not counted as live, and
/// [`yan_rt_str_free`] ignores it, so every use of the literal may drop it.
pub fn static_str_block(s: &str) -> *mut String {
    let mut runs = LITERALS.lock().expect("not poisoned");
    let k = runs.len();
    if runs.last().is_none_or(|r| r.len() == run_len(k - 1)) {
        let run = Vec::with_capacity(run_len(k));
        RUNS[k].store(run.as_ptr() as usize, Relaxed);
        runs.push(run);
    }
    let run = runs.last_mut().expect("a run");
    run.push(s.to_owned());
    let last = run.len() - 1;
    &raw mut run[last]
}

/// A literal's `Str` block, built from its `len` bytes of UTF-8 at `ptr` by the entry point of a
/// native object.
///
/// # Safety
/// `ptr` points to `len` bytes of UTF-8.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_static_str(ptr: *const u8, len: u64) -> *mut String {
    // SAFETY: forwarded.
    static_str_block(unsafe { text(ptr, len as usize) })
}

/// Runs `init`, which makes a native object's literals, unless it has run: C may call an export
/// (12.7) from any thread, and there may be no `main` before it. `ready` is zero until then.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_once(ready: &core::sync::atomic::AtomicU64, init: extern "C" fn()) {
    use core::sync::atomic::Ordering::{Acquire, Release};
    static TURN: Mutex<()> = Mutex::new(());
    if ready.load(Acquire) == 1 {
        return;
    }
    let _turn = TURN.lock().expect("not poisoned");
    if ready.load(Acquire) == 0 {
        init();
        ready.store(1, Release);
    }
}

/// Free a `Str` block, unless it is a literal's.
///
/// # Safety
/// `s` is a `Str` block that nothing uses afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_free(s: *mut String) {
    if is_static(s) {
        return;
    }
    crate::heap::block_freed(s as usize);
    // SAFETY: the caller's contract; the block came from `leak`.
    drop(unsafe { Box::from_raw(s) });
}

/// Free a `List` block, not its elements' blocks.
///
/// # Safety
/// `l` is a `List` block that nothing uses afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_free(l: *mut List) {
    crate::heap::block_freed(l as usize);
    // SAFETY: the caller's contract; the block came from `leak`.
    unsafe { List::free_block(l) };
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_print_str(s: *const String) {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    // SAFETY: a String is UTF-8.
    unsafe { yan_rt_print(s.as_ptr(), s.len() as u64) }
}

/// `main` failed: its error, shown, on stderr, then exit status 1.
///
/// # Safety
/// `s` is a `Str` block that nothing uses afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fail_main(s: *mut String, code: i64) -> ! {
    crate::os::flush();
    // SAFETY: the caller's contract.
    crate::os::eprintln!("{}", unsafe { &*s });
    // SAFETY: the caller's contract.
    unsafe { yan_rt_str_free(s) };
    yan_rt_exit(code)
}

crate::os::per_thread! {
    static FS_REASON: core::cell::RefCell<String> = const { core::cell::RefCell::new(String::new()) };
}

/// What `list_dir(dir)` returns for the entry `names`: each joined onto `dir` with `/`, sorted by
/// name so the order does not depend on the host.
pub fn list_entries(dir: &str, names: Vec<String>) -> Vec<String> {
    let names = names.into_iter().map(String::into_bytes).collect();
    dir_entries(dir.as_bytes(), names)
        .into_iter()
        // Joining UTF-8 onto UTF-8 with `/` stays UTF-8.
        .map(|(_, p)| String::from_utf8(p).expect("UTF-8 joined onto UTF-8"))
        .collect()
}

/// What `read_dir(dir)` returns for the entry `names`: each name with its path, `dir` joined with
/// `/` and the name (a trailing `/` on `dir` is not doubled), sorted by name in byte order
/// (R1109).
pub fn dir_entries(dir: &[u8], mut names: Vec<Vec<u8>>) -> Vec<(Vec<u8>, Vec<u8>)> {
    names.sort_unstable();
    let base = dir.strip_suffix(b"/").unwrap_or(dir);
    names
        .into_iter()
        .map(|n| {
            let p = [base, b"/", &n].concat();
            (n, p)
        })
        .collect()
}

/// The `list[DirEntry]` block of a `read_dir`: per entry the name's `bytes` block, then the
/// path's; or null with the reason recorded.
pub fn dir_entry_list(dir: &[u8], names: Result<Vec<Vec<u8>>, String>) -> *mut List {
    match names {
        Ok(names) => {
            let entries = dir_entries(dir, names).into_iter();
            let slots = entries.flat_map(|(n, p)| [leak(n) as u64, leak(p) as u64]);
            leak_list(List::images(2, slots.collect()))
        }
        Err(reason) => {
            set_fs_reason(reason);
            core::ptr::null_mut()
        }
    }
}

/// The `list[Path]` block of a listing, or null with the reason recorded.
pub fn entries_list(dir: &str, names: Result<Vec<String>, String>) -> *mut List {
    match names {
        Ok(names) => {
            let entries = list_entries(dir, names);
            str_list(entries.iter().map(String::as_str))
        }
        Err(reason) => {
            set_fs_reason(reason);
            core::ptr::null_mut()
        }
    }
}

pub(crate) fn set_fs_reason(reason: String) {
    FS_REASON.with(|r| *r.borrow_mut() = reason);
}

/// The reason the last `yan_rt_fs_read` on this thread failed.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fs_reason() -> *mut String {
    FS_REASON.with(|r| str_block(&r.borrow()))
}

/// # Safety
/// `a` and `b` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_concat(a: *const String, b: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    let (a, b) = unsafe { (&*a, &*b) };
    let mut s = String::with_capacity(a.len() + b.len());
    s.push_str(a);
    s.push_str(b);
    leak(s)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_i64(x: i64) -> *mut String {
    leak(x.to_string())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_u64(x: u64) -> *mut String {
    leak(x.to_string())
}

/// `show` of a `Ptr` with address `addr`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_ptr(addr: u64) -> *mut String {
    leak(crate::fmt::ptr_text(addr))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_f64(x: f64) -> *mut String {
    leak(crate::fmt::float_repr(x))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_fixed(x: f64, prec: i64) -> *mut String {
    leak(crate::fmt::float_fixed(x, size(prec)))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_float(x: f64, prec: i64, form: i64) -> *mut String {
    leak(crate::fmt::float_form(x, prec, form))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_div_i64(a: i64, b: i64) -> f64 {
    crate::num::div_i128(a.into(), b.into())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_div_u64(a: u64, b: u64) -> f64 {
    crate::num::div_i128(a.into(), b.into())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_show_bool(x: u8) -> *mut String {
    leak(if x != 0 { "True" } else { "False" }.to_owned())
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_repr(s: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    leak(crate::fmt::repr(unsafe { &*s }))
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_grapheme_count(s: *const String) -> i64 {
    // SAFETY: the caller's contract.
    crate::text::grapheme_count(unsafe { &*s }) as i64
}

/// Part `i` (0 before, 1 separator, 2 after) of `s` partitioned at `sep`, as a new `Str` block.
///
/// # Safety
/// `s` and `sep` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_partition(
    s: *const String,
    sep: *const String,
    i: i64,
) -> *mut String {
    // SAFETY: the caller's contract.
    let (a, m, b) = crate::text::partition(unsafe { &*s }, unsafe { &*sep });
    str_block([a, m, b][i as usize])
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_char_count(s: *const String) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { &*s }.chars().count() as i64
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_byte_len(s: *const String) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { &*s }.len() as i64
}

/// `int(s)`: panics `conversion` unless `s.strip()` is an integer.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_int_of(s: *const String) -> i64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    match crate::text::parse_int(s.trim()) {
        Some(i) => i as i64,
        None => panic_with("conversion", &crate::panic_text::int_literal(s)),
    }
}

/// `float(s)`: panics `conversion` unless `s.strip()` is a float.
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_float_of(s: *const String) -> f64 {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    match crate::text::parse_float(s.trim()) {
        Some(f) => f,
        None => panic_with("conversion", &crate::panic_text::float_literal(s)),
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_trunc_f64(x: f64) -> i64 {
    crate::num::trunc_i64(x).unwrap_or_else(|| panic(crate::num::FLOAT_TO_INT))
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_round_f64(x: f64) -> i64 {
    crate::num::round_i64(x).unwrap_or_else(|| panic(crate::num::FLOAT_TO_INT))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_int_to_f64(i: i64) -> f64 {
    i as f64
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_abs_i64(i: i64) -> i64 {
    i.checked_abs().unwrap_or_else(|| panic("overflow"))
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_abs_f64(x: f64) -> f64 {
    crate::nan::abs(x)
}

/// -1, 0 or 1 as `a` is before, equal to or after `b` in the order `Ord` gives floats (7.7).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_float_cmp(a: f64, b: f64) -> i64 {
    crate::num::float_cmp(a, b) as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_is_nan(x: f64) -> u8 {
    u8::from(x.is_nan())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_is_inf(x: f64) -> u8 {
    u8::from(x.is_infinite())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_is_finite(x: f64) -> u8 {
    u8::from(x.is_finite())
}

/// `math.roundeven` (RFC 0172 D3).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_roundeven(x: f64) -> f64 {
    crate::math::roundeven(x)
}

/// `math.round`, ties away from zero (RFC 0172 D3).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_round_away(x: f64) -> f64 {
    crate::math::round_away(x)
}

/// `math.sqrt` to nearest.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sqrt(x: f64) -> f64 {
    crate::nan::canon(x.sqrt())
}

/// `math.logb` (RFC 0172 D4).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_logb(x: f64) -> f64 {
    crate::math::logb(x)
}

/// `x.hex()`: CPython's `float.hex` (RFC 0172 D10).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_float_hex(x: f64) -> *mut String {
    leak(crate::fmt::float_hex(x))
}

/// Parse `s` as a hexadecimal-significand float into `out[0]`; 1 when it parsed (RFC 0172 D10).
///
/// # Safety
/// `s` is a `Str` block; `out` has one word.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_parse_hex_float(s: *const String, out: *mut f64) -> u8 {
    // SAFETY: the caller's contract.
    match crate::text::parse_hex_float(unsafe { &*s }) {
        Some(v) => {
            unsafe { *out = v };
            1
        }
        None => 0,
    }
}

/// `math.to_bits`: the encoding of `x`, unchanged (RFC 0172 D9).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_f64_to_bits(x: f64) -> u64 {
    x.to_bits()
}

/// `math.from_bits`: the float with encoding `b`, a signaling or payload NaN included (RFC 0172 D9).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_f64_from_bits(b: u64) -> f64 {
    f64::from_bits(b)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_floor(x: f64) -> f64 {
    crate::nan::floor(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_ceil(x: f64) -> f64 {
    crate::nan::ceil(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_trunc(x: f64) -> f64 {
    crate::nan::trunc(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_next_up(x: f64) -> f64 {
    crate::nan::next_up(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_next_down(x: f64) -> f64 {
    crate::nan::next_down(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fmod(x: f64, y: f64) -> f64 {
    crate::nan::fmod(x, y)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pow(x: f64, y: f64) -> f64 {
    crate::math::pow(x, y)
}

pub(crate) fn str_list<'a>(parts: impl Iterator<Item = &'a str>) -> *mut List {
    let blocks = parts.map(|p| str_block(p) as u64).collect();
    leak_list(List::images(1, blocks))
}

/// # Safety
/// `s` is a `Str` block; `sep` is one when `tag` is 0.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_split(
    s: *const String,
    tag: i64,
    sep: *const String,
) -> *mut List {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    if tag == 0 {
        // SAFETY: the caller's contract.
        str_list(s.split(unsafe { &**sep }))
    } else {
        str_list(crate::text::split_whitespace(s))
    }
}

/// # Safety
/// `s` and `sep` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_piece_from(
    s: *const String,
    sep: *const String,
    how: i64,
    end: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    let (s, sep) = unsafe { (&*s, &*sep) };
    crate::text::piece_from(s, crate::text::Parts::of(how, sep), end)
}

/// # Safety
/// `s` and `sep` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_piece_to(
    s: *const String,
    sep: *const String,
    how: i64,
    start: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    let (s, sep) = unsafe { (&*s, &*sep) };
    crate::text::piece_to(s, crate::text::Parts::of(how, sep), start)
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_piece(s: *const String, start: i64, end: i64) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(crate::text::piece(unsafe { &*s }, start, end))
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_splitlines(s: *const String) -> *mut List {
    // SAFETY: the caller's contract.
    str_list(crate::text::splitlines(unsafe { &*s }))
}

/// The slots of a new element inserted at `i`, clamped as `list.insert` does (negative counts from
/// the end); later elements shift up. Valid until the list next grows.
///
/// # Safety
/// `l` is a `List` block that nothing else borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_insert(l: *mut List, i: i64) -> *mut u64 {
    // SAFETY: the caller supplies a live list; its slots may retain new blocks.
    unsafe { crate::pool::track_container(l as usize, crate::pool::Container::List) };
    // SAFETY: the caller's contract.
    let l = unsafe { &mut *l };
    l.insert(crate::list::insert_at(i.into(), l.len())).cast()
}

/// Removes element `i` of `l`; the caller has taken its value.
///
/// # Safety
/// `l` is a `List` block that nothing else borrows, and `i` is in range.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_remove(l: *mut List, i: i64) {
    // SAFETY: the caller's contract.
    let l = unsafe { &mut *l };
    l.remove(i as usize);
}

/// A new list of elements `i..j`, shallow-copied; panics when out of range.
///
/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_list_slice_exact(
    l: *const List,
    i: i64,
    j: i64,
) -> *mut List {
    // SAFETY: the caller's contract.
    let l = unsafe { &*l };
    let n = l.len();
    let (Ok(x), Ok(y)) = (usize::try_from(i), usize::try_from(j)) else {
        panic_with(
            "bounds",
            &crate::panic_text::slice(i.into(), j.into(), n as i128),
        )
    };
    if x > y || y > n {
        panic_with(
            "bounds",
            &crate::panic_text::slice(i.into(), j.into(), n as i128),
        );
    }
    leak_list(l.range(x, y))
}

/// Parse `s` as an int into `out[0]`; 1 when it parsed.
///
/// # Safety
/// `s` is a `Str` block; `out` has one word.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_parse_int(s: *const String, out: *mut i64) -> u8 {
    // SAFETY: the caller's contract.
    match crate::text::parse_int(unsafe { &*s }) {
        Some(v) => {
            unsafe { *out = v as i64 };
            1
        }
        None => 0,
    }
}

/// Parse `s` as a float into `out[0]`; 1 when it parsed.
///
/// # Safety
/// `s` is a `Str` block; `out` has one word.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_parse_float(s: *const String, out: *mut f64) -> u8 {
    // SAFETY: the caller's contract.
    match crate::text::parse_float(unsafe { &*s }) {
        Some(v) => {
            unsafe { *out = v };
            1
        }
        None => 0,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_ldexp(x: f64, n: i64) -> f64 {
    crate::math::ldexp(x, n.into())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_frexp_m(x: f64) -> f64 {
    crate::math::frexp(x).0
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_frexp_e(x: f64) -> i64 {
    crate::math::frexp(x).1.into()
}

/// The quotient of `math.remquo`: the sign of x/y and the nearest quotient mod 2^63 (RFC 0171).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_remquo_q(x: f64, y: f64) -> i64 {
    crate::math::remquo_q(x, y)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_math1(op: i64, x: f64) -> f64 {
    crate::math::MATH1[op as usize](x)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_math2(op: i64, x: f64, y: f64) -> f64 {
    crate::math::MATH2[op as usize](x, y)
}

/// # Safety
/// `xs` is a `List` block of floats; `ys` is one too, or null for a plain sum.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_dot_exact(
    xs: *const List,
    ys: *const List,
    mode: i64,
) -> f64 {
    let floats = |l: *const List| -> Vec<f64> {
        // SAFETY: the caller's contract.
        unsafe { &*l }
            .slots()
            .iter()
            .map(|w| f64::from_bits(*w))
            .collect()
    };
    let ys = (!ys.is_null()).then(|| floats(ys));
    crate::math::dot_exact(&floats(xs), ys.as_deref(), mode).unwrap_or_else(|| panic("value"))
}

/// The float `sum` of the elements of a list of floats from `from` on, in the reduction order of
/// 9.3 (R382).
///
/// # Safety
/// `xs` is a `List` block of floats, and `from` is at most its length.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_sum_f64(xs: *const List, from: i64) -> f64 {
    // SAFETY: the caller's contract.
    let fs: Vec<f64> = unsafe { &*xs }
        .slots()
        .iter()
        .skip(size(from))
        .map(|w| f64::from_bits(*w))
        .collect();
    crate::num::sum_f64(&fs)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_rounded(op: i64, mode: i64, x: f64, y: f64, z: f64) -> f64 {
    crate::math::rounded(op, mode, x, y, z)
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_pown(x: f64, n: i64) -> f64 {
    crate::math::pown(x, n.into())
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_copysign(x: f64, y: f64) -> f64 {
    crate::nan::copysign(x, y)
}

/// `s` repeated `n` times, empty for `n <= 0` (`std.text.repeat`).
///
/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_str_repeat(s: *const String, n: i64) -> *mut String {
    // SAFETY: the caller's contract.
    let s = unsafe { &*s };
    let n = usize::try_from(n.max(0)).unwrap_or_else(|_| panic("alloc"));
    crate::heap::checked_size(s.len(), n, usize::MAX).unwrap_or_else(|| panic("alloc"));
    leak(s.repeat(n))
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_upper(s: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(&unsafe { &*s }.to_uppercase())
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_lower(s: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(&unsafe { &*s }.to_lowercase())
}

/// # Safety
/// `s` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_strip(s: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    str_block(unsafe { &*s }.trim())
}

/// # Safety
/// `s` and `p` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_starts(s: *const String, p: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(unsafe { &*s }.starts_with(unsafe { &**p }))
}

/// # Safety
/// `s` and `p` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_ends(s: *const String, p: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(unsafe { &*s }.ends_with(unsafe { &**p }))
}

/// # Safety
/// `s` and `p` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_contains(s: *const String, p: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(unsafe { &*s }.contains(unsafe { &**p }))
}

/// # Safety
/// `s` is a `Str` block; `c` is a char scalar.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_contains_char(s: *const String, c: i64) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(
        u32::try_from(c)
            .ok()
            .and_then(char::from_u32)
            .is_some_and(|c| unsafe { &*s }.contains(c)),
    )
}

/// # Safety
/// `s`, `p` and `q` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_replace(
    s: *const String,
    p: *const String,
    q: *const String,
) -> *mut String {
    // SAFETY: the caller's contract.
    let (s, p, q) = unsafe { (&*s, &*p, &*q) };
    str_block(&s.replace(p.as_str(), q))
}

/// # Safety
/// `sep` is a `Str` block; `l` is a `List` of `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_join(sep: *const String, l: *const List) -> *mut String {
    // SAFETY: the caller's contract.
    let (sep, l) = unsafe { (&*sep, &*l) };
    // SAFETY: each one-word element of a `list[str]` is a `Str` block.
    let parts: Vec<&str> = l
        .slots()
        .iter()
        .map(|&w| unsafe { &*(w as *const String) }.as_str())
        .collect();
    str_block(&parts.join(sep))
}

/// -1, 0 or 1 by the bytes of `a` and `b`.
///
/// # Safety
/// `a` and `b` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_cmp(a: *const String, b: *const String) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { (*a).cmp(&*b) as i64 }
}

/// # Safety
/// `a` and `b` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_str_eq(a: *const String, b: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(unsafe { *a == *b })
}

/// An empty list of elements of `size` bytes, laid out as the literal `layout` says
/// ([`crate::elem`]), or as images when it is null.
///
/// # Safety
/// `layout` is null or a literal's `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_new(size: u64, layout: *const String) -> *mut List {
    // SAFETY: the caller's contract.
    leak_list(List::new(unsafe { stored(size, layout) }))
}

/// A list of `n` elements, all zero, which the program writes before it reads them: a list whose elements it names.
///
/// # Safety
/// As for [`yan_rt_list_new`]; `n` is the count of elements in the program's text.
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe extern "C" fn yan_rt_list_filled(size: u64, layout: *const String, n: u64) -> *mut List {
    // SAFETY: the caller's contract.
    list_block(List::filled_block(
        unsafe { stored(size, layout) },
        n as usize,
    ))
}

/// # Safety
/// `layout` is null or a literal's `Str` block.
unsafe fn stored(size: u64, layout: *const String) -> Stored {
    crate::os::per_thread! {
        /// By address: a literal's block lives for the whole run.
        static BY_LITERAL: RefCell<HashMap<usize, Stored>> = RefCell::default();
        /// The ones asked for last.
        static LAST: core::cell::Cell<[Option<(usize, Stored)>; 8]> = const { core::cell::Cell::new([None; 8]) };
    }
    if layout.is_null() {
        return Stored::images(size as usize / 8);
    }
    let mut last = LAST.get();
    let place = (layout as usize >> 4) % last.len();
    if let Some((at, of)) = last[place]
        && at == layout as usize
    {
        return of;
    }
    let of = BY_LITERAL.with_borrow_mut(|known| {
        *known
            .entry(layout as usize)
            // SAFETY: the caller's contract.
            .or_insert_with(|| Stored::new(0, unsafe { &*layout }))
    });
    last[place] = Some((layout as usize, of));
    LAST.set(last);
    of
}

/// Lays the elements of `l` out as `size` and `layout` say, in place: an owned list that becomes a
/// `deque` or a `heap`, which hold images, or a `heap` that becomes a list.
///
/// # Safety
/// `l` is a `List` block that nothing else borrows; `layout` as for [`yan_rt_list_new`], of an
/// element with the same slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_store_as(l: *mut List, size: u64, layout: *const String) {
    // The elements have another size from here on: as where a block is freed (`small`).
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    // SAFETY: the caller's contract.
    unsafe { (*l).store_as(stored(size, layout)) };
}

/// Whether `l` has room for `n` more elements, which it takes here if the heap has it (RFC 0249).
///
/// # Safety
/// `l` is a `List` block that nothing else borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_reserve(l: *mut List, n: i64) -> bool {
    // SAFETY: the caller's contract.
    unsafe { &mut *l }.try_reserve(size(n))
}

/// The slots of a new last element, valid until the list next grows.
///
/// # Safety
/// `l` is a `List` block that nothing else borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_push(l: *mut List) -> *mut u64 {
    // SAFETY: the caller supplies a live list; its slots may retain new blocks.
    unsafe { crate::pool::track_container(l as usize, crate::pool::Container::List) };
    // SAFETY: the caller's contract.
    unsafe { &mut *l }.push().cast()
}

/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_len(l: *const List) -> i64 {
    // SAFETY: the caller's contract.
    unsafe { &*l }.len() as i64
}

/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_data(l: *mut List) -> *mut u64 {
    // SAFETY: the caller supplies a live list; its slots may retain new blocks.
    unsafe { crate::pool::track_container(l as usize, crate::pool::Container::List) };
    // SAFETY: the caller's contract.
    unsafe { &mut *l }.data().cast()
}

/// The slots of element `i`; a `bounds` panic when there is none. Every list and view index in
/// native code comes here, except an element in range with no arm running, which Cranelift
/// inlines from the header and the element's width (`yan-cg-cranelift` `listat`, #3178 item 2,
/// #3345).
///
/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_list_at(l: *mut List, i: i64) -> *mut u64 {
    if crate::pool::arms_ran() {
        // SAFETY: the caller's contract.
        return unsafe { list_at_tracked(l, i) };
    }
    // SAFETY: the caller's contract.
    unsafe { list_at(l, i) }
}

/// `yan_rt_list_at` on a thread that may be running an arm. Kept apart so the common path makes
/// no call and saves no registers (#3262).
///
/// # Safety
/// `l` is a `List` block.
#[inline(never)]
unsafe fn list_at_tracked(l: *mut List, i: i64) -> *mut u64 {
    // SAFETY: the caller supplies a live list; its slots may retain new blocks.
    unsafe { crate::pool::track_container(l as usize, crate::pool::Container::List) };
    // SAFETY: the caller's contract.
    unsafe { list_at(l, i) }
}

/// # Safety
/// `l` is a `List` block.
#[inline(always)]
unsafe fn list_at(l: *mut List, i: i64) -> *mut u64 {
    // SAFETY: the caller's contract.
    let l = unsafe { &mut *l };
    // A negative `i` is a huge `u64`.
    if i as u64 >= l.len() as u64 {
        let (n, kind) = (l.len() as i64, "bounds");
        // SAFETY: a str is valid UTF-8.
        unsafe { yan_rt_panic_ops(kind.as_ptr(), kind.len() as u64, 64, 1, i, n) }
    }
    l.at(i as usize).cast()
}

/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_copy(l: *const List) -> *mut List {
    // SAFETY: the caller's contract.
    leak_list(unsafe { &*l }.clone())
}

/// The elements of a list `n` times over, none when `n` is not positive.
///
/// # Safety
/// `l` is a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_list_repeat(l: *const List, n: i64) -> *mut List {
    // SAFETY: the caller's contract.
    let l = unsafe { &*l };
    let n = usize::try_from(n.max(0)).unwrap_or_else(|_| panic("alloc"));
    leak_list(l.repeat(n).unwrap_or_else(|| panic("alloc")))
}

/// Reverse the elements of a list in place.
///
/// # Safety
/// `l` is a `List` block nothing else borrows.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_list_reverse(l: *mut List) {
    // SAFETY: the caller's contract.
    let l = unsafe { &mut *l };
    l.reverse();
}

/// End the program with `code` once stdout is flushed: `main` returned or failed (8.1). With
/// `YAN_REPORT_LIVE` set or under `yan run --report-live`, `live: N` goes to stderr first.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_exit(code: i64) -> ! {
    crate::os::flush();
    crate::actor::end_root();
    if crate::heap::reports_live_at_exit() {
        crate::os::eprintln!("live: {}", crate::heap::live_blocks());
    }
    crate::os::exit(code as i32)
}

/// `words` zeroed words: a closure's captures. A header word before them holds the count.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_alloc(words: u64) -> *mut u64 {
    yan_rt_closure_alloc(words, 0, 0)
}

/// Words before an environment's first capture: its copy thunk, its drop thunk and its count.
const ENV_HEAD: usize = 3;

/// Allocate an environment whose heap captures are destroyed by `drop` and copied by `copy`
/// (compiled thunks over the environment, 0 for none). Before the captures the block holds
/// `copy`, `drop` and `words`, so the word before the first capture is always the count.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_closure_alloc(words: u64, drop: u64, copy: u64) -> *mut u64 {
    let mut b = vec![0u64; words as usize + ENV_HEAD];
    b[0] = copy;
    b[1] = drop;
    b[2] = words;
    // SAFETY: the block has the header words.
    let p = unsafe { Box::leak(b.into_boxed_slice()).as_mut_ptr().add(ENV_HEAD) };
    crate::heap::block_taken(p as usize, release_env);
    p
}

/// A copy of the environment `p` that owns its own captures (RFC 0173 D4): the same thunks
/// and count, the words copied, then the copy thunk run on the new block so each owned capture
/// is replaced by its own copy. Null (a closure without captures) copies to null.
///
/// # Safety
/// `p` is null or a live block from [`yan_rt_closure_alloc`] or [`yan_rt_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_closure_copy(p: *const u64) -> *mut u64 {
    if p.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: both allocation entry points write the header before `p`; `words` words follow.
    unsafe {
        let (copy, drop, words) = (*p.sub(3), *p.sub(2), *p.sub(1));
        let q = yan_rt_closure_alloc(words, drop, copy);
        core::ptr::copy_nonoverlapping(p, q, words as usize);
        if copy != 0 {
            let copy: extern "C" fn(u64, u64, u64) = core::mem::transmute(copy as usize);
            copy(0, 0, q as u64);
        }
        q
    }
}

/// The body of a `once` closure takes its captures out of the environment `p` on entry (4.6):
/// its drop and copy thunks are cleared, so freeing it afterwards frees only the block. Null is
/// ignored.
///
/// # Safety
/// `p` is null or a live block from [`yan_rt_closure_alloc`] or [`yan_rt_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_env_take(p: *mut u64) {
    if p.is_null() {
        return;
    }
    // SAFETY: both allocation entry points write the copy and drop thunks before `p`.
    unsafe {
        *p.sub(3) = 0;
        *p.sub(2) = 0;
    }
}

/// Free a block from [`yan_rt_alloc`]; null (a closure without captures) is ignored.
///
/// # Safety
/// `p` is null or from `yan_rt_alloc`, and nothing uses it afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_free_env(p: *mut u64) {
    if p.is_null() {
        return;
    }
    crate::heap::block_freed(p as usize);
    // SAFETY: both allocation entry points set the header; a nonzero thunk destroys these slots.
    unsafe {
        let drop = *p.sub(2);
        if drop != 0 {
            let drop: extern "C" fn(u64, u64, u64) = core::mem::transmute(drop as usize);
            drop(0, 0, p as u64);
        }
        release_env(p as usize);
    }
}

/// Free the block at `p` from [`yan_rt_alloc`] without counting it.
///
/// # Safety
/// `p` is from `yan_rt_alloc` and nothing uses it afterwards.
unsafe fn release_env(p: usize) {
    // SAFETY: the header is `ENV_HEAD` words before.
    unsafe {
        let head = (p as *mut u64).sub(ENV_HEAD);
        let n = *head.add(ENV_HEAD - 1) as usize + ENV_HEAD;
        drop(Box::from_raw(core::ptr::slice_from_raw_parts_mut(head, n)));
    }
}

/// Slots into words at `out`, with `Str` and `List` blocks built for them.
///
/// # Safety
/// `out` has room for the slots.
pub(crate) unsafe fn store_slots(out: *mut u64, slots: Vec<crate::jsonslots::Slot>) {
    use crate::jsonslots::Slot;
    if !crate::jsonslots::unique_map_keys(&slots) {
        panic_with("value", "duplicate map key");
    }
    fn flat(slots: Vec<Slot>) -> Vec<u64> {
        slots
            .into_iter()
            .map(|s| match s {
                Slot::Word(w) => w,
                Slot::Str(s) => str_block(&s) as u64,
                Slot::List(of, xs) => leak_list(List::of(of, flat(xs))) as u64,
                Slot::Map {
                    schema,
                    kw,
                    vw,
                    entries,
                } => {
                    let m = crate::map::Map::new(&schema, kw, vw);
                    for (k, v) in entries {
                        if k.len() != kw || v.len() != vw {
                            panic_with("value", "decoded map entry has incompatible slot widths");
                        }
                        // SAFETY: `k` is `kw` slots of a key not yet in `m`, `v` `vw` slots.
                        unsafe {
                            let at = crate::map::yan_rt_map_push(m, flat(k).as_ptr());
                            for (i, w) in flat(v).into_iter().enumerate() {
                                at.add(i).write(w);
                            }
                        }
                    }
                    m as u64
                }
            })
            .collect()
    }
    for (i, w) in flat(slots).into_iter().enumerate() {
        // SAFETY: the caller's contract.
        unsafe { out.add(i).write(w) };
    }
}

/// Read a compiler-allocated codec buffer after checking its actual slot capacity.
///
/// # Safety
/// `ptr` is a live block from [`yan_rt_alloc`] holding initialized words for the returned borrow.
pub(crate) unsafe fn codec_input<'a>(ptr: *const u64, width: usize) -> &'a [u64] {
    // SAFETY: the allocation carries its original capacity immediately before the block.
    if unsafe { *ptr.sub(1) } != width as u64 {
        panic_with(
            "value",
            "codec schema width differs from its input allocation",
        );
    }
    // SAFETY: all width initialized words belong to the live block.
    unsafe { core::slice::from_raw_parts(ptr, width) }
}

/// Store a codec result only if its layout agrees with the caller's allocation.
///
/// # Safety
/// `out` points to the start of a live, writable block from [`yan_rt_alloc`].
unsafe fn store_codec_result(out: *mut u64, slots: Vec<crate::jsonslots::Slot>) {
    // SAFETY: `yan_rt_alloc` stores the capacity in the word before `out`.
    if unsafe { *out.sub(1) } != slots.len() as u64 {
        panic("value");
    }
    // SAFETY: the allocation has exactly enough room.
    unsafe { store_slots(out, slots) }
}

/// `std.json.parse`: the slots of the `Result` into `out`.
///
/// # Safety
/// `src` and `schema` are `Str` blocks; `out` is a writable block from [`yan_rt_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_json_parse(
    out: *mut u64,
    src: *const String,
    schema: *const String,
) {
    // SAFETY: the caller's contract.
    let (src, schema) = unsafe { (&**src, &**schema) };
    let plan = crate::jsonplan::Plan::of(schema);
    let Some(v) = crate::jsonplan::parse(src, plan) else {
        // SAFETY: as above.
        return unsafe { store_codec_result(out, crate::jsonslots::parse(src, schema)) };
    };
    // SAFETY: as above, so that `out` has the slots of the tag, the value and the error.
    unsafe {
        if *out.sub(1) != (1 + v.len() + crate::jsonslots::ERROR_WIDTH) as u64 {
            panic("value");
        }
        out.write(0);
        core::ptr::copy_nonoverlapping(v.as_ptr(), out.add(1), v.len());
        out.add(1 + v.len())
            .write_bytes(0, crate::jsonslots::ERROR_WIDTH);
    }
}

/// `std.json.dump`: the json text of the value in `v`.
///
/// # Safety
/// `v` holds the schema's root type; `schema` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_json_dump(
    v: *const u64,
    schema: *const String,
) -> *mut String {
    // SAFETY: the caller's contract.
    let schema = unsafe { &*schema };
    let plan = crate::jsonplan::Plan::of(schema);
    // SAFETY: as above.
    let w = unsafe { codec_input(v, plan.width()) };
    // SAFETY: as above.
    let text =
        unsafe { crate::jsonplan::dump(w, plan).or_else(|| crate::jsonslots::dump(w, schema)) };
    match text {
        Some(s) => leak(s),
        None => panic("value"),
    }
}

/// `std.json.parse_value` (`float` 0) or `std.json.parse_float`: the slots of the `Result`.
///
/// # Safety
/// `out` has room for the `Result`'s slots; `src` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_json_parse_value(
    out: *mut u64,
    src: *const String,
    max_depth: i64,
    float: i64,
) {
    let depth = size(max_depth);
    // SAFETY: the caller's contract.
    let src = unsafe { &*src };
    let slots = if float == 0 {
        crate::jsonslots::parse_value(src, depth)
    } else {
        crate::jsonslots::parse_float(src, depth)
    };
    // SAFETY: as above.
    unsafe { store_slots(out, slots) }
}

/// `std.json.dump_value`: `indent` counts when `has_indent` is 0, the tag of `Some`.
///
/// # Safety
/// `v` holds a `Value`'s slots.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_json_dump_value(
    v: *const u64,
    has_indent: i64,
    indent: i64,
) -> *mut String {
    let indent = (has_indent == 0).then(|| size(indent));
    // SAFETY: the caller's contract.
    let w = unsafe { core::slice::from_raw_parts(v, crate::jsonslots::VALUE_WIDTH) };
    // SAFETY: as above.
    match unsafe { crate::jsonslots::dump_value(w, indent) } {
        Ok(s) => str_block(&s),
        Err(crate::json::DumpError::NonFinite) => panic("value"),
        Err(crate::json::DumpError::Limit) => panic("alloc"),
    }
}

/// `std.json.position`: the line, or the column when `col` is not 0.
///
/// # Safety
/// `src` and `path` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_json_position(
    src: *const String,
    path: *const String,
    col: i64,
) -> i64 {
    // SAFETY: the caller's contract.
    let at = unsafe { crate::json::position(&*src, &*path) };
    (if col == 0 { at.0 } else { at.1 }) as i64
}

/// The text of a `JsonError`.
///
/// # Safety
/// `v` holds a `JsonError`'s slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_json_error_show(v: *const u64) -> *mut String {
    // SAFETY: the caller's contract.
    let w = unsafe { core::slice::from_raw_parts(v, 14) };
    // SAFETY: as above.
    str_block(&unsafe { crate::jsonslots::show_error(w) })
}

/// `std.cluster.wire`, `wire_reply` and `wire_start`: the value in `v` after the `Wire` round
/// trip (R402) into `out`; 0, or 1 when the codec rejects it. A rejected start argument has no
/// call to fail and panics `wire` (`start` != 0).
///
/// # Safety
/// `v` holds the schema's root type and `out` has room for it; `schema` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_wire_roundtrip(
    out: *mut u64,
    v: *const u64,
    schema: *const String,
    start: i64,
    capacity: u64,
) -> i64 {
    let capacity = capacity as usize;
    // SAFETY: the caller's contract.
    let sc = crate::wireslots::schemas(unsafe { &*schema });
    // SAFETY: as above.
    if crate::wireslots::root_width(&sc) != capacity {
        panic_with("wire", "Wire schema does not match the value layout");
    }
    // SAFETY: the caller passes capacity initialized slots.
    let w = unsafe { core::slice::from_raw_parts(v, capacity) };
    // SAFETY: as above.
    let (slots, why) = unsafe { crate::wireslots::roundtrip(&sc, w) };
    if slots.len() != capacity {
        panic_with("wire", "Wire result does not match the destination layout");
    }
    match why {
        None => {
            // SAFETY: as above.
            unsafe { store_slots(out, slots) };
            0
        }
        Some(why) if start != 0 => {
            panic_with("wire", &crate::panic_text::wire_start(format!("{why:?}")))
        }
        Some(_) => {
            // SAFETY: as above.
            unsafe { store_slots(out, slots) };
            1
        }
    }
}

/// `std.csv.parse`: the slots of the `Result` into `out`.
///
/// # Safety
/// `src`, `delim` and `schema` are `Str` blocks; `out` is a writable block from [`yan_rt_alloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_csv_parse(
    out: *mut u64,
    src: *const String,
    delim: *const String,
    schema: *const String,
) {
    // SAFETY: the caller's contract.
    unsafe { store_codec_result(out, crate::csvslots::parse(&*src, &*delim, &*schema)) }
}

/// `std.csv.dump`: the csv text of the rows in `rows`.
///
/// # Safety
/// `rows` is a `List` of the schema's row type; `delim` and `schema` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_csv_dump(
    rows: *const List,
    delim: *const String,
    schema: *const String,
) -> *mut String {
    // SAFETY: the caller's contract.
    let rows = unsafe { &*rows };
    // SAFETY: schema is the live Str passed by lowering.
    if rows.words() != crate::csvslots::row_width(unsafe { &*schema }) {
        panic_with("value", "CSV schema width differs from the row allocation");
    }
    // SAFETY: the rows' `Str` slots are live blocks.
    let text = |w: u64| unsafe { &*(w as *const String) }.clone();
    match crate::csvslots::dump(
        &rows.slots(),
        unsafe { &*delim },
        unsafe { &*schema },
        &text,
    ) {
        Some(s) => str_block(&s),
        None => panic("value"),
    }
}

/// The text of a `CsvError`.
///
/// # Safety
/// `v` holds a `CsvError`'s slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_csv_error_show(v: *const u64) -> *mut String {
    // SAFETY: the caller's contract.
    let w = unsafe { core::slice::from_raw_parts(v, crate::csvslots::ERROR_WIDTH) };
    // SAFETY: as above.
    str_block(&unsafe { crate::csvslots::show_error(w) })
}

#[cfg(test)]
mod panic_ops_tests {
    use super::*;

    #[test]
    fn fields_decode_by_tag() {
        let name = Box::into_raw(Box::new("n".to_owned()));
        let rec = [name as u64, 0, (-3i64) as u64, name as u64, 3, 1];
        // SAFETY: two triples whose names are live `Str` blocks.
        let f = unsafe { decode_fields(2, rec.as_ptr()) };
        assert_eq!(f[0], ("n", PanicOperand::Int(-3)));
        assert_eq!(f[1], ("n", PanicOperand::Bool(true)));
        assert_eq!(unhex(&"0a".repeat(32)), [10; 32]);
    }

    #[test]
    fn ops_fields_match_the_interpreter() {
        let f = ops_fields("overflow", 8, 0, 200, 100);
        assert_eq!(f[0], ("type", PanicOperand::Type("u8".into())));
        assert_eq!(f[1], ("left", PanicOperand::Int(200)));
        let f = ops_fields("bounds", 64, 1, 5, 3);
        assert_eq!(f[0], ("index", PanicOperand::Int(5)));
        assert_eq!(f[1], ("length", PanicOperand::Int(3)));
        let f = ops_fields("div_zero", 64, 0, -1, 0);
        assert_eq!(f[0], ("dividend", PanicOperand::Int(u64::MAX.into())));
        assert_eq!(f[1], ("divisor", PanicOperand::Int(0)));
    }

    #[test]
    fn key_fields_carry_hash_and_type() {
        let mut e = crate::keyhash::Enc::new();
        e.int(7);
        let f = key_fields(e.hash(), "i64");
        assert_eq!(f[0], ("key_hash", PanicOperand::Int(i128::from(e.hash()))));
        assert_eq!(f[1], ("key_type", PanicOperand::Type("i64".into())));
        // The hash is unsigned: its top bit set stays a positive integer.
        assert_eq!(
            key_fields(u64::MAX, "i64")[0].1,
            PanicOperand::Int(u64::MAX.into())
        );
    }
}

/// The running `cost` counters of native code (R610, R925): the count of each resource (0 steps,
/// 1 allocations), and a stack of (resource, deadline, bound, clause), outermost first.
struct Costs {
    counts: [u64; 2],
    stack: Vec<(usize, u64, i64, i64)>,
    next: [u64; 2],
}

crate::os::per_thread! {
    static COSTS: core::cell::RefCell<Costs> = const {
        core::cell::RefCell::new(Costs {
            counts: [0; 2],
            stack: Vec::new(),
            next: [u64::MAX; 2],
        })
    };
}

const RESOURCES: [&str; 2] = ["steps", "alloc"];

fn cost_panic(resource: usize, bound: i64, clause: i64) -> ! {
    *PANIC_FIELDS.lock().expect("not poisoned") = vec![
        ("clause", PanicOperand::Int(clause.into())),
        (RESOURCES[resource], PanicOperand::Int(bound.into())),
    ];
    let what = format!(
        "a function exceeded its `cost {} <= {bound}`",
        RESOURCES[resource]
    );
    crate::abort::end("contract", &what, 101)
}

/// Every counter ends: the program is over, and what its `abort` handler does counts for none.
pub(crate) fn end_costs() {
    COSTS.with_borrow_mut(|c| {
        c.stack.clear();
        c.next = [u64::MAX; 2];
    });
}

/// Start a `cost <resource> <= bound` counter for the calling frame; the token ends it.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cost_begin(resource: u64, bound: i64, clause: i64) -> u64 {
    let r = resource as usize;
    if bound < 0 {
        cost_panic(r, bound, clause);
    }
    COSTS.with_borrow_mut(|c| {
        let token = c.stack.len() as u64;
        let deadline = c.counts[r].saturating_add(bound as u64);
        c.stack.push((r, deadline, bound, clause));
        c.next[r] = c.next[r].min(deadline);
        token
    })
}

/// End the counters started since `token` was returned: the frame is leaving.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cost_end(token: u64) {
    COSTS.with_borrow_mut(|c| {
        c.stack.truncate(token as usize);
        for r in 0..2 {
            c.next[r] = c
                .stack
                .iter()
                .filter(|e| e.0 == r)
                .map(|e| e.1)
                .min()
                .unwrap_or(u64::MAX);
        }
    });
}

/// Count `n` of `resource`; past the tightest bound on it, a `contract` panic.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cost_count(resource: u64, n: u64) {
    let r = resource as usize;
    let hit = COSTS.with_borrow_mut(|c| {
        c.counts[r] += n;
        (c.counts[r] > c.next[r]).then(|| {
            let e = c
                .stack
                .iter()
                .filter(|e| e.0 == r)
                .min_by_key(|e| e.1)
                .expect("a counter");
            (e.2, e.3)
        })
    });
    if let Some((bound, clause)) = hit {
        cost_panic(r, bound, clause);
    }
}

/// `seeded(seed, algorithm)`: algorithm tag 0 is `ChaCha8`, 1 is `Pcg64Dxsm`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_rand_seeded(seed: i64, algorithm: i64) -> i64 {
    crate::rand::seeded(seed as u64, algorithm == 1)
}

/// `seeded(seed, algorithm, at)` (R823): the `value` panic for an `at` that is negative or not a
/// multiple of 8.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_seeded_at(seed: i64, algorithm: i64, at: i64) -> i64 {
    crate::rand::seeded_at(seed as u64, algorithm == 1, at).unwrap_or_else(|| panic("value"))
}

/// `rand.state()` under `h` (R823): the `RandState` bytes of a `seeded` handler, or null for
/// `None`.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_state(h: i64) -> *mut Vec<u8> {
    rand_result(crate::rand::state_of(h)).map_or(core::ptr::null_mut(), leak)
}

/// `seeded(state)` (R823): the `value` panic for bytes that are not a `RandState`.
///
/// # Safety
/// `b` is a `bytes` block.
#[unsafe(no_mangle)]
pub unsafe extern "C-unwind" fn yan_rt_rand_restore(b: *const Vec<u8>) -> i64 {
    // SAFETY: the caller's contract.
    crate::rand::restored(unsafe { &*b }).unwrap_or_else(|| panic("value"))
}

fn rand_result<T>(r: Result<T, crate::rand::InvalidHandler>) -> T {
    r.unwrap_or_else(|e| panic_with("value", &e.to_string()))
}

/// `rand.split(k)` under `h`: a split of its own, which takes the next split counter (R685).
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_split(h: i64, k: i64) -> i64 {
    rand_result(crate::rand::split_op(h, k as u64))
}

/// The split counter a `par` under `h` takes before its branches start; it advances (R685).
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_take(h: i64) -> i64 {
    rand_result(crate::rand::take_split(h)) as i64
}

/// The handler for branch `k` of the `par` under `h` that took split counter `c` (R685).
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_branch(h: i64, c: i64, k: i64) -> i64 {
    rand_result(crate::rand::branch(h, c as u64, k as u64))
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_next(h: i64) -> i64 {
    rand_result(crate::rand::next(h)) as i64
}

/// `next_u64` as a hooked operation (R305): recorded live, or the recorded draw under `replay`.
/// A divergence is read with `yan_rt_replay_div(4)`; the draw is then 0.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_next_op(h: i64) -> i64 {
    use crate::replay::{Run, Slot, begin, binding, end, uint_of};
    match begin(h, "rand", "next_u64", &[]) {
        Run::Live(digest) => {
            let x = rand_result(crate::rand::next(h)) as i64;
            // The OS generator is `live`, as every other operation and the interpreter name it.
            end(
                h,
                digest,
                "rand",
                "next_u64",
                binding(h, "rand"),
                Slot::Uint(x as u64),
            );
            x
        }
        Run::Replayed(true, v) => uint_of(&v).unwrap_or_else(|| {
            crate::actor::unsupported("replay of a `next_u64` that is not an int")
        }),
        Run::Replayed(false, _) => crate::actor::unsupported("replay of a failing `next_u64`"),
        Run::Diverged => 0,
    }
}

#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_f64(h: i64) -> f64 {
    crate::rand::f64_from(rand_result(crate::rand::next(h)))
}

/// Uniform in `[0, n)`, `n > 0`.
#[unsafe(no_mangle)]
pub extern "C-unwind" fn yan_rt_rand_below(h: i64, n: i64) -> i64 {
    rand_result(crate::rand::below_from(h, n as u64)) as i64
}

/// `prop_choice(kind, bound)`: the choice primitive of the derived property-test generators
/// (#4092), and how the entry of a test program asks for its test ([`crate::testhost::TEST`]).
#[cfg(feature = "hosted")]
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_prop_choice(kind: u64, bound: u64) -> u64 {
    crate::testhost::choice(kind, bound)
}

/// `target(score)` of a property test case (#4092).
#[cfg(feature = "hosted")]
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_prop_target(score: f64) {
    crate::testhost::target(score);
}

/// `assume(holds)` of a property test case (#4092).
#[cfg(feature = "hosted")]
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_prop_assume(holds: u8) {
    crate::testhost::assume(holds != 0);
}
