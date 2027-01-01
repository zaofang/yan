//! `fs` handlers for native code: handler 0 is the real file system; `fake_fs` registers a file
//! map and returns its index (R686).

use crate::abi::{List, dir_entry_list, entries_list, set_fs_reason, str_block};

use crate::map::Map;
use std::cell::RefCell;
use std::collections::HashMap;

enum Fs {
    /// File contents by name, each name a platform string's bytes.
    Fake(HashMap<Vec<u8>, String>),
    Only {
        inner: u64,
        read: Vec<String>,
    },
    Sub {
        inner: u64,
        dir: String,
    },
}

thread_local! {
    static HANDLERS: RefCell<Vec<Fs>> = const { RefCell::new(Vec::new()) };
    static FAILED_AT: RefCell<String> = const { RefCell::new(String::new()) };
}

/// The path the last failed operation on this thread reached: after `fs.sub` and `fs.only`
/// resolve it, the resolved one, as the interpreter reports it. A platform string that is not
/// UTF-8 reads with U+FFFD in place of each bad sequence.
pub fn failed_at() -> String {
    FAILED_AT.with(|p| p.borrow().clone())
}

/// `() -> Str`: [`failed_at`].
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fs_failed_at() -> *mut String {
    str_block(&failed_at())
}

/// Set in the word of a handler that is no entry of the table but the address of one that its maker owns.
const OWNED: u64 = 1 << 63;

/// An `fs.only(read=...)` over the host's `fs` that lives as long as this does, on every thread: what a
/// `yan_world` grants (`crate::world`).
pub struct Granted(Box<Fs>);

impl Granted {
    pub fn new(read: Vec<String>) -> Granted {
        Granted(Box::new(Fs::Only { inner: 0, read }))
    }

    /// The handler, for as long as `self` is not dropped.
    pub fn handler(&self) -> u64 {
        core::ptr::from_ref(&*self.0).expose_provenance() as u64 | OWNED
    }
}

/// Calls `f` with handler `h`, which is not the host's.
fn with<T>(h: u64, f: impl FnOnce(&Fs) -> T) -> T {
    if h & OWNED != 0 {
        // SAFETY: the word is of a `Granted`, which C frees only when no call uses it.
        return f(unsafe { &*core::ptr::with_exposed_provenance::<Fs>((h & !OWNED) as usize) });
    }
    HANDLERS.with(|hs| f(&hs.borrow()[h as usize - 1]))
}

fn register(f: Fs) -> u64 {
    HANDLERS.with(|h| {
        let mut h = h.borrow_mut();
        h.push(f);
        h.len() as u64
    })
}

/// A new `fake_fs` handler over `files`, by name as platform bytes.
pub fn fake(files: HashMap<Vec<u8>, String>) -> u64 {
    register(Fs::Fake(files))
}

/// `fs.only(read=...)` over handler `h`; writes have no operation yet.
pub fn only(h: u64, read: Vec<String>) -> u64 {
    register(Fs::Only { inner: h, read })
}

/// `fs.sub(dir)` over handler `h`.
pub fn sub(h: u64, dir: String) -> u64 {
    register(Fs::Sub { inner: h, dir })
}

/// The handler `fs.only` or `fs.sub` derived handler `h` from, if it was.
pub fn parent(h: u64) -> Option<u64> {
    if h == 0 {
        return None;
    }
    with(h, |f| match f {
        Fs::Only { inner, .. } | Fs::Sub { inner, .. } => Some(*inner),
        Fs::Fake(_) => None,
    })
}

/// `fake_fs(files, os_files)`: the handler of a `dict[str, str]` and a `dict[OsStr, str]`, which
/// the caller still owns. A name in both holds its `os_files` content.
///
/// # Safety
/// `files` is a `dict[str, str]` block and `os_files` a `dict[OsStr, str]` block (an `OsStr` is
/// its `bytes` block).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_fake(files: *const Map, os_files: *const Map) -> u64 {
    // SAFETY: the caller's contract.
    let (files, os_files) = unsafe { ((*files).slots(), (*os_files).slots()) };
    let mut map = HashMap::new();
    for e in files.chunks(2) {
        // SAFETY: keys and values are `Str` blocks.
        let (k, v) = unsafe { (&*(e[0] as *const String), &*(e[1] as *const String)) };
        map.insert(k.as_bytes().to_vec(), v.clone());
    }
    for e in os_files.chunks(2) {
        // SAFETY: keys are `bytes` blocks and values `Str` blocks.
        let (k, v) = unsafe { (&*(e[0] as *const Vec<u8>), &*(e[1] as *const String)) };
        map.insert(k.clone(), v.clone());
    }
    fake(map)
}

/// `fs.only(read, write)` over handler `h`; both lists stay with the caller.
///
/// # Safety
/// `read` is a `list[str]` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_only(h: u64, read: *const List) -> u64 {
    only(h, strs(read))
}

/// `fs.sub(dir)` over handler `h`.
///
/// # Safety
/// `dir` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_sub(h: u64, dir: *const String) -> u64 {
    // SAFETY: the caller's contract.
    sub(h, unsafe { &*dir }.clone())
}

fn strs(l: *const List) -> Vec<String> {
    // SAFETY: the callers pass a `list[str]` block.
    unsafe { &*l }
        .slots()
        .iter()
        // SAFETY: elements are `Str` blocks.
        .map(|&w| unsafe { &*(w as *const String) }.clone())
        .collect()
}

/// The components of `path` with `.` and empty ones dropped and `..` popped, or `None` when
/// `..` climbs above the start. `/` is the separator of every platform string (R588).
pub fn lexical(path: &[u8]) -> Option<Vec<&[u8]>> {
    let mut out = Vec::new();
    for c in path.split(|b| *b == b'/') {
        match c {
            b"" | b"." => {}
            b".." => {
                out.pop()?;
            }
            c => out.push(c),
        }
    }
    Some(out)
}

/// The components of a path that `lexical` cannot resolve, as written but for `.` and empty ones.
fn written(path: &[u8]) -> Vec<&[u8]> {
    path.split(|b| *b == b'/')
        .filter(|c| !matches!(*c, b"" | b"."))
        .collect()
}

#[derive(Clone, Copy)]
enum Op {
    Read,
    /// `list_dir`: entry names as text, failing `NotUnicode` on one that is not UTF-8 (R591).
    List,
    /// `read_dir`: entry names as platform bytes.
    Names,
}

enum Done {
    Text(String),
    Names(Vec<Vec<u8>>),
    Strs(Vec<String>),
}

/// `fs.read` through handler `h`.
pub fn read(h: u64, path: &str) -> Result<String, String> {
    read_os(h, path.as_bytes())
}

/// `fs.read_os` through handler `h`: the file at the platform string `path`.
pub fn read_os(h: u64, path: &[u8]) -> Result<String, String> {
    match op(h, path, None, Op::Read).map_err(failed)? {
        Done::Text(t) => Ok(t),
        _ => unreachable!("a read yields text"),
    }
}

/// `fs.list_dir` through handler `h`: the unsorted entry names.
pub fn list(h: u64, path: &str) -> Result<Vec<String>, String> {
    match op(h, path.as_bytes(), None, Op::List).map_err(failed)? {
        Done::Strs(n) => Ok(n),
        _ => unreachable!("a listing yields names"),
    }
}

/// `fs.read_dir` through handler `h`: the unsorted entry names as platform bytes.
pub fn names(h: u64, path: &str) -> Result<Vec<Vec<u8>>, String> {
    match op(h, path.as_bytes(), None, Op::Names).map_err(failed)? {
        Done::Names(n) => Ok(n),
        _ => unreachable!("a listing yields names"),
    }
}

fn failed((path, reason): (Vec<u8>, String)) -> String {
    FAILED_AT.with(|p| *p.borrow_mut() = String::from_utf8_lossy(&path).into_owned());
    reason
}

/// A failure is the path it happened at and its reason.
type Fail = (Vec<u8>, String);

/// The outcome of operation `op_` once the host or a fake listed `names`.
fn listed(op_: Op, names: Vec<Vec<u8>>) -> Result<Done, String> {
    match op_ {
        Op::List => crate::abi::utf8_names(names).map(Done::Strs),
        _ => Ok(Done::Names(names)),
    }
}

/// `trusted` is how many leading components of `path` are the outermost grant root: a host
/// operation under a grant opens everything after them without following symlinks (R674).
fn op(h: u64, path: &[u8], trusted: Option<usize>, op_: Op) -> Result<Done, Fail> {
    let denied = || (path.to_owned(), "not granted".to_owned());
    let at = |r: String| (path.to_owned(), r);
    if h == 0 {
        return match trusted {
            None => match op_ {
                Op::Read => crate::abi::fs_read_os(path).map(Done::Text),
                Op::List | Op::Names => crate::abi::fs_names(path).and_then(|n| listed(op_, n)),
            }
            .map_err(at),
            Some(trusted) => {
                let comps = written(path);
                let base = if path.starts_with(b"/") { "/" } else { "." };
                match op_ {
                    Op::Read => {
                        crate::beneath::read_confined(base, &comps, trusted).map(Done::Text)
                    }
                    Op::List | Op::Names => crate::beneath::list_confined(base, &comps, trusted)
                        .and_then(|n| listed(op_, n)),
                }
                .map_err(at)
            }
        };
    }
    enum Step {
        Done(Result<Done, Fail>),
        Down(u64, Vec<u8>, usize),
    }
    let step = with(h, |f| match f {
        Fs::Fake(files) => Step::Done(
            match op_ {
                Op::Read => fake_read(files, path).map(Done::Text),
                Op::List | Op::Names => {
                    fake_list(files.keys().map(Vec::as_slice), path).and_then(|n| listed(op_, n))
                }
            }
            .map_err(at),
        ),
        Fs::Sub { inner, dir } => {
            let rel = lexical(path).filter(|_| !path.starts_with(b"/"));
            match rel {
                None => Step::Done(Err(denied())),
                Some(rel) => {
                    let dir = dir.as_bytes();
                    let root = lexical(dir).unwrap_or_else(|| written(dir));
                    let lead: &[u8] = if dir.starts_with(b"/") { b"/" } else { b"" };
                    let joined = [lead, &[&root[..], &rel[..]].concat().join(&b'/')].concat();
                    Step::Down(
                        *inner,
                        joined,
                        crate::beneath::grant_prefix(trusted, root.len(), root.len()),
                    )
                }
            }
        }
        Fs::Only { inner, read } => {
            let abs = path.starts_with(b"/");
            let root = lexical(path).and_then(|p| {
                let root = read.iter().find_map(|g| {
                    (g.starts_with('/') == abs)
                        .then(|| lexical(g.as_bytes()))
                        .flatten()
                        .filter(|g| p.starts_with(g))
                })?;
                Some((root.len(), p))
            });
            match root {
                None => Step::Done(Err(denied())),
                Some((n, p)) => {
                    let lead: &[u8] = if abs { b"/" } else { b"" };
                    let resolved = [lead, &p.join(&b'/')].concat();
                    Step::Down(
                        *inner,
                        resolved,
                        crate::beneath::grant_prefix(trusted, 0, n),
                    )
                }
            }
        }
    });
    match step {
        Step::Done(r) => r,
        Step::Down(inner, path, n) => op(inner, &path, Some(n), op_),
    }
}

/// `fs.read` through handler `h`: a null pointer on failure, with the reason recorded.
///
/// # Safety
/// `path` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_read_with(h: u64, path: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    text_or_null(read(h, unsafe { &*path }))
}

/// `fs.read_os` through handler `h`: a null pointer on failure, with the reason recorded.
///
/// # Safety
/// `path` is a `bytes` block, the `OsStr`'s.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_read_os_with(h: u64, path: *const Vec<u8>) -> *mut String {
    // SAFETY: the caller's contract.
    text_or_null(read_os(h, unsafe { &*path }))
}

fn text_or_null(r: Result<String, String>) -> *mut String {
    match r {
        Ok(text) => str_block(&text),
        Err(reason) => {
            set_fs_reason(reason);
            std::ptr::null_mut()
        }
    }
}

/// `fs.read` on a fake file system.
pub fn fake_read(files: &HashMap<Vec<u8>, String>, path: &[u8]) -> Result<String, String> {
    files
        .get(path)
        .cloned()
        .ok_or_else(|| "not found".to_owned())
}

/// `fs.list_dir` through handler `h`: a null pointer on failure, with the reason recorded.
///
/// # Safety
/// `path` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_list_dir_with(h: u64, path: *const String) -> *mut List {
    // SAFETY: the caller's contract.
    let path = unsafe { &*path };
    entries_list(path, list(h, path))
}

/// `fs.read_dir` through handler `h`: a `list[DirEntry]` block, or a null pointer on failure
/// with the reason recorded.
///
/// # Safety
/// `path` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_read_dir_with(h: u64, path: *const String) -> *mut List {
    // SAFETY: the caller's contract.
    let path = unsafe { &*path };
    dir_entry_list(path.as_bytes(), names(h, path))
}

/// `fs.list_dir` on a fake file system, whose directories are the prefixes of its file names: the
/// first component after `dir` of every file beneath it.
pub fn fake_list<'a>(
    files: impl Iterator<Item = &'a [u8]>,
    dir: &[u8],
) -> Result<Vec<Vec<u8>>, String> {
    let prefix = [dir.strip_suffix(b"/").unwrap_or(dir), b"/"].concat();
    let (mut names, mut is_file): (Vec<Vec<u8>>, bool) = (Vec::new(), false);
    for f in files {
        is_file |= f == dir;
        if let Some(rest) = f.strip_prefix(prefix.as_slice()) {
            let name = rest.split(|b| *b == b'/').next().unwrap_or(rest);
            if !names.iter().any(|n| n == name) {
                names.push(name.to_owned());
            }
        }
    }
    match (names.is_empty(), is_file) {
        (false, _) => Ok(names),
        (true, true) => Err("not a directory".to_owned()),
        (true, false) => Err("not found".to_owned()),
    }
}

#[cfg(all(test, unix))]
mod nested_tests {
    use super::*;

    #[test]
    fn nested_only_preserves_both_roots() {
        let root = std::env::temp_dir().join(format!("yan-nested-fs-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let link = root.join("link");
        std::os::unix::fs::symlink(".", &link).unwrap();

        let inner = only(0, vec![link.to_str().unwrap().into()]);
        let outer = only(inner, vec![root.to_str().unwrap().into()]);
        assert_eq!(
            names(outer, link.to_str().unwrap()),
            Err("not granted".into())
        );
        std::fs::remove_dir_all(root).unwrap();
    }
}
