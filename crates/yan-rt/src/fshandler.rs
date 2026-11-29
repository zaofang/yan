//! `fs` handlers for native code: handler 0 is the real file system; `fake_fs` registers a file
//! map and returns its index (R686).

use crate::abi::{List, entries_list, set_fs_reason, str_block};

use crate::map::Map;
use std::cell::RefCell;
use std::collections::HashMap;

enum Fs {
    Fake(HashMap<String, String>),
    Only { inner: u64, read: Vec<String> },
    Sub { inner: u64, dir: String },
}

thread_local! {
    static HANDLERS: RefCell<Vec<Fs>> = const { RefCell::new(Vec::new()) };
    static FAILED_AT: RefCell<String> = const { RefCell::new(String::new()) };
}

/// The path the last failed operation on this thread reached: after `fs.sub` and `fs.only`
/// resolve it, the resolved one, as the interpreter reports it.
pub fn failed_at() -> String {
    FAILED_AT.with(|p| p.borrow().clone())
}

/// `() -> Str`: [`failed_at`].
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fs_failed_at() -> *mut String {
    str_block(&failed_at())
}

fn register(f: Fs) -> u64 {
    HANDLERS.with(|h| {
        let mut h = h.borrow_mut();
        h.push(f);
        h.len() as u64
    })
}

/// A new `fake_fs` handler over `files`.
pub fn fake(files: HashMap<String, String>) -> u64 {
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

/// `fake_fs(files)`: the handler of a `dict[str, str]`, which the caller still owns.
///
/// # Safety
/// `files` is a `dict[str, str]` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_fake(files: *const Map) -> u64 {
    // SAFETY: the caller's contract.
    let slots = unsafe { &*files }.slots();
    let map = slots
        .chunks(2)
        // SAFETY: keys and values are `Str` blocks.
        .map(|e| unsafe {
            (
                (*(e[0] as *const String)).clone(),
                (*(e[1] as *const String)).clone(),
            )
        })
        .collect();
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
        .data
        .iter()
        // SAFETY: elements are `Str` blocks.
        .map(|&w| unsafe { &*(w as *const String) }.clone())
        .collect()
}

/// The components of `path` with `.` and empty ones dropped and `..` popped, or `None` when
/// `..` climbs above the start.
fn lexical(path: &str) -> Option<Vec<&str>> {
    let mut out = Vec::new();
    for c in path.split('/') {
        match c {
            "" | "." => {}
            ".." => {
                out.pop()?;
            }
            c => out.push(c),
        }
    }
    Some(out)
}

#[derive(Clone, Copy)]
enum Op {
    Read,
    List,
}

enum Done {
    Text(String),
    Names(Vec<String>),
}

/// `fs.read` through handler `h`.
pub fn read(h: u64, path: &str) -> Result<String, String> {
    match op(h, path, None, Op::Read).map_err(failed)? {
        Done::Text(t) => Ok(t),
        Done::Names(_) => unreachable!("a read yields text"),
    }
}

/// `fs.list_dir` through handler `h`: the unsorted entry names.
pub fn list(h: u64, path: &str) -> Result<Vec<String>, String> {
    match op(h, path, None, Op::List).map_err(failed)? {
        Done::Names(n) => Ok(n),
        Done::Text(_) => unreachable!("a listing yields names"),
    }
}

fn failed((path, reason): (String, String)) -> String {
    FAILED_AT.with(|p| *p.borrow_mut() = path);
    reason
}

/// A failure is the path it happened at and its reason.
type Fail = (String, String);

/// `trusted` is how many leading components of `path` are the outermost grant root: a host
/// operation under a grant opens everything after them without following symlinks (R674).
fn op(h: u64, path: &str, trusted: Option<usize>, op_: Op) -> Result<Done, Fail> {
    let denied = || (path.to_owned(), "not granted".to_owned());
    let at = |r: String| (path.to_owned(), r);
    if h == 0 {
        return match trusted {
            None => match op_ {
                Op::Read => crate::abi::fs_read(path).map(Done::Text),
                Op::List => crate::abi::fs_list_dir(path).map(Done::Names),
            }
            .map_err(at),
            Some(trusted) => {
                let comps: Vec<&str> = path
                    .split('/')
                    .filter(|c| !matches!(*c, "" | "."))
                    .collect();
                let base = if path.starts_with('/') { "/" } else { "." };
                match op_ {
                    Op::Read => {
                        crate::beneath::read_confined(base, &comps, trusted).map(Done::Text)
                    }
                    Op::List => {
                        crate::beneath::list_confined(base, &comps, trusted).map(Done::Names)
                    }
                }
                .map_err(at)
            }
        };
    }
    enum Step {
        Done(Result<Done, Fail>),
        Down(u64, String, usize),
    }
    let step = HANDLERS.with(|hs| match &hs.borrow()[h as usize - 1] {
        Fs::Fake(files) => Step::Done(
            match op_ {
                Op::Read => fake_read(files, path).map(Done::Text),
                Op::List => fake_list(files.keys().map(String::as_str), path).map(Done::Names),
            }
            .map_err(at),
        ),
        Fs::Sub { inner, dir } => {
            let rel = lexical(path).filter(|_| !path.starts_with('/'));
            match rel {
                None => Step::Done(Err(denied())),
                Some(rel) => {
                    let root = lexical(dir).unwrap_or_else(|| {
                        dir.split('/').filter(|c| !matches!(*c, "" | ".")).collect()
                    });
                    let lead = if dir.starts_with('/') { "/" } else { "" };
                    let joined = format!("{lead}{}", [&root[..], &rel[..]].concat().join("/"));
                    Step::Down(*inner, joined, root.len())
                }
            }
        }
        Fs::Only { inner, read } => {
            let abs = path.starts_with('/');
            let root = lexical(path).and_then(|p| {
                let root = read.iter().find_map(|g| {
                    (g.starts_with('/') == abs)
                        .then(|| lexical(g))
                        .flatten()
                        .filter(|g| p.starts_with(g))
                })?;
                Some((root.len(), p))
            });
            match root {
                None => Step::Done(Err(denied())),
                Some((n, p)) => {
                    let resolved = format!("{}{}", if abs { "/" } else { "" }, p.join("/"));
                    Step::Down(*inner, resolved, n)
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
    match read(h, unsafe { &*path }) {
        Ok(text) => str_block(&text),
        Err(reason) => {
            set_fs_reason(reason);
            std::ptr::null_mut()
        }
    }
}

/// `fs.read` on a fake file system.
pub fn fake_read(files: &HashMap<String, String>, path: &str) -> Result<String, String> {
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

/// `fs.list_dir` on a fake file system, whose directories are the prefixes of its file names: the
/// first component after `dir` of every file beneath it.
pub fn fake_list<'a>(
    files: impl Iterator<Item = &'a str>,
    dir: &str,
) -> Result<Vec<String>, String> {
    let prefix = format!("{}/", dir.strip_suffix('/').unwrap_or(dir));
    let (mut names, mut is_file) = (Vec::new(), false);
    for f in files {
        is_file |= f == dir;
        if let Some(rest) = f.strip_prefix(&prefix) {
            let name = rest.split('/').next().unwrap_or(rest);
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
