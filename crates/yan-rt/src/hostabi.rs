//! What native code asks of the host for `io` input and `fs`, and the interpreter with it.

use crate::abi::{List, entries_list, set_fs_reason};

/// `std.io.read_line`: the next stdin line without its terminator, or null at end of input. A read
/// error stops the program as the interpreter and the machine do (#2522).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_read_line() -> *mut String {
    match read_line() {
        Ok(l) => l.map_or(std::ptr::null_mut(), crate::abi::leak),
        Err(e) => crate::actor::unsupported(&stdin_reason(&e)),
    }
}

/// The next stdin line without its terminator, `None` at end of input, or the read error (stdin that
/// is not UTF-8, for one).
pub fn read_line() -> std::io::Result<Option<String>> {
    read_line_from(&mut std::io::stdin().lock())
}

/// [`read_line`] from `r`, which stands for stdin.
pub fn read_line_from(r: &mut dyn std::io::BufRead) -> std::io::Result<Option<String>> {
    let mut line = String::new();
    if r.read_line(&mut line)? == 0 {
        return Ok(None);
    }
    let line = line.strip_suffix('\n').unwrap_or(&line);
    Ok(Some(line.strip_suffix('\r').unwrap_or(line).to_string()))
}

/// What every backend reports when stdin cannot be read: `stdin: <error>` (#2522).
pub fn stdin_reason(e: &std::io::Error) -> String {
    format!("stdin: {e}")
}

/// `std.io.read_all`: the rest of stdin. A read error stops the program as the interpreter and the
/// machine do (#2522).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_read_all() -> *mut String {
    match read_all() {
        Ok(s) => crate::abi::leak(s),
        Err(e) => crate::actor::unsupported(&stdin_reason(&e)),
    }
}

/// The rest of stdin, or the read error (stdin that is not UTF-8, for one).
pub fn read_all() -> std::io::Result<String> {
    let mut s = String::new();
    // Room for all of it, where stdin is a file, so that the text doesn't move as it grows. Without the room it grows.
    let _ = crate::bound::may_fail(|| s.try_reserve(stdin_left()));
    let mut r = std::io::stdin().lock();
    std::io::Read::read_to_string(&mut r, &mut s)?;
    Ok(s)
}

/// The bytes left in stdin where it is a file, or 0.
#[cfg(unix)]
fn stdin_left() -> usize {
    use std::io::Seek;
    use std::os::fd::{AsFd, AsRawFd, FromRawFd};
    let fd = std::io::stdin().as_fd().as_raw_fd();
    // SAFETY: the descriptor stays open and is not closed here.
    let mut f = std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(fd) });
    let (Ok(m), Ok(at)) = (f.metadata(), f.stream_position()) else {
        return 0;
    };
    let left = if m.is_file() {
        m.len().saturating_sub(at)
    } else {
        0
    };
    usize::try_from(left).unwrap_or(0)
}

#[cfg(not(unix))]
fn stdin_left() -> usize {
    0
}

/// [`read_all`] from `r`, which stands for stdin.
pub fn read_all_from(r: &mut dyn std::io::Read) -> std::io::Result<String> {
    let mut s = String::new();
    r.read_to_string(&mut s)?;
    Ok(s)
}

/// `std.fs.read` on the host: the file's text, or null with the reason kept for [`yan_rt_fs_reason`].
///
/// # Safety
/// `path` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_read(path: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    match fs_read(unsafe { &*path }) {
        Ok(s) => crate::abi::leak(s),
        Err(reason) => {
            set_fs_reason(reason);
            std::ptr::null_mut()
        }
    }
}

/// The text of the real file at `path`, or the reason it could not be read.
pub fn fs_read(path: &str) -> Result<String, String> {
    fs_read_os(path.as_bytes())
}

/// The text of the real file whose path is the platform string `path` (an `OsStr`'s bytes).
pub fn fs_read_os(path: &[u8]) -> Result<String, String> {
    std::fs::read_to_string(host_path(path)?).map_err(fs_reason_of)
}

/// `std.fs.list_dir` on the host: the entries of the directory, as a `list[Path]` block, or null
/// with the reason kept for [`yan_rt_fs_reason`].
///
/// # Safety
/// `path` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fs_list_dir(path: *const String) -> *mut List {
    // SAFETY: the caller's contract.
    let path = unsafe { &*path };
    entries_list(path, fs_list_dir(path))
}

/// The entry names of the real directory at `path`, or the reason it could not be listed. A name
/// that is not UTF-8 fails with `NotUnicode` (R591).
pub fn fs_list_dir(path: &str) -> Result<Vec<String>, String> {
    utf8_names(fs_names(path.as_bytes())?)
}

/// The entry names of the real directory at the platform string `path`, each as its platform
/// bytes, unsorted and without `.` and `..`.
pub fn fs_names(path: &[u8]) -> Result<Vec<Vec<u8>>, String> {
    let rd = std::fs::read_dir(host_path(path)?).map_err(fs_reason_of)?;
    rd.map(|e| Ok(os_bytes(e.map_err(fs_reason_of)?.file_name())))
        .collect()
}

/// Entry names as text; a name that is not UTF-8 fails with `NotUnicode` (R591).
pub fn utf8_names(names: Vec<Vec<u8>>) -> Result<Vec<String>, String> {
    names
        .into_iter()
        .map(|n| String::from_utf8(n).map_err(|_| "NotUnicode".to_owned()))
        .collect()
}

/// The host path of a platform string: its bytes on Unix; elsewhere only UTF-8 names a file.
#[cfg(unix)]
fn host_path(path: &[u8]) -> Result<&std::path::Path, String> {
    use std::os::unix::ffi::OsStrExt;
    Ok(std::path::Path::new(std::ffi::OsStr::from_bytes(path)))
}

#[cfg(not(unix))]
fn host_path(path: &[u8]) -> Result<&std::path::Path, String> {
    core::str::from_utf8(path)
        .map(std::path::Path::new)
        .map_err(|_| "NotUnicode".to_owned())
}

/// A host name as a platform string's bytes: the raw bytes on Unix, WTF-8 elsewhere.
fn os_bytes(name: std::ffi::OsString) -> Vec<u8> {
    name.into_encoded_bytes()
}

fn fs_reason_of(e: std::io::Error) -> String {
    match e.kind() {
        std::io::ErrorKind::NotFound => "not found".to_owned(),
        std::io::ErrorKind::PermissionDenied => "permission denied".to_owned(),
        _ => e.to_string(),
    }
}
