//! The walks of [`super::unix`] with the handles of Windows: each component is opened from the handle of
//! the directory before it. Past the grant root, one that is a link or another reparse point is refused,
//! and so is a name that says more than one component.

use std::fs::{File, OpenOptions};
use std::io;
use std::os::windows::ffi::OsStringExt;
use std::os::windows::fs::{MetadataExt, OpenOptionsExt};
use std::os::windows::io::{AsRawHandle, FromRawHandle, OwnedHandle};

use windows_sys::Wdk::Foundation::OBJECT_ATTRIBUTES;
use windows_sys::Wdk::Storage::FileSystem::{
    FILE_DIRECTORY_FILE, FILE_OPEN, FILE_OPEN_REPARSE_POINT, FILE_SYNCHRONOUS_IO_NONALERT,
    NtCreateFile,
};
use windows_sys::Win32::Foundation::{
    ERROR_NO_MORE_FILES, OBJ_CASE_INSENSITIVE, RtlNtStatusToDosError, UNICODE_STRING,
};
use windows_sys::Win32::Storage::FileSystem::{
    FILE_ATTRIBUTE_REPARSE_POINT, FILE_FLAG_BACKUP_SEMANTICS, FILE_FULL_DIR_INFO,
    FILE_GENERIC_READ, FILE_SHARE_DELETE, FILE_SHARE_READ, FILE_SHARE_WRITE, FileFullDirectoryInfo,
    GetFileInformationByHandleEx, SYNCHRONIZE,
};
use windows_sys::Win32::System::IO::IO_STATUS_BLOCK;

fn denied() -> String {
    "not granted".to_owned()
}

fn errno(e: io::Error) -> String {
    match e.kind() {
        io::ErrorKind::NotFound => "not found".to_owned(),
        io::ErrorKind::PermissionDenied => "permission denied".to_owned(),
        _ => e.to_string(),
    }
}

/// `name` of `dir`, a link itself and not what it leads to unless `follow`.
fn open_at(dir: &File, name: &str, directory: bool, follow: bool) -> io::Result<File> {
    let mut wide: Vec<u16> = name.encode_utf16().collect();
    let bytes = u16::try_from(2 * wide.len()).map_err(|_| io::ErrorKind::InvalidInput)?;
    let text = UNICODE_STRING {
        Length: bytes,
        MaximumLength: bytes,
        Buffer: wide.as_mut_ptr(),
    };
    let what = OBJECT_ATTRIBUTES {
        Length: size_of::<OBJECT_ATTRIBUTES>() as u32,
        RootDirectory: dir.as_raw_handle(),
        ObjectName: &raw const text,
        Attributes: OBJ_CASE_INSENSITIVE,
        SecurityDescriptor: std::ptr::null(),
        SecurityQualityOfService: std::ptr::null(),
    };
    let mut options = FILE_SYNCHRONOUS_IO_NONALERT;
    if directory {
        options |= FILE_DIRECTORY_FILE;
    }
    if !follow {
        options |= FILE_OPEN_REPARSE_POINT;
    }
    let mut handle = std::ptr::null_mut();
    // SAFETY: an all-zero status block is one, and the call writes it before it is read.
    let mut status: IO_STATUS_BLOCK = unsafe { std::mem::zeroed() };
    // SAFETY: `dir` is open, and each pointer is to a local that outlives the call.
    let r = unsafe {
        NtCreateFile(
            &raw mut handle,
            FILE_GENERIC_READ | SYNCHRONIZE,
            &raw const what,
            &raw mut status,
            std::ptr::null(),
            0,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            FILE_OPEN,
            options,
            std::ptr::null(),
            0,
        )
    };
    if r < 0 {
        // SAFETY: a conversion of a number.
        let code = unsafe { RtlNtStatusToDosError(r) };
        return Err(io::Error::from_raw_os_error(code as i32));
    }
    // SAFETY: a fresh handle that nothing else owns.
    Ok(File::from(unsafe { OwnedHandle::from_raw_handle(handle) }))
}

/// Whether `name` is the name of one entry: no separator, no stream of a file, no way up.
fn plain(name: &str) -> bool {
    !matches!(name, "" | "." | "..") && !name.contains(['/', '\\', ':', '\0'])
}

fn step(dir: &File, name: &[u8], directory: bool, follow: bool) -> Result<File, String> {
    let name = core::str::from_utf8(name).map_err(|_| "NotUnicode".to_owned())?;
    if !plain(name) {
        return Err(denied());
    }
    let f = open_at(dir, name, directory, follow).map_err(errno)?;
    let attributes = f.metadata().map_err(errno)?.file_attributes();
    match !follow && attributes & FILE_ATTRIBUTE_REPARSE_POINT != 0 {
        true => Err(denied()),
        false => Ok(f),
    }
}

/// The directory that `comps` start from, and those below it: `C:` is the root of that drive.
fn start<'c, 'b>(
    base: &str,
    comps: &'c [&'b [u8]],
    trusted: usize,
) -> Result<(File, &'c [&'b [u8]], usize), String> {
    let (base, rest, trusted) = match comps {
        [[letter, b':'], rest @ ..] if letter.is_ascii_alphabetic() => {
            if trusted == 0 {
                return Err(denied());
            }
            (format!("{}:\\", char::from(*letter)), rest, trusted - 1)
        }
        _ => (base.to_owned(), comps, trusted),
    };
    // A directory opens only with this flag.
    let dir = (OpenOptions::new().read(true))
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(base)
        .map_err(errno)?;
    Ok((dir, rest, trusted))
}

fn walk(mut dir: File, dirs: &[&[u8]], trusted: usize) -> Result<File, String> {
    for (i, c) in dirs.iter().enumerate() {
        dir = step(&dir, c, true, i < trusted)?;
    }
    Ok(dir)
}

pub fn read_confined(base: &str, comps: &[&[u8]], trusted: usize) -> Result<String, String> {
    use std::io::Read;

    let (dir, comps, trusted) = start(base, comps, trusted)?;
    let Some((file, dirs)) = comps.split_last() else {
        return Err(denied());
    };
    let dir = walk(dir, dirs, trusted)?;
    let mut file = step(&dir, file, false, dirs.len() < trusted)?;
    if !file.metadata().map_err(errno)?.is_file() {
        return Err("expected a regular file".into());
    }
    let mut text = String::new();
    file.read_to_string(&mut text).map_err(errno)?;
    Ok(text)
}

pub fn list_confined(base: &str, comps: &[&[u8]], trusted: usize) -> Result<Vec<Vec<u8>>, String> {
    let (dir, comps, trusted) = start(base, comps, trusted)?;
    names(&walk(dir, comps, trusted)?).map_err(errno)
}

/// The names of the entries of `dir`, in its order.
fn names(dir: &File) -> io::Result<Vec<Vec<u8>>> {
    const NAME: usize = core::mem::offset_of!(FILE_FULL_DIR_INFO, FileName);
    let mut out = Vec::new();
    let mut buf = vec![0u64; 1 << 13];
    loop {
        // SAFETY: `dir` is open, and `buf` is as large as the call is told and aligned for an entry.
        let ok = unsafe {
            GetFileInformationByHandleEx(
                dir.as_raw_handle(),
                FileFullDirectoryInfo,
                buf.as_mut_ptr().cast(),
                (8 * buf.len()) as u32,
            )
        };
        if ok == 0 {
            let e = io::Error::last_os_error();
            let end = e.raw_os_error() == Some(ERROR_NO_MORE_FILES as i32);
            return if end { Ok(out) } else { Err(e) };
        }
        let mut at = buf.as_ptr().cast::<u8>();
        loop {
            // SAFETY: the call wrote an entry here, with a name of so many bytes behind its header.
            let (next, name) = unsafe {
                let e = at.cast::<FILE_FULL_DIR_INFO>();
                let n = (*e).FileNameLength as usize / 2;
                let name = core::slice::from_raw_parts(at.add(NAME).cast::<u16>(), n);
                ((*e).NextEntryOffset as usize, name)
            };
            let name = std::ffi::OsString::from_wide(name);
            if name != "." && name != ".." {
                out.push(name.into_encoded_bytes());
            }
            if next == 0 {
                break;
            }
            // SAFETY: the entry says that another starts there.
            at = unsafe { at.add(next) };
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_grant_reads_and_lists_below_its_root_and_nothing_else() {
        let root = std::env::temp_dir().join(format!("yan-beneath-{}", std::process::id()));
        std::fs::create_dir_all(root.join("in/deep")).unwrap();
        std::fs::write(root.join("in/deep/a.txt"), "one").unwrap();
        std::fs::write(root.join("out.txt"), "two").unwrap();
        let text = root.join("in").to_str().unwrap().replace('\\', "/");
        let grant: Vec<&[u8]> = text.split('/').map(str::as_bytes).collect();
        let at = |more: &[&'static str]| -> Vec<&[u8]> {
            let more = more.iter().map(|s| s.as_bytes());
            grant.iter().copied().chain(more).collect()
        };
        let read = |more: &[&'static str]| read_confined(".", &at(more), grant.len());
        assert_eq!(read(&["deep", "a.txt"]), Ok("one".into()));
        assert_eq!(read(&["deep", "b.txt"]), Err("not found".into()));
        assert_eq!(read(&["deep"]), Err("expected a regular file".into()));
        for way_out in ["..", "..\\out.txt", "deep\\a.txt", "a.txt:stream", "C:"] {
            assert_eq!(read(&[way_out, "a.txt"]), Err(denied()), "{way_out}");
            assert_eq!(read(&[way_out]), Err(denied()), "{way_out}");
        }
        let listed = |more: &[&'static str]| list_confined(".", &at(more), grant.len());
        assert_eq!(listed(&[]), Ok(vec![b"deep".to_vec()]));
        assert_eq!(listed(&["deep"]), Ok(vec![b"a.txt".to_vec()]));
        // Where the system lets the test make a link, the grant does not follow it. Wine
        // says "not found" of one where Windows opens it.
        if std::os::windows::fs::symlink_file(root.join("out.txt"), root.join("in/link")).is_ok() {
            assert!(read(&["link"]).is_err());
        }
        if std::os::windows::fs::symlink_dir(&root, root.join("in/up")).is_ok() {
            assert!(read(&["up", "out.txt"]).is_err());
            assert!(listed(&["up"]).is_err());
        }
        std::fs::remove_dir_all(root).unwrap();
    }
}
