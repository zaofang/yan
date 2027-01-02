//! Filesystem operations confined beneath a grant or package root.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// Intersect the active grant boundaries in the path passed to the inner handler.
pub fn grant_prefix(active: Option<usize>, prepended: usize, granted: usize) -> usize {
    active.map_or(granted, |n| n.saturating_add(prepended).min(granted))
}

/// Descriptor walks from `base` (`/` or `.`): the first `trusted` components are the grant root
/// itself, followed as written; every one after them is opened from the previous directory's
/// descriptor with `O_NOFOLLOW`, so no symlink is followed and no `..` is possible. Symlinks inside
/// a grant are refused too.
#[cfg(unix)]
#[allow(unsafe_code)]
mod unix {
    use std::ffi::{CStr, CString, OsString};
    use std::fs::{File, OpenOptions};
    use std::io;
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::os::unix::ffi::OsStringExt;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    use std::path::{Component, Path};

    pub fn denied() -> String {
        "not granted".to_owned()
    }

    pub fn errno(e: std::io::Error) -> String {
        match e.kind() {
            std::io::ErrorKind::NotFound => "not found".to_owned(),
            std::io::ErrorKind::PermissionDenied => "permission denied".to_owned(),
            _ => e.to_string(),
        }
    }

    pub fn open(dir: &OwnedFd, name: &[u8], flags: i32) -> Result<OwnedFd, std::io::Error> {
        let name = CString::new(name).map_err(|_| std::io::ErrorKind::InvalidInput)?;
        open_at(dir, &name, flags)
    }

    fn open_at(dir: &OwnedFd, name: &CStr, flags: i32) -> io::Result<OwnedFd> {
        open_at_mode(dir, name, flags, 0o666)
    }

    fn open_at_mode(dir: &OwnedFd, name: &CStr, flags: i32, mode: u32) -> io::Result<OwnedFd> {
        // SAFETY: `dir` is open and `name` is NUL-terminated. The mode (used only with
        // O_CREAT) is passed as a promoted integer and is subject to the process umask.
        let fd = unsafe {
            libc::openat(
                dir.as_raw_fd(),
                name.as_ptr(),
                flags | libc::O_CLOEXEC,
                mode as libc::c_uint,
            )
        };
        if fd < 0 {
            return Err(std::io::Error::last_os_error());
        }
        // SAFETY: `fd` is a fresh descriptor that nothing else owns.
        Ok(unsafe { OwnedFd::from_raw_fd(fd) })
    }

    fn is_symlink(dir: &OwnedFd, name: &[u8]) -> bool {
        let Ok(name) = CString::new(name) else {
            return false;
        };
        symlink_at(dir, &name)
    }

    fn symlink_at(dir: &OwnedFd, name: &CStr) -> bool {
        mode_at(dir, name).is_ok_and(|mode| mode == libc::S_IFLNK)
    }

    fn mode_at(dir: &OwnedFd, name: &CStr) -> io::Result<libc::mode_t> {
        // SAFETY: as in `open_at`; `st` is written by `fstatat` before it is read.
        unsafe {
            let mut st: libc::stat = std::mem::zeroed();
            if libc::fstatat(
                dir.as_raw_fd(),
                name.as_ptr(),
                &mut st,
                libc::AT_SYMLINK_NOFOLLOW,
            ) != 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(st.st_mode & libc::S_IFMT)
        }
    }

    /// `name` of `dir` opened with `flags`, with `O_NOFOLLOW` unless `follow`.
    pub fn step(dir: &OwnedFd, name: &[u8], flags: i32, follow: bool) -> Result<OwnedFd, String> {
        let nofollow = if follow { 0 } else { libc::O_NOFOLLOW };
        open(dir, name, flags | nofollow).map_err(|e| {
            if is_symlink(dir, name) {
                denied()
            } else {
                errno(e)
            }
        })
    }

    pub fn walk(base: &str, dirs: &[&[u8]], trusted: usize) -> Result<OwnedFd, String> {
        let mut dir = OwnedFd::from(std::fs::File::open(base).map_err(errno)?);
        for (i, c) in dirs.iter().enumerate() {
            dir = step(&dir, c, libc::O_RDONLY | libc::O_DIRECTORY, i < trusted)?;
        }
        Ok(dir)
    }

    fn artifact_parent(root: &Path, path: &Path, create: bool) -> io::Result<(OwnedFd, CString)> {
        let invalid = || {
            io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a relative artifact path",
            )
        };
        let mut parts = path
            .components()
            .map(|part| match part {
                Component::Normal(name) => {
                    CString::new(name.as_encoded_bytes()).map_err(|_| invalid())
                }
                _ => Err(invalid()),
            })
            .collect::<io::Result<Vec<_>>>()?;
        let leaf = parts.pop().ok_or_else(invalid)?;
        let flags = libc::O_DIRECTORY | libc::O_NOFOLLOW;
        // The caller selects the package root; paths within it are untrusted.
        let mut dir = OwnedFd::from(
            OpenOptions::new()
                .read(true)
                .custom_flags(flags)
                .open(root)?,
        );
        for part in parts {
            dir = match open_at(&dir, &part, flags) {
                Err(e) if create && e.kind() == io::ErrorKind::NotFound => {
                    // SAFETY: `dir` is open and `part` is NUL-terminated.
                    if unsafe { libc::mkdirat(dir.as_raw_fd(), part.as_ptr(), 0o777) } != 0 {
                        let e = io::Error::last_os_error();
                        if e.kind() != io::ErrorKind::AlreadyExists {
                            return Err(e);
                        }
                    }
                    open_at(&dir, &part, flags)?
                }
                result => result?,
            };
        }
        Ok((dir, leaf))
    }

    pub fn list_regular_dir(root: &Path, path: &Path) -> io::Result<Vec<std::ffi::OsString>> {
        use std::os::unix::ffi::OsStringExt;
        // `path` itself is the parent of a placeholder leaf, so the root lists too.
        let entries =
            artifact_parent(root, &path.join("_"), false).and_then(|(dir, _)| super::names(dir));
        match entries {
            Ok(names) => Ok(names
                .into_iter()
                .map(std::ffi::OsString::from_vec)
                .collect()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(Vec::new()),
            Err(e) => Err(e),
        }
    }

    pub fn open_regular(root: &Path, path: &Path) -> io::Result<File> {
        let (parent, name) = artifact_parent(root, path, false)?;
        let flags = libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let file = File::from(open_at(&parent, &name, flags)?);
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a regular file",
            ));
        }
        Ok(file)
    }

    pub fn open_artifact(root: &Path, path: &Path, append: bool) -> io::Result<File> {
        open_output(root, path, append, true)
    }

    pub fn open_output(
        root: &Path,
        path: &Path,
        append: bool,
        create_parents: bool,
    ) -> io::Result<File> {
        let (parent, name) = artifact_parent(root, path, create_parents)?;
        let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_NOFOLLOW | libc::O_NONBLOCK;
        let flags = if append {
            flags | libc::O_APPEND
        } else {
            flags
        };
        let file = File::from(open_at(&parent, &name, flags)?);
        check_artifact(&file)?;
        if !append {
            file.set_len(0)?;
        }
        Ok(file)
    }

    fn check_artifact(file: &File) -> io::Result<()> {
        let meta = file.metadata()?;
        if !meta.is_file() || meta.nlink() != 1 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a regular artifact file without other links",
            ));
        }
        Ok(())
    }

    pub fn read_artifact(root: &Path, path: &Path) -> io::Result<Vec<u8>> {
        read_artifact_within(root, path, u64::MAX)
    }

    pub fn read_artifact_within(root: &Path, path: &Path, limit: u64) -> io::Result<Vec<u8>> {
        use std::io::Read;

        let too_large = || {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("file exceeds {limit} bytes"),
            )
        };
        let (parent, name) = artifact_parent(root, path, false)?;
        let file = File::from(open_at(
            &parent,
            &name,
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK,
        )?);
        check_artifact(&file)?;
        if file.metadata()?.len() > limit {
            return Err(too_large());
        }
        let mut bytes = Vec::new();
        file.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
        if bytes.len() as u64 > limit {
            return Err(too_large());
        }
        Ok(bytes)
    }

    pub fn list_artifacts(
        root: &Path,
        path: &Path,
    ) -> io::Result<Vec<(OsString, super::ArtifactKind)>> {
        use super::ArtifactKind;

        let (parent, name) = artifact_parent(root, path, false)?;
        let dir = open_at(&parent, &name, libc::O_DIRECTORY | libc::O_NOFOLLOW)?;
        super::names(dir.try_clone()?)?
            .into_iter()
            .map(|name| {
                let c_name = CString::new(name.as_slice()).map_err(io::Error::other)?;
                let kind = match mode_at(&dir, &c_name).map_err(io::Error::other)? {
                    libc::S_IFREG => ArtifactKind::File,
                    libc::S_IFDIR => ArtifactKind::Directory,
                    _ => {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            format!(
                                "{}: expected a regular file or directory without symlinks",
                                OsString::from_vec(name).to_string_lossy()
                            ),
                        ));
                    }
                };
                Ok((OsString::from_vec(name), kind))
            })
            .collect()
    }

    /// Publish only completed bytes, without replacing a previous report. All
    /// names are relative to the same held directory even if it is renamed.
    pub fn publish_new(
        root: &Path,
        path: &Path,
        write: impl FnOnce(&mut File) -> io::Result<()>,
    ) -> io::Result<()> {
        let (parent, name) = artifact_parent(root, path, true)?;
        let nonce = getrandom::u64().map_err(io::Error::other)?;
        let temp = CString::new(format!(".ice-{nonce:016x}.tmp")).unwrap();
        let mut file = File::from(open_at(
            &parent,
            &temp,
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW,
        )?);
        let result = write(&mut file)
            .and_then(|()| file.sync_all())
            .and_then(|()| {
                // SAFETY: both names are NUL-terminated and parent stays open.
                if unsafe {
                    libc::linkat(
                        parent.as_raw_fd(),
                        temp.as_ptr(),
                        parent.as_raw_fd(),
                        name.as_ptr(),
                        0,
                    )
                } == 0
                {
                    Ok(())
                } else {
                    Err(io::Error::last_os_error())
                }
            });
        // SAFETY: unlink only the staging entry in the held directory.
        if unsafe { libc::unlinkat(parent.as_raw_fd(), temp.as_ptr(), 0) } != 0 {
            return result.and(Err(io::Error::last_os_error()));
        }
        result.and_then(|()| sync_dir(&parent))
    }

    /// Persist the held directory's entries, so a name published in it survives a crash.
    fn sync_dir(dir: &OwnedFd) -> io::Result<()> {
        // SAFETY: `dir` is an open descriptor that this function does not close.
        if unsafe { libc::fsync(dir.as_raw_fd()) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    /// Replace the artifact at `path` with what `write` writes. The bytes go to a staging entry in
    /// the same held directory and take the name only once complete and synced, so an interrupted
    /// write never leaves a partial file under the name. What is at `path` already must be a
    /// regular file without other links that this process may write, as [`open_artifact`]
    /// requires; the replacement keeps its permission bits.
    pub fn replace_artifact(
        root: &Path,
        path: &Path,
        write: impl FnOnce(&mut File) -> io::Result<()>,
    ) -> io::Result<()> {
        let (parent, name) = artifact_parent(root, path, true)?;
        // The previous file is opened for writing, as an in-place write would, so a file this
        // process may not write is refused rather than renamed over.
        let existing = match open_at(
            &parent,
            &name,
            libc::O_WRONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK,
        ) {
            Ok(fd) => Some(File::from(fd).metadata()?),
            Err(e) if e.kind() == io::ErrorKind::NotFound => None,
            Err(e) if e.raw_os_error() == Some(libc::ELOOP) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "expected a regular artifact file without other links",
                ));
            }
            Err(e) => return Err(e),
        };
        if existing
            .as_ref()
            .is_some_and(|m| !m.file_type().is_file() || m.nlink() != 1)
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a regular artifact file without other links",
            ));
        }
        let nonce = getrandom::u64().map_err(io::Error::other)?;
        let temp = CString::new(format!(".yan-{nonce:016x}.tmp")).unwrap();
        // A replacement keeps the previous file's permission bits, and its staging copy is
        // private until they are set.
        let mode = if existing.is_some() { 0o600 } else { 0o666 };
        let flags = libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW;
        let mut file = File::from(open_at_mode(&parent, &temp, flags, mode)?);
        // The bits are set after the write, because a write by an unprivileged process clears
        // set-user-ID and set-group-ID.
        let result = write(&mut file)
            .and_then(|()| match &existing {
                Some(m) => {
                    use std::os::unix::fs::PermissionsExt;
                    file.set_permissions(std::fs::Permissions::from_mode(m.mode() & 0o7777))
                }
                None => Ok(()),
            })
            .and_then(|()| file.sync_all())
            .and_then(|()| {
                // SAFETY: both names are NUL-terminated and parent stays open. The rename
                // replaces the directory entry itself and follows no link.
                if unsafe {
                    libc::renameat(
                        parent.as_raw_fd(),
                        temp.as_ptr(),
                        parent.as_raw_fd(),
                        name.as_ptr(),
                    )
                } == 0
                {
                    Ok(())
                } else {
                    Err(io::Error::last_os_error())
                }
            });
        if result.is_err() {
            // SAFETY: unlink only the staging entry in the held directory.
            unsafe { libc::unlinkat(parent.as_raw_fd(), temp.as_ptr(), 0) };
            return result;
        }
        sync_dir(&parent)
    }

    pub fn create_file(root: &Path, path: &Path, create_parents: bool) -> io::Result<File> {
        let (parent, name) = artifact_parent(root, path, create_parents)?;
        open_at(
            &parent,
            &name,
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW,
        )
        .map(File::from)
    }

    pub fn remove_artifact(root: &Path, path: &Path) -> io::Result<()> {
        let (parent, name) = artifact_parent(root, path, false)?;
        if symlink_at(&parent, &name) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "artifact is a symlink",
            ));
        }
        // SAFETY: `parent` is open and `name` is NUL-terminated. Even if the leaf
        // changes before unlinkat, it removes only the directory entry itself.
        if unsafe { libc::unlinkat(parent.as_raw_fd(), name.as_ptr(), 0) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }
}

/// The text of the file at `comps` under `base`; confined as described on [`unix`].
#[cfg(unix)]
pub fn read_confined(base: &str, comps: &[&[u8]], trusted: usize) -> Result<String, String> {
    use std::io::Read;

    let Some((file, dirs)) = comps.split_last() else {
        return Err(unix::denied());
    };
    let dir = unix::walk(base, dirs, trusted)?;
    let fd = unix::step(
        &dir,
        file,
        libc::O_RDONLY | libc::O_NONBLOCK,
        dirs.len() < trusted,
    )?;
    let mut file = std::fs::File::from(fd);
    if !file.metadata().map_err(unix::errno)?.is_file() {
        return Err("expected a regular file".into());
    }
    let mut text = String::new();
    file.read_to_string(&mut text).map_err(unix::errno)?;
    Ok(text)
}

/// Pin a child sandbox grant to an inode using the same no-follow boundary as a host read.
#[cfg(target_os = "linux")]
pub fn pin_grant(parts: &[&[u8]], trusted: usize) -> Result<std::os::fd::OwnedFd, String> {
    let mut fd = unix::walk("/", &[], 0)?;
    for (i, part) in parts.iter().enumerate() {
        let flags = if i + 1 == parts.len() {
            libc::O_PATH
        } else {
            libc::O_PATH | libc::O_DIRECTORY
        };
        fd = unix::step(&fd, part, flags, i < trusted)?;
    }
    // O_PATH|O_NOFOLLOW may pin the symlink itself. Inspect the pinned inode without
    // reopening its pathname or requiring read permission on a write-only grant.
    let file = std::fs::File::from(fd);
    if file
        .metadata()
        .map_err(unix::errno)?
        .file_type()
        .is_symlink()
    {
        return Err(unix::denied());
    }
    Ok(file.into())
}

/// The entry names of the directory at `comps` under `base`, each as its bytes, unsorted and
/// without `.` and `..`. Confined as [`read_confined`] is.
#[cfg(unix)]
pub fn list_confined(base: &str, comps: &[&[u8]], trusted: usize) -> Result<Vec<Vec<u8>>, String> {
    names(unix::walk(base, comps, trusted)?).map_err(unix::errno)
}

#[cfg(unix)]
#[allow(unsafe_code)]
fn names(fd: std::os::fd::OwnedFd) -> std::io::Result<Vec<Vec<u8>>> {
    use std::ffi::CStr;
    use std::os::fd::IntoRawFd;

    let fd = fd.into_raw_fd();
    // SAFETY: `fd` is an open directory descriptor that `fdopendir` takes over.
    let d = unsafe { libc::fdopendir(fd) };
    if d.is_null() {
        let e = std::io::Error::last_os_error();
        // SAFETY: `fdopendir` failed, so `fd` is still ours to close.
        unsafe { libc::close(fd) };
        return Err(e);
    }
    let mut names = Vec::new();
    let result = loop {
        // SAFETY: `d` is an open directory stream and `slot` is this thread's errno.
        let slot = crate::ffi::errno_slot();
        let e = unsafe {
            *slot = 0;
            libc::readdir(d)
        };
        if e.is_null() {
            // SAFETY: no intervening libc calls have changed this thread's errno.
            let code = unsafe { *slot };
            break if code == 0 {
                Ok(names)
            } else {
                Err(std::io::Error::from_raw_os_error(code))
            };
        }
        // SAFETY: `d_name` of a returned entry is NUL-terminated.
        let name = unsafe { CStr::from_ptr((*e).d_name.as_ptr()) };
        if matches!(name.to_bytes(), b"." | b"..") {
            continue;
        }
        names.push(name.to_bytes().to_vec());
    };
    // SAFETY: `d` is open and not used again.
    unsafe { libc::closedir(d) };
    result
}

/// Read the regular text files in a tree relative to a trusted root, refusing symlinks in
/// both `path` and the tree. A missing tree returns `None`.
#[cfg(unix)]
pub fn read_tree_confined(
    root: &Path,
    path: &Path,
) -> Result<Option<BTreeMap<PathBuf, String>>, String> {
    use std::fs::File;
    use std::io::{ErrorKind, Read};
    use std::os::fd::OwnedFd;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::path::Component;

    fn walk(
        dir: File,
        tree: &Path,
        rel: &Path,
        out: &mut BTreeMap<PathBuf, String>,
    ) -> Result<(), String> {
        let dir = OwnedFd::from(dir);
        let err = |e: std::io::Error| format!("{}: {e}", tree.join(rel).display());
        let entries = names(dir.try_clone().map_err(err)?).map_err(err)?;
        for name in entries {
            // Open relative to the directory we listed. Inspect the open file, so a concurrent
            // replacement cannot change the type we read. NONBLOCK avoids waiting on a FIFO.
            let file = unix::open(
                &dir,
                &name,
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_NONBLOCK,
            );
            let rel = rel.join(std::ffi::OsString::from_vec(name));
            let err = |e: std::io::Error| format!("{}: {e}", tree.join(&rel).display());
            let mut file = File::from(file.map_err(err)?);
            let ty = file.metadata().map_err(err)?.file_type();
            if ty.is_dir() {
                walk(file, tree, &rel, out)?;
            } else if ty.is_file() {
                let mut text = String::new();
                file.read_to_string(&mut text).map_err(err)?;
                out.insert(rel, text);
            } else {
                return Err(format!(
                    "{}: expected a regular file",
                    tree.join(&rel).display()
                ));
            }
        }
        Ok(())
    }

    let mut dir = File::open(root)
        .map_err(|e| format!("{}: {e}", root.display()))?
        .into();
    let mut tree = root.to_path_buf();
    for component in path.components() {
        let Component::Normal(name) = component else {
            return Err(format!("{}: expected a relative tree path", path.display()));
        };
        tree.push(name);
        match unix::open(
            &dir,
            name.as_bytes(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW,
        ) {
            Ok(next) => dir = next,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(format!("{}: {e}", tree.display())),
        }
    }
    let mut files = BTreeMap::new();
    walk(File::from(dir), &tree, Path::new(""), &mut files)?;
    Ok(Some(files))
}

#[cfg(not(unix))]
pub fn read_tree_confined(
    root: &Path,
    path: &Path,
) -> Result<Option<BTreeMap<PathBuf, String>>, String> {
    let tree = root.join(path);
    match std::fs::symlink_metadata(&tree) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        _ => Err(format!(
            "{}: confined fixture reads are unavailable",
            tree.display()
        )),
    }
}

#[cfg(windows)]
#[allow(unsafe_code)]
mod windows;

#[cfg(windows)]
pub use windows::{list_confined, read_confined};

#[cfg(not(any(unix, windows)))]
pub fn read_confined(_: &str, _: &[&[u8]], _: usize) -> Result<String, String> {
    Err("no host fs handler".to_owned())
}

#[cfg(not(any(unix, windows)))]
pub fn list_confined(_: &str, _: &[&[u8]], _: usize) -> Result<Vec<Vec<u8>>, String> {
    Err("no host fs handler".to_owned())
}

/// Reads a regular text file relative to `root` without following symlinks: the same check as
/// [`read_artifact`], decoded as UTF-8.
pub fn read_file(root: &Path, path: &Path) -> std::io::Result<String> {
    read_artifact(root, path).and_then(|bytes| {
        String::from_utf8(bytes)
            .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidData, e))
    })
}

/// Reads a regular file relative to the selected root, without following symlinks.
pub fn read_source(root: &Path, file: &Path) -> Result<String, String> {
    file.strip_prefix(root)
        .map_err(|_| format!("{}: outside {}", file.display(), root.display()))
        .and_then(|path| read_file(root, path).map_err(|e| format!("{}: {e}", file.display())))
}

/// The kind of a directory entry returned by [`list_artifacts`].
#[derive(Clone, Copy, Eq, PartialEq)]
pub enum ArtifactKind {
    File,
    Directory,
}

/// Lists regular files and directories under a package, refusing symlinks.
#[cfg(unix)]
pub use unix::list_artifacts;
/// Reads a regular package artifact without following symlinks.
#[cfg(unix)]
pub use unix::read_artifact;
/// [`read_artifact`], refusing a file of more than `limit` bytes before reading past it.
#[cfg(unix)]
pub use unix::read_artifact_within;

#[cfg(unix)]
pub use unix::{create_file, open_output, publish_new, replace_artifact};

#[cfg(not(unix))]
pub fn replace_artifact(
    _: &Path,
    _: &Path,
    _: impl FnOnce(&mut std::fs::File) -> std::io::Result<()>,
) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn publish_new(
    _: &Path,
    _: &Path,
    _: impl FnOnce(&mut std::fs::File) -> std::io::Result<()>,
) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn list_artifacts(
    _: &Path,
    _: &Path,
) -> std::io::Result<Vec<(std::ffi::OsString, ArtifactKind)>> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn read_artifact(_: &Path, _: &Path) -> std::io::Result<Vec<u8>> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn read_artifact_within(_: &Path, _: &Path, _: u64) -> std::io::Result<Vec<u8>> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn create_file(_: &Path, _: &Path, _: bool) -> std::io::Result<std::fs::File> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn open_output(_: &Path, _: &Path, _: bool, _: bool) -> std::io::Result<std::fs::File> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// Open a regular file without following symlinks below the selected root.
#[cfg(unix)]
pub use unix::open_regular;

#[cfg(not(unix))]
pub fn open_regular(_: &Path, _: &Path) -> std::io::Result<std::fs::File> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// List a directory (the root itself for an empty path) without following symlinks below the
/// root; a missing directory lists as empty.
#[cfg(unix)]
pub use unix::list_regular_dir;

#[cfg(not(unix))]
pub fn list_regular_dir(_: &Path, _: &Path) -> std::io::Result<Vec<std::ffi::OsString>> {
    Err(std::io::ErrorKind::Unsupported.into())
}

/// Read no more than `limit` bytes, checking for growth on the opened descriptor.
pub fn read_regular(root: &Path, path: &Path, limit: u64) -> std::io::Result<Vec<u8>> {
    use std::io::{Error, ErrorKind, Read};
    let too_large = || {
        Error::new(
            ErrorKind::InvalidData,
            format!("file exceeds {limit} bytes"),
        )
    };
    let file = open_regular(root, path)?;
    if file.metadata()?.len() > limit {
        return Err(too_large());
    }
    let mut bytes = Vec::new();
    file.take(limit.saturating_add(1)).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > limit {
        return Err(too_large());
    }
    Ok(bytes)
}

/// Opens a package artifact for replacement or append without following symlinks below `root`.
#[cfg(unix)]
pub use unix::open_artifact;
/// Removes a package artifact without following symlinks below `root`.
#[cfg(unix)]
pub use unix::remove_artifact;

#[cfg(not(unix))]
pub fn open_artifact(
    _: &std::path::Path,
    _: &std::path::Path,
    _: bool,
) -> std::io::Result<std::fs::File> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(not(unix))]
pub fn remove_artifact(_: &std::path::Path, _: &std::path::Path) -> std::io::Result<()> {
    Err(std::io::ErrorKind::Unsupported.into())
}

#[cfg(all(test, unix))]
mod tests {
    use super::{list_confined, read_confined};
    use std::os::unix::fs::symlink;

    /// A write that fails partway leaves the old artifact whole and no staging file behind; a
    /// link or a hard-linked file under the name is refused and left as it was.
    #[test]
    fn replacing_an_artifact_is_all_or_nothing_and_refuses_links() {
        use std::io::Write;
        let base = std::env::temp_dir().join(format!("yan-replace-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let root = base.join("pkg");
        std::fs::create_dir_all(root.join("out")).unwrap();
        let rel = std::path::Path::new("out/a.zip");
        super::replace_artifact(&root, rel, |f| f.write_all(b"old")).unwrap();
        let failed = super::replace_artifact(&root, rel, |f| {
            f.write_all(b"partial")?;
            Err(std::io::Error::other("interrupted"))
        });
        assert!(failed.is_err());
        assert_eq!(std::fs::read(root.join(rel)).unwrap(), b"old");
        let names: Vec<_> = std::fs::read_dir(root.join("out"))
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(names, ["a.zip"]);
        super::replace_artifact(&root, rel, |f| f.write_all(b"new")).unwrap();
        assert_eq!(std::fs::read(root.join(rel)).unwrap(), b"new");

        let outside = base.join("outside");
        std::fs::write(&outside, "O").unwrap();
        symlink(&outside, root.join("out/link")).unwrap();
        std::fs::hard_link(&outside, root.join("out/hard")).unwrap();
        for name in ["out/link", "out/hard"] {
            let r =
                super::replace_artifact(&root, std::path::Path::new(name), |f| f.write_all(b"X"));
            assert!(r.is_err(), "{name}");
        }
        assert_eq!(std::fs::read(&outside).unwrap(), b"O");
        assert!(root.join("out/link").is_symlink());
        std::fs::remove_dir_all(&base).unwrap();
    }

    /// A replacement keeps the replaced file's permission bits, and a new artifact takes the
    /// usual ones; a file this process may not write is refused, not renamed over.
    #[test]
    fn replacing_an_artifact_keeps_its_permissions() {
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;
        let base = std::env::temp_dir().join(format!("yan-replace-mode-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        std::fs::create_dir_all(&base).unwrap();
        let mode = |name: &str| {
            std::fs::metadata(base.join(name))
                .unwrap()
                .permissions()
                .mode()
                & 0o7777
        };
        let rel = std::path::Path::new("private");
        super::replace_artifact(&base, rel, |f| f.write_all(b"old")).unwrap();
        let fresh = mode("private");
        assert_eq!(fresh & 0o600, 0o600);
        std::fs::set_permissions(base.join(rel), std::fs::Permissions::from_mode(0o600)).unwrap();
        super::replace_artifact(&base, rel, |f| f.write_all(b"new")).unwrap();
        assert_eq!(std::fs::read(base.join(rel)).unwrap(), b"new");
        assert_eq!(mode("private"), 0o600);
        std::fs::set_permissions(base.join(rel), std::fs::Permissions::from_mode(0o640)).unwrap();
        super::replace_artifact(&base, rel, |f| f.write_all(b"newer")).unwrap();
        assert_eq!(mode("private"), 0o640);
        std::fs::set_permissions(base.join(rel), std::fs::Permissions::from_mode(0o4750)).unwrap();
        super::replace_artifact(&base, rel, |f| f.write_all(b"newer")).unwrap();
        assert_eq!(mode("private"), 0o4750);

        // Root may write any file, so the refusal shows only where an open for writing fails.
        std::fs::set_permissions(base.join(rel), std::fs::Permissions::from_mode(0o444)).unwrap();
        if std::fs::OpenOptions::new()
            .write(true)
            .open(base.join(rel))
            .is_err()
        {
            let r = super::replace_artifact(&base, rel, |f| f.write_all(b"X"));
            assert!(r.is_err());
            assert_eq!(std::fs::read(base.join(rel)).unwrap(), b"newer");
        }
        std::fs::remove_dir_all(&base).unwrap();
    }

    #[test]
    fn refuses_symlinks_out_of_the_grant() {
        let root = std::env::temp_dir().join(format!("yan-beneath-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("box/sub")).unwrap();
        std::fs::write(root.join("secret"), "S").unwrap();
        std::fs::write(root.join("box/sub/ok"), "K").unwrap();
        symlink(root.join("secret"), root.join("box/file")).unwrap();
        symlink(&root, root.join("box/dir")).unwrap();
        symlink("sub/ok", root.join("box/inside")).unwrap();
        let top: Vec<&str> = root
            .to_str()
            .unwrap()
            .split('/')
            .filter(|c| !c.is_empty())
            .collect();
        let read = |rel: &[&str]| {
            let comps: Vec<&[u8]> = top
                .iter()
                .copied()
                .chain(["box"])
                .chain(rel.iter().copied())
                .map(str::as_bytes)
                .collect();
            read_confined("/", &comps, top.len() + 1)
        };
        assert_eq!(read(&["sub", "ok"]), Ok("K".to_owned()));
        assert_eq!(read(&["file"]), Err("not granted".to_owned()));
        assert_eq!(read(&["dir", "secret"]), Err("not granted".to_owned()));
        assert_eq!(read(&["inside"]), Err("not granted".to_owned()));
        assert_eq!(read(&["missing"]), Err("not found".to_owned()));
        let list = |rel: &[&str]| {
            let comps: Vec<&[u8]> = top
                .iter()
                .copied()
                .chain(["box"])
                .chain(rel.iter().copied())
                .map(str::as_bytes)
                .collect();
            list_confined("/", &comps, top.len() + 1).map(|mut n| {
                n.sort();
                n
            })
        };
        assert_eq!(
            list(&[]),
            Ok(vec![
                "dir".into(),
                "file".into(),
                "inside".into(),
                "sub".into()
            ])
        );
        assert_eq!(list(&["sub"]), Ok(vec!["ok".into()]));
        assert_eq!(list(&["dir"]), Err("not granted".to_owned()));
        assert_eq!(list(&["missing"]), Err("not found".to_owned()));
        std::fs::remove_dir_all(&root).unwrap();
    }
}
