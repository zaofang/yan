//! The content-addressed archive store (19.3, R944): `archives/<sha256>.zip` and the unpacked
//! `src/<sha256>/` under the workspace `.yan/store` (or the configured `store`), `vendor/`, or
//! the user store, searched in that order.

use std::collections::HashSet;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use sha2::{Digest, Sha256};
use yan_diag::Diagnostic;

use crate::lock::fail;

/// The largest archive the store keeps or reads: 19.3 limits index archives to 256 MiB, and
/// registry fetches share this limit, so an archive that is fetched and cached can be read back
/// (R944).
pub(crate) const ARCHIVE_BYTES: u64 = 256 << 20;
const MEMBER_BYTES: u64 = 64 << 20;
const EXPANDED_BYTES: u64 = 256 << 20;

/// The directory of what `yan` keeps for a user and can make again.
pub fn user_cache() -> Option<PathBuf> {
    std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| Path::new(&h).join(".cache")))
        .map(|c| c.join("yan"))
}

/// The store directories in lookup order, each resolved once by [`resolved`].
pub fn roots(root: &Path, configured: Option<&str>) -> Vec<PathBuf> {
    let user = user_cache().map(|c| c.join("store"));
    [
        Some(root.join(configured.unwrap_or(".yan/store"))),
        Some(root.join("vendor")),
        user,
    ]
    .into_iter()
    .flatten()
    .map(resolved)
    .collect()
}

/// A store root that is itself a symbolic link is followed once, here; every link below it is
/// still refused by the store reader (R1436). A dangling root link is kept as written, so a
/// lookup through it is E020 naming the link.
fn resolved(path: PathBuf) -> PathBuf {
    match std::fs::symlink_metadata(&path) {
        Ok(meta) if meta.file_type().is_symlink() => std::fs::canonicalize(&path).unwrap_or(path),
        _ => path,
    }
}

/// The store directories of the workspace at `root` in lookup order, the configured `store`
/// (R943) standing in for `.yan/store`. Every lookup by digest, registry archive or kept override
/// archive, searches this list, and a fetched archive is kept in its first entry (R944, R950).
pub fn workspace_roots(root: &Path) -> Vec<PathBuf> {
    roots(root, crate::registry::configured_store(root).as_deref())
}

fn hex(digest: &str) -> &str {
    digest.trim_start_matches("sha256:")
}

pub fn sha256(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// The first store holding the archive for `digest`, re-verified against it (E020 on a mismatch).
/// A copy that is present but unreadable or refused is E020 and ends the search; a later store
/// is not tried in its place (RFC 0173 D6, R1420).
pub fn find(
    roots: &[PathBuf],
    digest: &str,
) -> Result<Option<(PathBuf, Vec<u8>)>, Box<Diagnostic>> {
    let want = hex(digest);
    for r in roots {
        let rel = Path::new("archives").join(format!("{want}.zip"));
        let path = r.join(&rel);
        let bytes = match yan_rt::beneath::read_regular(r, &rel, ARCHIVE_BYTES) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => {
                let error = if std::fs::symlink_metadata(r).is_ok_and(|m| m.is_symlink()) {
                    "the store is a symbolic link to a missing directory".to_owned()
                } else {
                    format!("{}: {e}", path.display())
                };
                return Err(fail(
                    "E020",
                    yan_diag::message(
                        "E020.store_io",
                        &[("store", &r.display().to_string()), ("error", &error)],
                    ),
                ));
            }
        };
        if sha256(&bytes) != want {
            return Err(fail(
                "E020",
                yan_diag::message(
                    "E020.file_hash",
                    &[("path", &path.display().to_string()), ("want", want)],
                ),
            ));
        }
        return Ok(Some((r.clone(), bytes)));
    }
    Ok(None)
}

fn e022(message: String) -> Box<Diagnostic> {
    fail("E022", message)
}

fn store_io(store: &Path, error: &str) -> Box<Diagnostic> {
    fail(
        "E020",
        yan_diag::message(
            "E020.store_io",
            &[("store", &store.display().to_string()), ("error", error)],
        ),
    )
}

/// A path below a store root that is a symbolic link is refused (E020, R1436): reading or writing
/// through it would reach outside the store. Only the root itself is followed.
fn not_linked(store: &Path, path: &Path) -> Result<(), Box<Diagnostic>> {
    match std::fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => Err(store_io(
            store,
            &format!("{}: is a symbolic link", path.display()),
        )),
        _ => Ok(()),
    }
}

/// Keep `bytes` as `<store>/archives/<digest>.zip`. The archive is written to a temporary file
/// beside it and renamed into place, so another workspace sharing the store never reads part of
/// it (R944).
pub(crate) fn keep(store: &Path, digest: &str, bytes: &[u8]) -> Result<PathBuf, Box<Diagnostic>> {
    let dir = store.join("archives");
    let io = |e: io::Error| store_io(store, &e.to_string());
    not_linked(store, &dir)?;
    std::fs::create_dir_all(&dir).map_err(io)?;
    let mut tmp = tempfile::Builder::new()
        .prefix(".tmp-")
        .tempfile_in(&dir)
        .map_err(io)?;
    tmp.write_all(bytes)
        .and_then(|()| tmp.as_file().sync_all())
        .map_err(io)?;
    let path = dir.join(format!("{}.zip", hex(digest)));
    tmp.persist(&path).map_err(|e| io(e.error))?;
    Ok(path)
}

/// Unpack `bytes` into `<store>/src/<digest>`, through a temporary directory and a rename.
/// Rejects links, absolute and `..` paths and duplicate paths (E022).
pub fn unpack(store: &Path, digest: &str, bytes: &[u8]) -> Result<PathBuf, Box<Diagnostic>> {
    unpack_with_limits(store, digest, bytes, MEMBER_BYTES, EXPANDED_BYTES)
}

fn unpack_with_limits(
    store: &Path,
    digest: &str,
    bytes: &[u8],
    member: u64,
    total: u64,
) -> Result<PathBuf, Box<Diagnostic>> {
    let src = store.join("src");
    let dest = src.join(hex(digest));
    not_linked(store, &src)?;
    not_linked(store, &dest)?;
    let mut zip = zip::ZipArchive::new(std::io::Cursor::new(bytes)).map_err(|e| {
        e022(yan_diag::message(
            "E022.unreadable",
            &[("digest", hex(digest)), ("error", &e.to_string())],
        ))
    })?;
    // The reader collapses entries that share a name, so compare with the declared count.
    if declared_entries(bytes).is_some_and(|n| n != zip.len()) {
        return Err(e022(yan_diag::message(
            "E022.duplicate",
            &[("digest", hex(digest))],
        )));
    }
    // A tree unpacked earlier is used only while it still holds exactly the archive's files, so
    // an edited `src/<digest>` cannot stand in for the archive the digest names.
    if dest.is_dir() {
        return if tree_matches(&mut zip, &dest, member, total)? {
            Ok(dest)
        } else {
            Err(fail(
                "E020",
                yan_diag::message(
                    "E020.unpacked",
                    &[
                        ("path", &dest.display().to_string()),
                        ("digest", hex(digest)),
                    ],
                ),
            ))
        };
    }
    let tmp = store
        .join("src")
        .join(format!(".tmp-{}-{}", hex(digest), std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    let io = |e: std::io::Error| {
        fail(
            "E020",
            yan_diag::message(
                "E020.store_io",
                &[
                    ("store", &store.display().to_string()),
                    ("error", &e.to_string()),
                ],
            ),
        )
    };
    std::fs::create_dir_all(&tmp).map_err(io)?;
    let result = extract(&mut zip, &tmp, member, total).and_then(|()| {
        match std::fs::rename(&tmp, &dest) {
            // A concurrent unpack of the same digest produced identical content.
            Err(_) if dest.is_dir() => std::fs::remove_dir_all(&tmp).map_err(io),
            r => r.map_err(io),
        }
    });
    if result.is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    result.map(|()| dest)
}

/// Whether `dir` holds exactly the files of the archive, byte for byte.
fn tree_matches(
    zip: &mut zip::ZipArchive<std::io::Cursor<&[u8]>>,
    dir: &Path,
    member: u64,
    mut left: u64,
) -> Result<bool, Box<Diagnostic>> {
    fn count_files(dir: &Path, max: usize) -> io::Result<usize> {
        let mut dirs = vec![dir.to_owned()];
        let mut n = 0;
        while let Some(dir) = dirs.pop() {
            for e in std::fs::read_dir(dir)? {
                let e = e?;
                let ty = e.file_type()?;
                if ty.is_dir() {
                    dirs.push(e.path());
                } else {
                    n += 1;
                    if !ty.is_file() || n > max {
                        return Ok(max + 1);
                    }
                }
            }
        }
        Ok(n)
    }
    let mut archived = 0;
    let mut seen = HashSet::new();
    for i in 0..zip.len() {
        let mut f = entry(zip, i)?;
        let name = checked_name(&f, &mut seen)?;
        if f.is_dir() {
            continue;
        }
        archived += 1;
        let Ok(mut disk) = yan_rt::beneath::open_regular(dir, Path::new(&name)) else {
            return Ok(false);
        };
        let mut equal = true;
        let mut actual = [0; 8192];
        stream(&mut f, &name, member, &mut left, |data| {
            if equal {
                equal = disk.read_exact(&mut actual[..data.len()]).is_ok()
                    && data == &actual[..data.len()];
            }
            Ok(())
        })?;
        if !equal || !matches!(disk.read(&mut actual[..1]), Ok(0)) {
            return Ok(false);
        }
    }
    Ok(count_files(dir, archived).is_ok_and(|n| n == archived))
}

fn entry<'a, 'b>(
    zip: &'a mut zip::ZipArchive<io::Cursor<&'b [u8]>>,
    index: usize,
) -> Result<zip::read::ZipFile<'a, io::Cursor<&'b [u8]>>, Box<Diagnostic>> {
    zip.by_index(index).map_err(|e| {
        e022(yan_diag::message(
            "E022.entry",
            &[("index", &index.to_string()), ("error", &e.to_string())],
        ))
    })
}

fn checked_name<R: Read>(
    f: &zip::read::ZipFile<'_, R>,
    seen: &mut HashSet<String>,
) -> Result<String, Box<Diagnostic>> {
    let name = String::from_utf8_lossy(f.name_raw()).into_owned();
    if f.unix_mode().is_some_and(|m| m & 0o170000 == 0o120000) {
        return Err(e022(yan_diag::message("E022.link", &[("name", &name)])));
    }
    if name.starts_with('/')
        || name.contains('\\')
        || Path::new(&name)
            .components()
            .any(|c| !matches!(c, std::path::Component::Normal(_)))
    {
        return Err(e022(yan_diag::message("E022.path", &[("name", &name)])));
    }
    if !seen.insert(name.trim_end_matches('/').to_owned()) {
        return Err(e022(yan_diag::message("E022.twice", &[("name", &name)])));
    }
    Ok(name)
}

fn entry_io(name: &str, error: &io::Error) -> Box<Diagnostic> {
    e022(yan_diag::message(
        "E022.entry_io",
        &[("name", name), ("error", &error.to_string())],
    ))
}

fn stream<R: Read>(
    f: &mut zip::read::ZipFile<'_, R>,
    name: &str,
    member: u64,
    left: &mut u64,
    mut output: impl FnMut(&[u8]) -> io::Result<()>,
) -> Result<(), Box<Diagnostic>> {
    let limit = member.min(*left);
    let too_large = || {
        entry_io(
            name,
            &io::Error::other(format!("expanded entry exceeds {limit} bytes")),
        )
    };
    if f.size() > limit {
        return Err(too_large());
    }
    let mut count = 0;
    let mut buf = [0; 8192];
    loop {
        let ask = (limit - count + 1).min(buf.len() as u64) as usize;
        let n = f.read(&mut buf[..ask]).map_err(|e| entry_io(name, &e))?;
        if n == 0 {
            *left -= count;
            return Ok(());
        }
        count += n as u64;
        if count > limit {
            return Err(too_large());
        }
        output(&buf[..n]).map_err(|e| entry_io(name, &e))?;
    }
}

/// The entry count in the end-of-central-directory record (`None` for zip64 or no record).
fn declared_entries(bytes: &[u8]) -> Option<usize> {
    let at = bytes
        .windows(4)
        .rposition(|w| w == [0x50, 0x4b, 0x05, 0x06])?;
    let n = u16::from_le_bytes(bytes.get(at + 10..at + 12)?.try_into().ok()?);
    (n != u16::MAX).then_some(usize::from(n))
}

fn extract(
    zip: &mut zip::ZipArchive<io::Cursor<&[u8]>>,
    into: &Path,
    member: u64,
    mut left: u64,
) -> Result<(), Box<Diagnostic>> {
    let mut seen = HashSet::new();
    for i in 0..zip.len() {
        let mut f = entry(zip, i)?;
        let name = checked_name(&f, &mut seen)?;
        let out = into.join(&name);
        let io = |e| entry_io(&name, &e);
        if f.is_dir() {
            std::fs::create_dir_all(&out).map_err(io)?;
            continue;
        }
        if let Some(parent) = out.parent() {
            std::fs::create_dir_all(parent).map_err(io)?;
        }
        let mut file = std::fs::File::create(&out).map_err(io)?;
        stream(&mut f, &name, member, &mut left, |data| {
            file.write_all(data)
        })?;
    }
    Ok(())
}

/// The unpacked source for `digest`: the archive is found, re-verified and unpacked on first use.
pub fn source(roots: &[PathBuf], digest: &str) -> Result<Option<PathBuf>, Box<Diagnostic>> {
    let Some((store, bytes)) = find(roots, digest)? else {
        return Ok(None);
    };
    unpack(&store, digest, &bytes).map(Some)
}

#[cfg(test)]
pub(crate) mod tests {
    use std::io::Write;

    use super::*;

    /// The store's archive limit is the one 19.3 gives index archives.
    #[test]
    fn the_archive_limit_is_the_spec_limit() {
        let spec = include_str!("../../../spec/19-packages-registry-and-supply-chain.md");
        assert!(spec.contains("archives to 256 MiB"));
        assert_eq!(ARCHIVE_BYTES, 256 << 20);
    }

    pub(crate) fn zip_of(entries: &[(&str, &[u8])]) -> Vec<u8> {
        let mut w = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
        for (n, b) in entries {
            w.start_file(*n, zip::write::SimpleFileOptions::default())
                .unwrap();
            w.write_all(b).unwrap();
        }
        w.finish().unwrap().into_inner()
    }

    fn tmp(tag: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("yan-store-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).unwrap();
        d
    }

    fn put(store: &Path, bytes: &[u8]) -> String {
        let d = sha256(bytes);
        std::fs::create_dir_all(store.join("archives")).unwrap();
        std::fs::write(store.join("archives").join(format!("{d}.zip")), bytes).unwrap();
        format!("sha256:{d}")
    }

    /// A kept archive is renamed into place whole, leaving no temporary file beside it (R944).
    #[test]
    fn keep_publishes_the_whole_archive() {
        let root = tempfile::tempdir().unwrap();
        let bytes = zip_of(&[("a", b"b")]);
        let digest = sha256(&bytes);
        let path = keep(root.path(), &digest, &bytes).unwrap();
        assert_eq!(std::fs::read(&path).unwrap(), bytes);
        let names: Vec<_> = std::fs::read_dir(root.path().join("archives"))
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(names, [std::ffi::OsString::from(format!("{digest}.zip"))]);
    }

    /// A store's `archives` or `src` directory that is a link is refused (E020, R1436), so neither
    /// a kept archive nor an unpacked tree is written outside the store.
    #[cfg(unix)]
    #[test]
    fn a_linked_store_directory_is_not_written_through() {
        let root = tempfile::tempdir().unwrap();
        let store = root.path().join("store");
        let outside = root.path().join("outside");
        std::fs::create_dir_all(&store).unwrap();
        std::fs::create_dir_all(&outside).unwrap();
        let bytes = zip_of(&[("a", b"b")]);
        let digest = sha256(&bytes);
        std::os::unix::fs::symlink(&outside, store.join("archives")).unwrap();
        assert_eq!(keep(&store, &digest, &bytes).unwrap_err().code, "E020");
        std::os::unix::fs::symlink(&outside, store.join("src")).unwrap();
        assert_eq!(unpack(&store, &digest, &bytes).unwrap_err().code, "E020");
        assert_eq!(std::fs::read_dir(&outside).unwrap().count(), 0);
        // An unpacked tree that is itself a link is refused too, even when it matches.
        let other = root.path().join("other");
        std::fs::create_dir_all(other.join("src")).unwrap();
        std::fs::remove_file(store.join("src")).unwrap();
        std::fs::create_dir_all(store.join("src")).unwrap();
        unpack(&other, &digest, &bytes).unwrap();
        std::os::unix::fs::symlink(
            other.join("src").join(&digest),
            store.join("src").join(&digest),
        )
        .unwrap();
        assert_eq!(unpack(&store, &digest, &bytes).unwrap_err().code, "E020");
    }

    #[cfg(unix)]
    #[test]
    fn cached_archive_requires_a_regular_file_and_bounds_reads() {
        let root = tempfile::tempdir().unwrap();
        let store = root.path().to_owned();
        let bytes = zip_of(&[("a", b"b")]);
        let digest = put(&store, &bytes);
        let path = store.join("archives").join(format!("{}.zip", hex(&digest)));
        let sibling = store.join("other.zip");
        std::fs::rename(&path, &sibling).unwrap();
        std::os::unix::fs::symlink(&sibling, &path).unwrap();
        assert_eq!(
            find(std::slice::from_ref(&store), &digest)
                .unwrap_err()
                .code,
            "E020"
        );
        std::fs::remove_file(&path).unwrap();
        std::fs::rename(sibling, &path).unwrap();
        std::fs::OpenOptions::new()
            .write(true)
            .open(path)
            .unwrap()
            .set_len(ARCHIVE_BYTES + 1)
            .unwrap();
        assert_eq!(find(&[store], &digest).unwrap_err().code, "E020");
    }

    /// A store root that is a symbolic link is followed; a dangling one is E020 naming the link
    /// (R1436).
    #[cfg(unix)]
    #[test]
    fn a_linked_store_root_is_followed() {
        let dir = tempfile::tempdir().unwrap();
        let bytes = zip_of(&[("a", b"x")]);
        let digest = put(&dir.path().join("elsewhere"), &bytes);
        std::fs::create_dir(dir.path().join(".yan")).unwrap();
        let link = dir.path().join(".yan/store");
        std::os::unix::fs::symlink("../elsewhere", &link).unwrap();
        let roots = roots(dir.path(), None);
        let src = source(&roots, &digest).unwrap().unwrap();
        assert_eq!(std::fs::read(src.join("a")).unwrap(), b"x");
        std::fs::remove_dir_all(dir.path().join("elsewhere")).unwrap();
        let err = find(&super::roots(dir.path(), None), &digest).unwrap_err();
        assert_eq!(err.code, "E020");
        assert!(
            err.message.contains(&link.display().to_string()),
            "{}",
            err.message
        );
        assert!(err.message.contains("symbolic link"), "{}", err.message);
    }

    #[test]
    fn applies_expansion_limits_to_new_and_existing_trees() {
        let root = tempfile::tempdir().unwrap();
        let bytes = zip_of(&[("a", b"abc"), ("b", b"def")]);
        let digest = sha256(&bytes);
        let unpack =
            |member, total| unpack_with_limits(root.path(), &digest, &bytes, member, total);
        for (member, total) in [(2, 6), (3, 5)] {
            assert_eq!(unpack(member, total).unwrap_err().code, "E022");
            assert_eq!(root.path().join("src").read_dir().unwrap().count(), 0);
        }
        let path = unpack(3, 6).unwrap();
        assert_eq!(std::fs::read(path.join("b")).unwrap(), b"def");
        assert_eq!(unpack(2, 6).unwrap_err().code, "E022");
        assert_eq!(unpack(3, 5).unwrap_err().code, "E022");
    }

    #[test]
    fn unpacks_by_digest_and_prefers_the_workspace_store() {
        let dir = tmp("ok");
        let bytes = zip_of(&[("a/b.txt", b"hi")]);
        let digest = put(&dir.join("vendor"), &bytes);
        let roots = roots(&dir, None);
        let src = source(&roots, &digest).unwrap().unwrap();
        assert_eq!(src, dir.join("vendor/src").join(hex(&digest)));
        assert_eq!(std::fs::read(src.join("a/b.txt")).unwrap(), b"hi");
    }

    /// A copy that is present but refused stops the search with E020: the valid copy in a later
    /// store is not tried in its place (RFC 0173 D6, R1420).
    #[test]
    fn a_refused_earlier_copy_stops_the_search() {
        let dir = tempfile::tempdir().unwrap();
        let bytes = zip_of(&[("a", b"x")]);
        let digest = put(&dir.path().join("vendor"), &bytes);
        let earlier = dir
            .path()
            .join(".yan/store/archives")
            .join(format!("{}.zip", hex(&digest)));
        std::fs::create_dir_all(&earlier).unwrap();
        let roots = roots(dir.path(), None);
        let err = find(&roots, &digest).unwrap_err();
        assert_eq!(err.code, "E020");
        assert!(err.message.contains(".yan/store"), "{}", err.message);
        assert_eq!(source(&roots, &digest).unwrap_err().code, "E020");
        assert!(!dir.path().join("vendor/src").exists());
        std::fs::remove_dir(&earlier).unwrap();
        assert!(find(&roots, &digest).unwrap().is_some());
    }

    #[test]
    fn a_corrupt_archive_is_refused() {
        let dir = tmp("corrupt");
        let digest = put(&dir.join(".yan/store"), &zip_of(&[("a", b"x")]));
        let path = dir
            .join(".yan/store/archives")
            .join(format!("{}.zip", hex(&digest)));
        std::fs::write(path, b"junk").unwrap();
        assert_eq!(find(&roots(&dir, None), &digest).unwrap_err().code, "E020");
    }

    #[test]
    fn unsafe_entries_are_e022() {
        for name in ["../x", "/x", "a/../x"] {
            let dir = tmp("unsafe");
            let digest = put(&dir.join(".yan/store"), &zip_of(&[(name, b"x")]));
            let err = source(&roots(&dir, None), &digest).unwrap_err();
            assert_eq!(err.code, "E022", "{name}");
            assert!(!dir.join("outside").exists());
        }
    }

    #[test]
    fn duplicate_paths_are_e022() {
        let dir = tmp("dup");
        // The writer refuses duplicate names; rename one entry in the bytes (names are not checksummed).
        let mut bytes = zip_of(&[("ab", b"1"), ("ac", b"2")]);
        for i in 0..bytes.len() - 1 {
            if &bytes[i..i + 2] == b"ac" {
                bytes[i + 1] = b'b';
            }
        }
        let digest = put(&dir.join(".yan/store"), &bytes);
        assert_eq!(
            source(&roots(&dir, None), &digest).unwrap_err().code,
            "E022"
        );
    }

    #[test]
    fn symlinks_are_e022() {
        let dir = tmp("link");
        let mut w = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
        w.add_symlink("l", "/etc/passwd", zip::write::SimpleFileOptions::default())
            .unwrap();
        let bytes = w.finish().unwrap().into_inner();
        let digest = put(&dir.join(".yan/store"), &bytes);
        assert_eq!(
            source(&roots(&dir, None), &digest).unwrap_err().code,
            "E022"
        );
        assert!(!dir.join(".yan/store/src").join(hex(&digest)).exists());
    }
}
