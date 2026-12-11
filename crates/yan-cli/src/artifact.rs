//! Confined host access to artifacts under the package root.

use std::ffi::OsString;
use std::io::{self, Write};
use std::path::Path;

use yan_rt::beneath::{self, ArtifactKind};

fn relative<'a>(root: &Path, file: &'a Path) -> io::Result<&'a Path> {
    file.strip_prefix(root).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "artifact is outside the package",
        )
    })
}

/// Append to the artifact, or replace it whole so an interrupted write leaves the old file.
fn save(root: &Path, file: &Path, bytes: &[u8], append: bool) -> Result<(), String> {
    relative(root, file)
        .and_then(|path| match append {
            true => beneath::open_artifact(root, path, true).and_then(|mut f| f.write_all(bytes)),
            false => beneath::replace_artifact(root, path, |f| f.write_all(bytes)),
        })
        .map_err(|e| format!("{}: {e}", file.display()))
}

pub fn write(root: &Path, file: &Path, text: &str) -> Result<(), String> {
    write_bytes(root, file, text.as_bytes())
}

pub fn write_bytes(root: &Path, file: &Path, bytes: &[u8]) -> Result<(), String> {
    save(root, file, bytes, false)
}

fn optional<T>(file: &Path, result: io::Result<T>) -> Result<Option<T>, String> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("{}: {e}", file.display())),
    }
}

pub fn read(root: &Path, file: &Path) -> Result<Option<Vec<u8>>, String> {
    optional(
        file,
        relative(root, file).and_then(|path| beneath::read_artifact(root, path)),
    )
}

pub fn read_text(root: &Path, file: &Path) -> Result<Option<String>, String> {
    read(root, file)?
        .map(String::from_utf8)
        .transpose()
        .map_err(|e| format!("{}: {e}", file.display()))
}

pub fn list(root: &Path, dir: &Path) -> Result<Vec<(OsString, ArtifactKind)>, String> {
    let mut entries = optional(
        dir,
        relative(root, dir).and_then(|path| beneath::list_artifacts(root, path)),
    )?
    .unwrap_or_default();
    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    Ok(entries)
}

pub fn append(root: &Path, file: &Path, text: &str) -> Result<(), String> {
    save(root, file, text.as_bytes(), true)
}

pub fn remove(root: &Path, file: &Path, missing_ok: bool) -> Result<(), String> {
    match relative(root, file).and_then(|path| beneath::remove_artifact(root, path)) {
        Err(e) if missing_ok && e.kind() == io::ErrorKind::NotFound => Ok(()),
        result => result.map_err(|e| format!("{}: {e}", file.display())),
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::{append, remove, write};
    use std::fs;
    use std::os::unix::fs::symlink;
    use std::path::Path;

    #[test]
    fn package_artifact_mutations_refuse_links() {
        let dir = std::env::temp_dir().join(format!("yan-artifact-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let root = dir.join("pkg");
        fs::create_dir_all(&root).unwrap();
        let outside = dir.join("outside");
        fs::write(&outside, "keep").unwrap();
        symlink(&dir, root.join("linked")).unwrap();
        symlink(&outside, root.join("leaf")).unwrap();
        symlink(dir.join("missing"), root.join("dangling")).unwrap();
        for path in ["linked/outside", "leaf", "dangling", "../outside"] {
            let file = root.join(path);
            assert!(write(&root, &file, "replacement").is_err(), "{path}");
            assert!(append(&root, &file, "addition").is_err(), "{path}");
            assert!(remove(&root, &file, true).is_err(), "{path}");
        }
        assert_eq!(fs::read_to_string(&outside).unwrap(), "keep");
        assert!(!dir.join("missing").exists());
        assert!(root.join("leaf").is_symlink());

        let file = root.join("reports").join("report.txt");
        write(&root, &file, "long report").unwrap();
        write(&root, &file, "ok").unwrap();
        append(&root, &file, "!").unwrap();
        assert_eq!(fs::read_to_string(&file).unwrap(), "ok!");
        remove(&root, &file, false).unwrap();
        assert!(!file.exists());
        remove(&root, &file, true).unwrap();

        // The CLI selects "." as the package root.
        assert_eq!(
            super::relative(Path::new("."), Path::new("./snapshots/m/new")).unwrap(),
            Path::new("snapshots/m/new")
        );
        fs::remove_dir_all(dir).unwrap();
    }
}
