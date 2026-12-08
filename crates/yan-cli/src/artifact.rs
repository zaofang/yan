//! Host mutations of test artifacts under the package root.

use std::io::{self, Write};
use std::path::Path;

fn relative<'a>(root: &Path, file: &'a Path) -> io::Result<&'a Path> {
    file.strip_prefix(root).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "artifact is outside the package",
        )
    })
}

fn save(root: &Path, file: &Path, text: &str, append: bool) -> Result<(), String> {
    relative(root, file)
        .and_then(|path| yan_rt::beneath::open_artifact(root, path, append))
        .and_then(|mut f| f.write_all(text.as_bytes()))
        .map_err(|e| format!("{}: {e}", file.display()))
}

pub fn write(root: &Path, file: &Path, text: &str) -> Result<(), String> {
    save(root, file, text, false)
}

pub fn append(root: &Path, file: &Path, text: &str) -> Result<(), String> {
    save(root, file, text, true)
}

pub fn remove(root: &Path, file: &Path, missing_ok: bool) -> Result<(), String> {
    match relative(root, file).and_then(|path| yan_rt::beneath::remove_artifact(root, path)) {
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
