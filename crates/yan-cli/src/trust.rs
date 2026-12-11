//! `yan trust` (21.4, R676): the directories whose code `yan mcp` may run. The record is one
//! canonical path per line in `$YAN_HOME/trusted`, else `$XDG_CONFIG_HOME/yan/trusted`, else
//! `~/.config/yan/trusted`; a trusted directory covers everything beneath it.

use std::path::{Path, PathBuf};

fn store() -> Option<PathBuf> {
    let var = |k| {
        std::env::var_os(k)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    };
    var("YAN_HOME")
        .or_else(|| var("XDG_CONFIG_HOME").map(|c| c.join("yan")))
        .or_else(|| var("HOME").map(|h| h.join(".config/yan")))
        .map(|d| d.join("trusted"))
}

fn canonical(dir: &Path) -> Result<PathBuf, String> {
    dir.canonicalize()
        .map_err(|e| format!("{}: {e}", dir.display()))
}

fn path_line(path: &Path) -> Result<&str, String> {
    let line = path.to_str().ok_or("trusted path is not UTF-8")?;
    if line.contains(['\n', '\r']) || !path.is_absolute() {
        return Err(format!(
            "trusted path must be absolute and contain no line breaks: {line:?}"
        ));
    }
    Ok(line)
}

/// The recorded paths, each checked. A line ends at `\n`, or at `\r\n` as written by editors
/// on Windows: a valid path holds no line break, so the `\r` is dropped only after the line it
/// ends is known, and any other `\r` still makes the record invalid.
fn read(store: &Path) -> Result<Vec<String>, String> {
    let text = match std::fs::read_to_string(store) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", store.display())),
    };
    let mut lines = Vec::new();
    for (i, line) in text.split_inclusive('\n').enumerate() {
        let line = line
            .strip_suffix("\r\n")
            .or_else(|| line.strip_suffix('\n'))
            .unwrap_or(line);
        path_line(Path::new(line)).map_err(|e| format!("{}:{}: {e}", store.display(), i + 1))?;
        lines.push(line.to_owned());
    }
    Ok(lines)
}

pub fn is_trusted(dir: &Path) -> Result<bool, String> {
    let dir = canonical(dir)?;
    path_line(&dir)?;
    let Some(store) = store() else {
        return Ok(false);
    };
    Ok(read(&store)?.iter().any(|line| dir.starts_with(line)))
}

/// Records `dir` as trusted; its canonical path. The record is rewritten with `\n` line ends.
pub fn add(dir: &Path) -> Result<PathBuf, String> {
    let dir = canonical(dir)?;
    let line = path_line(&dir)?;
    let store = store().ok_or("no home directory to record trust in; set YAN_HOME")?;
    add_in(&store, &dir, line)?;
    Ok(dir)
}

fn add_in(store: &Path, dir: &Path, line: &str) -> Result<(), String> {
    let mut lines = read(store)?;
    if !lines.iter().any(|l| Path::new(l) == dir) {
        lines.push(line.to_owned());
    }
    let mut text = lines.join("\n");
    text.push('\n');
    if std::fs::read_to_string(store).ok().as_deref() != Some(text.as_str()) {
        if let Some(parent) = store.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(store, text).map_err(|e| format!("{}: {e}", store.display()))?;
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn line_breaks_in_trust_paths_and_invalid_store_records_are_rejected() {
        for sep in ['\n', '\r'] {
            let dir = tempfile::tempdir().unwrap();
            let path = dir.path().join(format!("before{sep}after"));
            std::fs::create_dir(&path).unwrap();
            assert!(add(&path).unwrap_err().contains("line breaks"));
            assert!(is_trusted(&path).unwrap_err().contains("line breaks"));
            let store = dir.path().join("trusted");
            std::fs::write(&store, format!("{}{sep}after\n", dir.path().display())).unwrap();
            assert!(read(&store).is_err());
            std::fs::write(&store, format!("{}\n\n", dir.path().display())).unwrap();
            assert!(read(&store).is_err());
        }
    }

    #[test]
    fn crlf_line_ends_are_read_after_each_entry_is_checked() {
        let dir = tempfile::tempdir().unwrap();
        let (a, b) = (dir.path().join("a"), dir.path().join("b"));
        let store = dir.path().join("trusted");
        std::fs::write(&store, format!("{}\r\n{}\r\n", a.display(), b.display())).unwrap();
        assert_eq!(
            read(&store).unwrap(),
            [a.display().to_string(), b.display().to_string()]
        );
        // A bare carriage return, or one ending the file without a line feed, is not a line end.
        for text in [
            format!("{}\r{}\n", a.display(), b.display()),
            format!("{}\r\n\r\n", a.display()),
            format!("{}\r", a.display()),
        ] {
            std::fs::write(&store, text).unwrap();
            assert!(read(&store).is_err());
        }
    }

    #[test]
    fn adding_an_already_trusted_directory_rewrites_crlf_line_ends() {
        let dir = tempfile::tempdir().unwrap();
        let a = dir.path().join("a");
        let store = dir.path().join("trusted");
        std::fs::write(&store, format!("{}\r\n", a.display())).unwrap();
        add_in(&store, &a, a.to_str().unwrap()).unwrap();
        assert_eq!(
            std::fs::read_to_string(&store).unwrap(),
            format!("{}\n", a.display())
        );
    }
}
