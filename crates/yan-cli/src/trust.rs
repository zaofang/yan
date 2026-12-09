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

fn read(store: &Path) -> Result<String, String> {
    let text = match std::fs::read_to_string(store) {
        Ok(text) => text,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(String::new()),
        Err(e) => return Err(format!("{}: {e}", store.display())),
    };
    for (i, line) in text.split_terminator('\n').enumerate() {
        path_line(Path::new(line)).map_err(|e| format!("{}:{}: {e}", store.display(), i + 1))?;
    }
    Ok(text)
}

pub fn is_trusted(dir: &Path) -> Result<bool, String> {
    let dir = canonical(dir)?;
    path_line(&dir)?;
    let Some(store) = store() else {
        return Ok(false);
    };
    Ok(read(&store)?
        .split_terminator('\n')
        .any(|line| dir.starts_with(line)))
}

/// Records `dir` as trusted; its canonical path.
pub fn add(dir: &Path) -> Result<PathBuf, String> {
    let dir = canonical(dir)?;
    let line = path_line(&dir)?;
    let store = store().ok_or("no home directory to record trust in; set YAN_HOME")?;
    let mut text = read(&store)?;
    if !text.split_terminator('\n').any(|l| Path::new(l) == dir) {
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        text.push_str(line);
        text.push('\n');
        if let Some(parent) = store.parent() {
            std::fs::create_dir_all(parent).map_err(|e| format!("{}: {e}", parent.display()))?;
        }
        std::fs::write(&store, text).map_err(|e| format!("{}: {e}", store.display()))?;
    }
    Ok(dir)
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
}
