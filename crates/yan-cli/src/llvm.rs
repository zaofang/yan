//! The LLVM generator (RFC 0242, R1049) as `yan build --release` runs it: a program of its own,
//! `yan-cg-llvm`, which lies beside `yan` with the LLVM it loads and turns MIR text into an object.

use std::path::{Path, PathBuf};
use std::process::Command;

/// The generator beside the resolved `yan` executable. A `yan` without one has no LLVM.
pub fn generator() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let found = exe.with_file_name("yan-cg-llvm");
    found.is_file().then_some(found)
}

/// The name LLVM has for the machine `yan` runs on.
fn host() -> String {
    let system = if cfg!(target_os = "macos") {
        "apple-darwin"
    } else {
        "unknown-linux-gnu"
    };
    format!("{}-{system}", std::env::consts::ARCH)
}

/// The object of `mir`, made by `generator` inside `root`. An error is what the generator said:
/// a construct it does not translate yet, by name, or what LLVM found wrong.
pub fn object(generator: &Path, mir: &str, root: &Path) -> Result<Vec<u8>, String> {
    let of = |e: std::io::Error, p: &Path| format!("{}: {e}", p.display());
    let text = root.join("program.mir");
    std::fs::write(&text, mir).map_err(|e| of(e, &text))?;
    let made = root.join("llvm.o");
    let search = if cfg!(target_os = "macos") {
        "DYLD_LIBRARY_PATH"
    } else {
        "LD_LIBRARY_PATH"
    };
    let beside = generator.parent().unwrap_or(Path::new("."));
    let paths = std::env::var_os(search).unwrap_or_default();
    let paths = std::iter::once(beside.to_path_buf()).chain(std::env::split_paths(&paths));
    let paths = std::env::join_paths(paths).map_err(|e| format!("{search}: {e}"))?;
    let run = Command::new(generator)
        .current_dir(root)
        .env(search, paths)
        .args(["program.mir", "llvm.o", &host()])
        .output()
        .map_err(|e| of(e, generator))?;
    if !run.status.success() {
        let said = String::from_utf8_lossy(&run.stderr);
        return Err(format!("{} in release code", said.trim_end()));
    }
    std::fs::read(&made).map_err(|e| of(e, &made))
}
