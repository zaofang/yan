//! The LLVM generator (RFC 0242, R1049) as `yan build --release` runs it: a program of its own,
//! `yan-cg-llvm`, which lies beside `yan` with the LLVM it loads and turns MIR text into an object.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::Command;

use yan_core::target::Target;

/// The generator beside the resolved `yan` executable. A `yan` without one has no LLVM.
pub fn generator() -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?.canonicalize().ok()?;
    let found = exe.with_file_name("yan-cg-llvm");
    found.is_file().then_some(found)
}

/// What a release build links besides the program: the runtime as bitcode, and the linker that
/// optimizes both together (RFC 0242 D3, D6).
pub struct Lto {
    pub runtime: PathBuf,
    /// The directory with `ld.lld`.
    pub linker: PathBuf,
    /// Where lld keeps the code of a module whose inputs it has seen, by their hash: most of the
    /// runtime's, for any program. A user without a cache directory has none.
    pub cache: Option<PathBuf>,
}

impl Lto {
    /// The arguments of `cc` for the link. How lld splits the work depends on the modules and
    /// never on the number of threads.
    pub fn arguments(&self) -> Vec<OsString> {
        let mut dir = OsString::from("-B");
        dir.push(&self.linker);
        let fixed = ["-fuse-ld=lld", "-Wl,--lto-O3", "-Wl,--gc-sections"];
        let mut out: Vec<_> = std::iter::once(dir).chain(fixed.map(Into::into)).collect();
        if let Some(cache) = &self.cache {
            let mut at = OsString::from("-Wl,--thinlto-cache-dir=");
            at.push(cache);
            out.push(at);
            out.push("-Wl,--thinlto-cache-policy=prune_after=720h:cache_size_bytes=1g".into());
        }
        out
    }
}

/// The parts that lie beside `generator`. LLVM's pass that writes the summary for the linker is
/// for ELF, so there are none on macOS, where the runtime stays object code. A `fresh` link reads
/// nothing of an earlier one.
pub fn lto(generator: &Path, fresh: bool) -> Result<Option<Lto>, String> {
    if cfg!(target_os = "macos") {
        return Ok(None);
    }
    let beside = |name: &str| {
        let file = generator.with_file_name(name);
        let missing = || format!("{name} not found beside the yan executable");
        file.is_file().then_some(file).ok_or_else(missing)
    };
    let runtime = beside("libyan_rt_lto.a")?;
    let linker = beside("ld.lld")?.with_file_name("");
    let cache = crate::store::user_cache()
        .filter(|_| !fresh)
        .map(|c| c.join("lto"))
        .filter(|c| takes_files(c));
    Ok(Some(Lto {
        runtime,
        linker,
        cache,
    }))
}

/// Whether lld can keep its cache in `dir`. It fails where it cannot, and a build in a sandbox
/// with no home to write to needs no cache.
fn takes_files(dir: &Path) -> bool {
    std::fs::create_dir_all(dir).is_ok() && tempfile::tempfile_in(dir).is_ok()
}

/// The name LLVM has for what this process compiles for.
fn target() -> String {
    let target = Target::current();
    if let Some(bare) = &target.freestanding {
        return bare.llvm.clone();
    }
    if !target.is_host() {
        return target.name.clone();
    }
    let system = if cfg!(target_os = "macos") {
        "apple-darwin"
    } else {
        "unknown-linux-gnu"
    };
    format!("{}-{system}", std::env::consts::ARCH)
}

/// The object of `mir`, or for a link with [`Lto`] its bitcode, made by `generator` inside `root`.
/// `files` has the source and then, for each function, the file of the module it was copied from,
/// which its lines are in (18.7). An error is what the generator said: a construct it does not
/// translate yet, by name, or what LLVM found wrong.
pub fn object(
    generator: &Path,
    mir: &str,
    files: &[Option<PathBuf>],
    lto: bool,
    root: &Path,
) -> Result<Vec<u8>, String> {
    let of = |e: std::io::Error, p: &Path| format!("{}: {e}", p.display());
    let text = root.join("program.mir");
    std::fs::write(&text, mir).map_err(|e| of(e, &text))?;
    let mut names = String::new();
    for f in files {
        names.extend(f.iter().map(|p| p.to_string_lossy()));
        names.push('\0');
    }
    let listed = root.join("program.files");
    std::fs::write(&listed, names).map_err(|e| of(e, &listed))?;
    let name = if lto { "llvm.bc" } else { "llvm.o" };
    let made = root.join(name);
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
        .args(["program.mir", name, &target(), "program.files"])
        .output()
        .map_err(|e| of(e, generator))?;
    if !run.status.success() {
        let said = String::from_utf8_lossy(&run.stderr);
        return Err(format!("{} in release code", said.trim_end()));
    }
    // What a generator that worked has to say, such as its `YAN_REPORT_LIVE` line.
    eprint!("{}", String::from_utf8_lossy(&run.stderr));
    std::fs::read(&made).map_err(|e| of(e, &made))
}
