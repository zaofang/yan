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

/// What the link of a program made for a profile takes besides: only code that never ran is cold (RFC 0277 D4), as the
/// generator tells LLVM too.
pub const NEVER_RAN_IS_COLD: &str = "-Wl,-mllvm,-profile-summary-cold-count=0";

/// What the link of a program that counts takes besides: LLVM's runtime, which writes the profile.
pub fn counting_runtime() -> Result<Vec<OsString>, String> {
    let runtime = generator()
        .map(|g| g.with_file_name("libyan_profile.a"))
        .filter(|f| f.is_file())
        .ok_or("libyan_profile.a not found beside the yan executable")?;
    // Nothing in the program names the part that writes as it ends.
    Ok(vec!["-Wl,-u,__llvm_profile_runtime".into(), runtime.into()])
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

/// What [`object`] makes.
pub enum How<'a> {
    Object,
    /// Bitcode, for a link with [`Lto`].
    Bitcode,
    /// Bitcode of a program that counts what runs (RFC 0277).
    Counting,
    /// Bitcode made for what this profile says runs most.
    Profiled(&'a [u8]),
}

/// The object of `mir`, or for a link with [`Lto`] its bitcode, made by `generator` inside `root`.
/// `files` has the source and then, for each function, the file of the module it was copied from,
/// which its lines are in (18.7). An error is what the generator said: a construct it does not
/// translate yet, by name, or what LLVM found wrong.
pub fn object(
    generator: &Path,
    mir: &str,
    files: &[Option<PathBuf>],
    how: How,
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
    let name = match how {
        How::Object => "llvm.o",
        _ => "llvm.bc",
    };
    let option = match how {
        How::Object | How::Bitcode => None,
        How::Counting => Some("--count"),
        How::Profiled(data) => {
            let at = root.join("program.yprof");
            std::fs::write(&at, data).map_err(|e| of(e, &at))?;
            Some("--profile=program.yprof")
        }
    };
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
        .args(option)
        .output()
        .map_err(|e| of(e, generator))?;
    if !run.status.success() {
        let said = String::from_utf8_lossy(&run.stderr);
        return Err(format!("{} in release code", said.trim_end()));
    }
    // What a generator that worked has to say, such as its `YAN_REPORT_LIVE` line.
    let (stale, rest) = changed_functions(&String::from_utf8_lossy(&run.stderr));
    eprint!("{rest}");
    if !stale.is_empty() {
        let them = stale.join(", ");
        eprintln!("yan: the profile is of an older program, and these changed since: {them}");
    }
    std::fs::read(&made).map_err(|e| of(e, &made))
}

/// The functions that LLVM says are not as the profile has them, and the other lines. LLVM makes
/// such a function as if the profile said nothing of it.
fn changed_functions(said: &str) -> (Vec<String>, String) {
    let mut out = Vec::new();
    let mut rest = String::new();
    for line in said.split_inclusive('\n') {
        match line.split_once("(hash mismatch) ") {
            Some((_, of)) => {
                let name = of.split(' ').next().unwrap_or(of);
                // The generator puts `yan.` and a number before each name.
                out.push(name.splitn(3, '.').last().unwrap_or(name).to_owned());
            }
            None => rest += line,
        }
    }
    (out, rest)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_that_changed_since_the_profile_is_named_as_the_source_has_it() {
        let said = "live: 0\nwarning: yan: function control flow change detected (hash mismatch) \
                    yan.1.a.b.f Hash = 95820317749993679 up to 1000 count discarded\n";
        let (changed, rest) = changed_functions(said);
        assert_eq!(
            (changed, rest.as_str()),
            (vec!["a.b.f".into()], "live: 0\n")
        );
    }
}
