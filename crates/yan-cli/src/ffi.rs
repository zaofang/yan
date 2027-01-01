//! `yan ffi import` (12.6): the module of a C library, written where the package has its `ffi` modules.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use yan_ffi::{Clang, Options, import};

use crate::pins::{self, Pin};

#[derive(clap::Subcommand)]
pub enum Command {
    /// Write the module of a C library from its headers, read with libclang: `ffi/NAME.yn`.
    Import {
        /// The headers whose functions, types and constants the module gets. What they include is only read.
        #[arg(required = true)]
        headers: Vec<PathBuf>,
        /// The library, which is also the name of its capability and of the module.
        #[arg(long)]
        lib: String,
        /// The name to link, where that is another one.
        #[arg(long)]
        link: Option<String>,
        /// A directory to look for included headers in.
        #[arg(short = 'I', value_name = "DIR")]
        include: Vec<PathBuf>,
        /// A macro that is defined before the headers: `NAME` or `NAME=VALUE`.
        #[arg(short = 'D', value_name = "MACRO")]
        define: Vec<String>,
        /// The file to write, in place of `ffi/NAME.yn`; `-` is standard output.
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// What the headers leave out, in place of `ffi/NAME.overlay.yag`, which is read where it exists.
        #[arg(long)]
        overlay: Option<PathBuf>,
    },
}

pub fn run(c: Command) -> ExitCode {
    let Command::Import {
        headers,
        lib,
        link,
        include,
        define,
        output,
        overlay,
    } = c;
    let to = output.unwrap_or_else(|| Path::new("ffi").join(format!("{lib}.yn")));
    let usual = Path::new("ffi").join(format!("{lib}.overlay.yag"));
    let overlay = match overlay.or_else(|| usual.exists().then_some(usual)) {
        None => None,
        Some(p) => match std::fs::read_to_string(&p) {
            Ok(text) => Some((p.display().to_string(), text)),
            Err(e) => return crate::tool_failure(&format!("{}: {e}", p.display())),
        },
    };
    let pinned = overlay
        .as_ref()
        .map(|(_, text)| pins::digest(text.as_bytes()));
    let mut digests = Vec::new();
    for h in &headers {
        match std::fs::read(h) {
            Ok(text) => digests.push((
                h.file_name()
                    .unwrap_or_default()
                    .to_string_lossy()
                    .into_owned(),
                pins::digest(&text),
            )),
            Err(e) => return crate::tool_failure(&format!("{}: {e}", h.display())),
        }
    }
    let clang = match Clang::load() {
        Ok(c) => c,
        Err(e) => return crate::tool_failure(&e),
    };
    let of = Options {
        headers,
        lib,
        link,
        include,
        define,
        overlay,
    };
    let (text, notes) = match import(&clang, &of) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("yan: {e}");
            return ExitCode::FAILURE;
        }
    };
    for n in notes {
        eprintln!("not imported: {n}");
    }
    if to == Path::new("-") {
        print!("{text}");
        return ExitCode::SUCCESS;
    }
    if let Some(d) = to.parent().filter(|d| !d.as_os_str().is_empty())
        && let Err(e) = std::fs::create_dir_all(d)
    {
        return crate::tool_failure(&format!("{}: {e}", d.display()));
    }
    if let Err(e) = std::fs::write(&to, &text) {
        return crate::tool_failure(&format!("{}: {e}", to.display()));
    }
    println!("{}", to.display());
    // A module of a package is pinned in its lock.
    let Some(root) = package_of(&to) else {
        return ExitCode::SUCCESS;
    };
    let module = format!(
        "ffi.{}",
        to.file_stem().unwrap_or_default().to_string_lossy()
    );
    let pin = Pin {
        module,
        text: pins::digest(text.as_bytes()),
        headers: digests,
        overlay: pinned,
    };
    match pins::pin(&root, pin) {
        Ok(changed) => {
            for h in changed {
                println!("{h} is not as the last import read it");
            }
            ExitCode::SUCCESS
        }
        Err(d) => crate::tool_failure(&d.message),
    }
}

/// The package whose `ffi/` holds `file`.
fn package_of(file: &Path) -> Option<PathBuf> {
    let file = std::path::absolute(file).ok()?;
    let dir = file.parent().filter(|d| d.ends_with("ffi"))?;
    let root = dir.parent()?;
    root.join("package.yag")
        .is_file()
        .then(|| root.to_path_buf())
}
