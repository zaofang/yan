//! Names this build of the runtime (`yan_rt::stamp`), so that `yan` never links another one.

use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};

fn sources(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).expect("a readable directory") {
        let p = e.expect("a readable entry").path();
        if p.is_dir() {
            sources(&p, out);
        } else {
            out.push(p);
        }
    }
}

fn main() {
    let mut files = vec![PathBuf::from("Cargo.toml"), "../../Cargo.lock".into()];
    sources(Path::new("src"), &mut files);
    files.sort();
    let mut all = DefaultHasher::new();
    for f in &files {
        println!("cargo::rerun-if-changed={}", f.display());
        let bytes = std::fs::read(f).unwrap_or_default();
        (f.to_string_lossy().replace('\\', "/"), bytes).hash(&mut all);
    }
    println!("cargo::rerun-if-changed=src");
    println!(
        "cargo::rustc-env=YAN_RT_STAMP=yan_rt_is_{:016x}",
        all.finish()
    );
}
