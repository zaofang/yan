//! `yan toolchain`: compare the installed toolchain with the `yan` requirement of the package and
//! its locked dependencies (20.3, RFC 0100 D2). It fetches nothing.

use std::path::{Path, PathBuf};

use yan_diag::{Diagnostic, Span};

use crate::graph::around_dir;

pub const INSTALLED: &str = env!("CARGO_PKG_VERSION");

/// `"0.1.x"` as the lowest version it admits: `x` and `*` count as 0.
pub fn parse(req: &str) -> Option<[u64; 3]> {
    let mut v = [0; 3];
    let mut n = 0;
    for part in req.trim().split('.') {
        if n == 3 {
            return None;
        }
        v[n] = match part {
            "x" | "*" => 0,
            p => p.parse().ok()?,
        };
        n += 1;
    }
    (n > 0).then_some(v)
}

/// The maximum `yan` requirement over the package and its locked dependencies.
struct Required {
    req: String,
    name: String,
    /// The manifest that writes it, relative to the directory asked about where it can be.
    file: PathBuf,
    span: Span,
}

/// The maximum requirement, `None` when no package names one.
fn required(dir: &Path) -> Result<Option<Required>, String> {
    let mut max: Option<([u64; 3], Required)> = None;
    for p in around_dir(dir) {
        let Some(req) = p.manifest.yan.clone() else {
            continue;
        };
        let v = parse(&req).ok_or_else(|| {
            format!(
                "`yan = \"{req}\"` of {} is not a version requirement",
                p.name.as_deref().unwrap_or("a package")
            )
        })?;
        if max.as_ref().is_none_or(|(m, _)| v > *m) {
            let file = p.root.join("package.yag");
            let file = file
                .strip_prefix(dir)
                .map_or(file.clone(), Path::to_path_buf);
            let span = p.manifest.yan_span;
            max = Some((
                v,
                Required {
                    req,
                    name: p.name.unwrap_or_default(),
                    file,
                    span,
                },
            ));
        }
    }
    Ok(max.map(|(_, r)| r))
}

/// The report line, or the E025 diagnostic when the installed toolchain is older.
pub fn check(dir: &Path) -> Result<String, Result<Box<Diagnostic>, String>> {
    let installed = parse(INSTALLED).expect("the crate version parses");
    let Some(Required {
        req,
        name,
        file,
        span,
    }) = required(dir).map_err(Err)?
    else {
        return Ok(format!(
            "installed {INSTALLED}, no package requires a toolchain"
        ));
    };
    if parse(&req).expect("checked above") > installed {
        return Err(Ok(Box::new(Diagnostic::error(
            "E025",
            &file.to_string_lossy(),
            span,
            "",
            yan_diag::message(
                "E025",
                &[
                    ("name", &name),
                    ("requirement", &req),
                    ("installed", INSTALLED),
                ],
            ),
        ))));
    }
    Ok(format!("installed {INSTALLED}, required {req} by {name}"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn e025_points_at_the_requirement() {
        let dir = std::env::temp_dir().join(format!("yan-e025-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(
            dir.join("package.yag"),
            "package: Package = Package(name=\"@t/a\", version=\"0.1.0\", edition=\"next\",\n    yan=\"99.0.x\")\n",
        )
        .unwrap();
        std::fs::write(dir.join("src/main.yag"), "def main():\n    pass\n").unwrap();
        let d = check(&dir).unwrap_err().unwrap();
        std::fs::remove_dir_all(&dir).unwrap();
        assert_eq!(d.code, "E025");
        assert_eq!(d.file, "package.yag");
        assert_eq!((d.span.line, d.span.col), (2, 9));
    }
}
