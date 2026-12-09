//! R998: project the caller's filesystem trees into host paths and intersect the entry
//! grants. Keep the R674 boundary of every tree until the OS pins it for the child.
use crate::Value;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, PartialEq)]
struct Tree {
    path: PathBuf,
    trusted: Option<usize>,
}

impl Tree {
    fn unrestricted(path: &str) -> Self {
        Self {
            path: path.into(),
            trusted: None,
        }
    }

    fn intersect(&self, other: &Self) -> Option<Self> {
        if self.path.is_absolute() != other.path.is_absolute() {
            return None;
        }
        let path = if self.path.starts_with(&other.path) {
            &self.path
        } else if other.path.starts_with(&self.path) {
            &other.path
        } else {
            return None;
        };
        Some(Self {
            path: path.clone(),
            trusted: self.trusted.into_iter().chain(other.trusted).min(),
        })
    }
}

fn components(path: &Path) -> usize {
    path.components()
        .filter(|c| matches!(c, std::path::Component::Normal(_)))
        .count()
}

fn root(path: &str) -> Option<Tree> {
    let parts = yan_rt::fshandler::lexical(path.as_bytes())?;
    let mut p = if path.starts_with('/') {
        PathBuf::from("/")
    } else {
        PathBuf::new()
    };
    for c in &parts {
        p.push(std::str::from_utf8(c).expect("component of a str"));
    }
    Some(Tree {
        path: p,
        trusted: Some(parts.len()),
    })
}

fn trees(h: &Value, access: usize, candidates: Vec<Tree>) -> Vec<Tree> {
    match h {
        Value::Cap(n) if n == "fs" => candidates
            .into_iter()
            .filter_map(|mut t| {
                if !t.path.is_absolute() {
                    let cwd = std::env::current_dir().ok()?;
                    t.trusted = t.trusted.map(|n| components(&cwd) + n);
                    t.path = cwd.join(t.path);
                }
                Some(t)
            })
            .collect(),
        Value::Data { name, fields } if name == "OnlyFs" => {
            let [(_, inner), (_, read), (_, write)] = fields.as_slice() else {
                return vec![];
            };
            let Value::List(grants) = (if access == 0 { read } else { write }) else {
                return vec![];
            };
            let narrowed = grants
                .iter()
                .filter_map(|g| match g {
                    Value::Str(s) => root(s),
                    _ => None,
                })
                .flat_map(|g| candidates.iter().filter_map(move |t| t.intersect(&g)))
                .collect();
            trees(inner, access, narrowed)
        }
        Value::Data { name, fields } if name == "SubFs" => {
            let [(_, inner), (_, Value::Str(dir))] = fields.as_slice() else {
                return vec![];
            };
            let Some(dir) = root(dir) else { return vec![] };
            let n = components(&dir.path);
            let shifted = candidates
                .into_iter()
                .filter(|t| !t.path.is_absolute())
                .map(|t| Tree {
                    path: dir.path.join(t.path),
                    trusted: Some(yan_rt::beneath::grant_prefix(t.trusted, n, n)),
                })
                .collect();
            trees(inner, access, shifted)
        }
        _ => vec![],
    }
}

#[derive(Default)]
pub(in crate::proc) struct Grants([Vec<Tree>; 2]);

#[derive(Default)]
pub(crate) struct Ceiling {
    fs: Grants,
    net: bool,
}

fn net(h: &Value) -> bool {
    match h {
        Value::Cap(n) => n == "net",
        Value::Data { name, fields } if name == "OnlyNet" => {
            fields.first().is_some_and(|(_, h)| net(h))
        }
        _ => false,
    }
}

fn filesystem<'a>(handles: impl Iterator<Item = &'a Value>) -> Grants {
    let mut grants = Grants::default();
    for h in handles {
        for (access, out) in grants.0.iter_mut().enumerate() {
            out.extend(trees(
                h,
                access,
                vec![Tree::unrestricted("/"), Tree::unrestricted("")],
            ));
        }
    }
    grants
}

pub(crate) fn ceiling(entry: &[Value]) -> Ceiling {
    Ceiling {
        fs: filesystem(entry.iter()),
        net: entry.iter().any(net),
    }
}

pub(crate) fn scoped_ceiling<'a>(entry: &Ceiling, fs: impl Iterator<Item = &'a Value>) -> Ceiling {
    let mut grants = filesystem(fs);
    for (scope, limit) in grants.0.iter_mut().zip(&entry.fs.0) {
        *scope = scope
            .iter()
            .flat_map(|a| limit.iter().filter_map(move |b| a.intersect(b)))
            .collect();
    }
    Ceiling {
        fs: grants,
        net: entry.net,
    }
}

impl Ceiling {
    pub(super) fn confine(
        &self,
        cmd: &mut std::process::Command,
    ) -> Result<(), yan_sandbox::Unavailable> {
        let mut ceiling = yan_sandbox::Ceiling {
            net: self.net,
            ..Default::default()
        };
        #[cfg(target_os = "linux")]
        let mut pinned = Vec::new();
        for (trees, paths) in self
            .fs
            .0
            .iter()
            .zip([&mut ceiling.read, &mut ceiling.write])
        {
            for tree in trees {
                #[cfg(target_os = "linux")]
                if let Some(n) = tree.trusted {
                    use std::os::{fd::AsRawFd, unix::ffi::OsStrExt};
                    let parts: Vec<_> = tree
                        .path
                        .components()
                        .filter_map(|c| match c {
                            std::path::Component::Normal(n) => Some(n.as_bytes()),
                            _ => None,
                        })
                        .collect();
                    let fd = yan_rt::beneath::pin_grant(&parts, n).map_err(|_| {
                        yan_sandbox::Unavailable("cannot pin filesystem grant beneath its roots")
                    })?;
                    paths.push(format!("/proc/self/fd/{}", fd.as_raw_fd()).into());
                    pinned.push(fd);
                    continue;
                }
                paths.push(tree.path.clone());
            }
        }
        yan_sandbox::confine(cmd, &ceiling)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn scoped_and_entry_grants_are_intersected_in_host_coordinates() {
        let sub = |inner, dir: &str| Value::Data {
            name: "SubFs".into(),
            fields: vec![
                ("inner".into(), inner),
                ("dir".into(), Value::Str(dir.into())),
            ],
        };
        let entry = ceiling(&[sub(Value::Cap("fs".into()), "/shared")]);
        let narrowed = sub(sub(Value::Cap("fs".into()), "/shared"), "sub");
        let outside = sub(Value::Cap("fs".into()), "/other");
        let got = scoped_ceiling(&entry, [&narrowed, &outside].into_iter());
        assert_eq!(
            got.fs.0[0],
            [Tree {
                path: "/shared/sub".into(),
                trusted: Some(1)
            }]
        );
    }
}
