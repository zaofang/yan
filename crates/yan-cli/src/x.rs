//! `yan x PKG TOOL`: run a locked `tools` package's `bins` entry point under that package's own
//! ceiling (RFC 0100 D1).

use std::path::{Path, PathBuf};

use crate::deps::Failure;
use crate::{graph, lock, registry};

/// The source file of the module that `TOOL` names in `PKG`'s `bins`.
pub fn resolve(dir: &Path, pkg: &str, tool: &str) -> Result<PathBuf, Failure> {
    let top = graph::workspace_root(dir)
        .ok_or_else(|| Failure::Msg(format!("no package.yag at or above {}", dir.display())))?;
    let records = lock::read_records(top)?;
    resolve_tool(top, &records, pkg, tool)
}

fn resolve_tool(
    top: &Path,
    records: &[toml::Value],
    pkg: &str,
    tool: &str,
) -> Result<PathBuf, Failure> {
    let root = lock::manifest_at(top).ok_or_else(|| "invalid root package.yag".to_owned())?;
    let declared: Vec<_> = root
        .tools
        .iter()
        .filter_map(|r| r.split_whitespace().next().map(str::to_owned))
        .collect();
    let mut wanted = root
        .tools
        .iter()
        .filter(|r| r.split_whitespace().next() == Some(pkg));
    let req = wanted.next().ok_or_else(|| {
        format!(
            "`{pkg}` is not in `tools` of {}; tools: {}",
            root.name.as_deref().unwrap_or("this package"),
            list(&declared)
        )
    })?;
    if wanted.next().is_some() {
        return Err(Failure::Msg(format!(
            "ambiguous `tools` requirements for `{pkg}`"
        )));
    }
    let (_, minimum) = req
        .split_once(' ')
        .ok_or_else(|| format!("invalid tool requirement `{req}`"))?;
    let versions = minimum.trim();
    let members = lock::workspace_members(top, &root).map_err(|d| d.message)?;
    let tool_pkg =
        if root_tool(&root, &members, pkg, versions)? {
            graph::package(top.to_owned(), top, yan_db::Role::Root, None)
                .ok_or_else(|| "invalid root package.yag".to_owned())?
        } else {
            match member_tool(&members, records, pkg, versions)? {
                Some(dir) => graph::member_package(top, dir).ok_or_else(|| {
                    format!("workspace member `{dir}` that provides `{pkg}` has no package")
                })?,
                None => {
                    let (record, version) = locked_tool(records, pkg, versions)?;
                    graph::locked_source(top, record)?
                .and_then(|dir| graph::package(dir, top, yan_db::Role::Locked, None))
                .filter(|p| {
                    p.name.as_deref() == Some(pkg) && p.manifest.version.as_deref() == Some(version)
                })
                .ok_or_else(|| {
                    format!("locked tool `{pkg} {version}` has no matching source; run `yan lock`")
                })?
                }
            }
        };
    let module = tool_pkg
        .manifest
        .bins
        .iter()
        .find(|(name, _)| name == tool)
        .map(|(_, m)| m)
        .ok_or_else(|| {
            let names: Vec<String> = tool_pkg
                .manifest
                .bins
                .iter()
                .map(|(n, _)| n.clone())
                .collect();
            format!("`{pkg}` has no tool `{tool}`; tools: {}", list(&names))
        })?;
    tool_pkg
        .modules
        .iter()
        .find(|m| m.path.join(".") == *module)
        .map(|m| m.file.clone())
        .ok_or_else(|| {
            Failure::Msg(format!(
                "`bins` of `{pkg}` names module `{module}`, which does not exist"
            ))
        })
}

/// Whether the root itself provides tool `pkg` at `minimum` (RFC 0176 D1): `yan lock` binds such
/// a requirement to the root and records nothing, so it is found here, not in the lock. A root
/// below the minimum is an error, as for a member, and a member of the root's identity is E345.
fn root_tool(
    root: &yan_elab::Manifest,
    members: &[(String, yan_elab::Manifest)],
    pkg: &str,
    minimum: &str,
) -> Result<bool, Failure> {
    let Some((name, version)) = root.name.as_deref().zip(root.version.as_deref()) else {
        return Ok(false);
    };
    let key = lock::identity(name, version);
    if key != lock::identity(pkg, minimum) {
        return Ok(false);
    }
    if lock::members_providing(members, &key).next().is_some() {
        let message = yan_diag::message("E345.resolution", &[("name", &key.0), ("major", &key.1)]);
        return Err(Failure::Diag(lock::fail("E345", message)));
    }
    if !lock::local_satisfies(version, minimum) {
        return Err(Failure::Msg(format!(
            "the root provides `{pkg} {version}`, below tool requirement `{minimum}`"
        )));
    }
    Ok(true)
}

/// The workspace member that provides tool `pkg` at `minimum`, by the rule `yan lock` resolves
/// every requirement with: a member with the requirement's identity wins over any registry (R894).
/// A member is the root's own source and its lock record carries no digest, so it needs no record;
/// a record with the same identity must still name that member, or the lock and the workspace
/// disagree.
fn member_tool<'a>(
    members: &'a [(String, yan_elab::Manifest)],
    records: &[toml::Value],
    pkg: &str,
    minimum: &str,
) -> Result<Option<&'a str>, String> {
    let key = lock::identity(pkg, minimum);
    let mut found = lock::members_providing(members, &key);
    let Some((dir, _, version)) = found.next() else {
        return Ok(None);
    };
    if found.next().is_some() {
        return Err(format!(
            "ambiguous workspace members provide tool `{pkg} {minimum}`"
        ));
    }
    if !lock::local_satisfies(version, minimum) {
        return Err(format!(
            "workspace member `{dir}` provides `{pkg} {version}`, below tool requirement `{minimum}`"
        ));
    }
    fn field<'r>(r: &'r toml::Value, k: &str) -> Option<&'r str> {
        r.get(k).and_then(toml::Value::as_str)
    }
    for record in records {
        let same = field(record, "name")
            .zip(field(record, "version"))
            .is_some_and(|(n, v)| lock::identity(n, v) == key);
        let agrees = field(record, "source") == Some(dir.as_str())
            && field(record, "version") == Some(version)
            && record.get("digest").is_none()
            && record.get("path").is_none();
        if same && !agrees {
            return Err(format!(
                "yan.lock records `{pkg} {minimum}` from another source than workspace member `{dir}`; run `yan lock`"
            ));
        }
    }
    Ok(Some(dir))
}

fn locked_tool<'a>(
    records: &'a [toml::Value],
    pkg: &str,
    minimum: &str,
) -> Result<(&'a toml::Value, &'a str), String> {
    let key = lock::identity(pkg, minimum);
    let mut matches = records.iter().filter_map(|record| {
        let name = record.get("name")?.as_str()?;
        let version = record.get("version")?.as_str()?;
        (name == pkg && lock::identity(name, version) == key).then_some((record, version))
    });
    let (record, version) = matches
        .next()
        .ok_or_else(|| format!("`{pkg} {minimum}` is in `tools` but not locked; run `yan lock`"))?;
    if matches.next().is_some() {
        return Err(format!("ambiguous lock records for tool `{pkg} {minimum}`"));
    }
    let is_tool = record
        .get("kinds")
        .and_then(toml::Value::as_array)
        .is_some_and(|kinds| kinds.iter().any(|v| v.as_str() == Some("tool")));
    if !is_tool || !registry::satisfies(version, minimum) {
        return Err(format!(
            "locked `{pkg} {version}` does not satisfy tool requirement `{minimum}` in the tool subgraph; run `yan lock`"
        ));
    }
    Ok((record, version))
}

fn list(names: &[String]) -> String {
    if names.is_empty() {
        "none".into()
    } else {
        names.join(", ")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tool_lookup_reports_invalid_store_configuration() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        std::fs::create_dir(root.join(".yan")).unwrap();
        std::fs::write(
            root.join("package.yag"),
            r#"package: Package = Package(tools=["@a/tool 1.0.0"])"#,
        )
        .unwrap();
        let archive = crate::store::tests::zip_of(&[
            ("package.yag", br#"package: Package = Package(name="@a/tool", version="1.0.0", bins={"run": "entry"})"#),
            ("src/entry.yag", b"def main() -> int:
    return 0
"),
        ]);
        let digest = crate::store::sha256(&archive);
        let archives = root.join("cache/archives");
        std::fs::create_dir_all(&archives).unwrap();
        std::fs::write(archives.join(format!("{digest}.zip")), archive).unwrap();
        std::fs::write(
            root.join("yan.lock"),
            format!(
                "format = 1
[[package]]
name = '@a/tool'
version = '1.0.0'
kinds = ['tool']
digest = 'sha256:{digest}'
"
            ),
        )
        .unwrap();
        let config = root.join(".yan/config.yag");
        std::fs::write(&config, r#"config: Config = Config(store="cache")"#).unwrap();
        assert!(
            resolve(root, "@a/tool", "run")
                .unwrap()
                .starts_with(root.join("cache"))
        );
        std::fs::write(
            config,
            r#"config: Config = Config(store="cache", min_release_age=-1)"#,
        )
        .unwrap();
        assert!(
            matches!(resolve(root, "@a/tool", "run"), Err(Failure::Diag(d))
            if d.code == "E018" && d.message.contains("min_release_age"))
        );
    }

    #[test]
    fn tools_require_one_matching_record_in_the_tool_subgraph() {
        let records = |entries: &[(&str, &str)]| {
            entries
                .iter()
                .map(|(version, kind)| {
                    format!("name = '@a/tool'\nversion = '{version}'\nkinds = ['{kind}']")
                        .parse::<toml::Table>()
                        .map(toml::Value::Table)
                        .unwrap()
                })
                .collect::<Vec<_>>()
        };
        let correct = records(&[("0.2.1", "dep"), ("0.3.2", "tool")]);
        assert_eq!(
            locked_tool(&correct, "@a/tool", "0.3.1").unwrap().1,
            "0.3.2"
        );
        for entries in [
            &[("0.2.1", "tool")][..],
            &[("0.3.0", "tool")],
            &[("0.3.2", "dep")],
            &[("0.3.2", "tool"), ("0.3.2", "dep")],
        ] {
            assert!(locked_tool(&records(entries), "@a/tool", "0.3.1").is_err());
        }
    }

    #[test]
    fn a_member_tool_needs_no_record_but_a_record_must_name_it() {
        let member = |name: &str, version: &str| {
            let src = format!("package: Package = Package(name=\"{name}\", version=\"{version}\")");
            let (m, _) = yan_yag::parse("package.yag", &src, false);
            yan_elab::manifest(&m.unwrap()).unwrap()
        };
        let record = |source: &str| {
            format!("name = '@t/hello'\nversion = '1.0.0'\nsource = '{source}'")
                .parse::<toml::Table>()
                .map(toml::Value::Table)
                .unwrap()
        };
        let members = vec![("hello".to_owned(), member("@t/hello", "1.0.0"))];
        assert_eq!(
            member_tool(&members, &[], "@t/hello", "1.0.0"),
            Ok(Some("hello"))
        );
        assert_eq!(
            member_tool(&members, &[record("hello")], "@t/hello", "1.0"),
            Ok(Some("hello"))
        );
        assert_eq!(member_tool(&members, &[], "@t/other", "1.0.0"), Ok(None));
        assert_eq!(member_tool(&members, &[], "@t/hello", "2.0.0"), Ok(None));
        assert!(member_tool(&members, &[record("registry")], "@t/hello", "1.0.0").is_err());
        assert!(member_tool(&members, &[], "@t/hello", "1.1.0").is_err());
        let twice = vec![
            members[0].clone(),
            ("again".to_owned(), member("@t/hello", "1.2.0")),
        ];
        assert!(member_tool(&twice, &[], "@t/hello", "1.0.0").is_err());
    }

    /// A tool the root itself provides binds to the root, which `yan lock` does not record; a
    /// root below the minimum is an error.
    #[test]
    fn a_root_tool_needs_no_record() {
        let src = "package: Package = Package(name=\"@t/app\", version=\"1.2.0\")";
        let (m, _) = yan_yag::parse("package.yag", src, false);
        let root = yan_elab::manifest(&m.unwrap()).unwrap();
        let ok = |pkg, min| root_tool(&root, &[], pkg, min).ok();
        assert_eq!(ok("@t/app", "1.0.0"), Some(true));
        assert_eq!(ok("@t/app", "1.2"), Some(true));
        assert_eq!(ok("@t/other", "1.0.0"), Some(false));
        assert_eq!(ok("@t/app", "2.0.0"), Some(false));
        assert_eq!(ok("@t/app", "1.5.0"), None);
        let member = "package: Package = Package(name=\"@t/app\", version=\"1.3.0\")";
        let (m, _) = yan_yag::parse("member/package.yag", member, false);
        let members = [(
            "member".to_owned(),
            yan_elab::manifest(&m.unwrap()).unwrap(),
        )];
        match root_tool(&root, &members, "@t/app", "1.0.0") {
            Err(Failure::Diag(d)) => assert_eq!(d.code, "E345", "{}", d.message),
            _ => panic!("a member of the root's identity is E345"),
        }
    }
}
