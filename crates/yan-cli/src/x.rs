//! `yan x PKG TOOL`: run a locked `tools` package's `bins` entry point under that package's own
//! ceiling (RFC 0100 D1).

use std::path::{Path, PathBuf};

use crate::{graph, lock, registry};

/// The source file of the module that `TOOL` names in `PKG`'s `bins`.
pub fn resolve(dir: &Path, pkg: &str, tool: &str) -> Result<PathBuf, String> {
    let top = graph::workspace_root(dir)
        .ok_or_else(|| format!("no package.yag at or above {}", dir.display()))?;
    let root = lock::manifest_at(top).ok_or("invalid root package.yag")?;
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
        return Err(format!("ambiguous `tools` requirements for `{pkg}`"));
    }
    let (_, minimum) = req
        .split_once(' ')
        .ok_or_else(|| format!("invalid tool requirement `{req}`"))?;
    let versions = minimum.trim();
    let records = lock::read_records(top).map_err(|d| d.message)?;
    let (record, version) = locked_tool(&records, pkg, versions)?;
    let tool_pkg = if let Some(member) = record
        .get("source")
        .and_then(toml::Value::as_str)
        .filter(|source| root.members.iter().any(|m| m == source))
        .filter(|_| record.get("digest").is_none() && record.get("path").is_none())
    {
        graph::member_package(top, member).filter(|p| {
            p.name.as_deref() == Some(pkg) && p.manifest.version.as_deref() == Some(version)
        })
    } else {
        graph::locked_source(top, record)
            .and_then(|dir| graph::package(dir, top, yan_db::Role::Locked))
            .filter(|p| {
                p.name.as_deref() == Some(pkg) && p.manifest.version.as_deref() == Some(version)
            })
    }
    .ok_or_else(|| {
        format!("locked tool `{pkg} {version}` has no matching source; run `yan lock`")
    })?;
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
        .ok_or_else(|| format!("`bins` of `{pkg}` names module `{module}`, which does not exist"))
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
}
