//! `yan check --all-targets` (18.1, RFC 0132 D6): the check once for each supported target, each in a
//! process of its own, since a process compiles for one target. What every target reports is there
//! once; what only some report names them.

use std::io::Write as _;
use std::process::{Command, ExitCode, Output};

use serde_json::Value;
use yan_core::target::Target;

/// What the targets reported, in the order of the first that did, with the targets of each part.
struct Merged<T> {
    parts: Vec<(T, Vec<&'static str>)>,
}

impl<T: PartialEq> Merged<T> {
    fn of(reports: impl Iterator<Item = (&'static str, Vec<T>)>) -> Merged<T> {
        let mut parts: Vec<(T, Vec<&'static str>)> = Vec::new();
        for (target, report) in reports {
            for part in report {
                match parts
                    .iter_mut()
                    .find(|(p, ts)| *p == part && ts.last() != Some(&target))
                {
                    Some((_, ts)) => ts.push(target),
                    None => parts.push((part, vec![target])),
                }
            }
        }
        Merged { parts }
    }
}

/// Runs this command once for each supported target. `json` is whether it writes JSON.
pub fn run(json: bool) -> ExitCode {
    let args: Vec<_> = (std::env::args_os().skip(1))
        .filter(|a| a != "--all-targets")
        .collect();
    let exe = match std::env::current_exe() {
        Ok(exe) => exe,
        Err(e) => return crate::tool_failure(&format!("the toolchain's own path: {e}")),
    };
    let targets: Vec<&'static str> = Target::supported().map(|t| t.name.as_str()).collect();
    let children: Vec<_> = (targets.iter())
        .map(|t| {
            Command::new(&exe)
                .args(["--target", t])
                .args(&args)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
        })
        .collect();
    let mut outputs: Vec<(&'static str, Output)> = Vec::new();
    for (t, child) in targets.iter().zip(children) {
        match child.and_then(std::process::Child::wait_with_output) {
            Ok(out) => outputs.push((t, out)),
            Err(e) => return crate::tool_failure(&format!("the check for {t}: {e}")),
        }
    }
    let all = targets.len();
    let lines = |bytes: &[u8]| -> Vec<String> {
        String::from_utf8_lossy(bytes)
            .lines()
            .map(str::to_owned)
            .collect()
    };
    let named = |line: &str, ts: &[&str]| match ts.len() {
        n if n == all => line.to_owned(),
        _ => format!("{line} [{}]", ts.join(", ")),
    };
    let mut stdout = std::io::stdout().lock();
    if json {
        let records = outputs.iter().map(|(t, o)| {
            let report: Vec<Value> = serde_json::from_slice(&o.stdout).unwrap_or_default();
            (*t, report)
        });
        let merged: Vec<Value> = (Merged::of(records).parts.into_iter())
            .map(|(mut record, ts)| {
                if let Value::Object(o) = &mut record
                    && ts.len() < all
                {
                    o.insert("targets".into(), ts.into());
                }
                record
            })
            .collect();
        let _ = writeln!(stdout, "{}", Value::Array(merged));
    } else {
        let report = outputs.iter().map(|(t, o)| (*t, lines(&o.stdout)));
        for (line, ts) in Merged::of(report).parts {
            let _ = writeln!(stdout, "{}", named(&line, &ts));
        }
    }
    let report = outputs.iter().map(|(t, o)| (*t, lines(&o.stderr)));
    for (line, ts) in Merged::of(report).parts {
        eprintln!("{}", named(&line, &ts));
    }
    // A signal ended a process without a code.
    let codes = outputs.iter().map(|(_, o)| o.status.code().unwrap_or(1));
    ExitCode::from(u8::try_from(codes.max().unwrap_or(1)).unwrap_or(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_every_target_says_is_there_once() {
        let m = Merged::of([("a", vec![1, 1, 2]), ("b", vec![1, 1, 3])].into_iter());
        let want = [
            (1, vec!["a", "b"]),
            (1, vec!["a", "b"]),
            (2, vec!["a"]),
            (3, vec!["b"]),
        ];
        assert_eq!(m.parts, want);
    }
}
