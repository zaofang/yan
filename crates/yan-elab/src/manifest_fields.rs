//! The manifest table (19.1): what each field of `Package(...)` takes. A field that is not in the
//! table, or a value that is not of its field's kind, is E018, and a field whose feature is not
//! built is E017 (R1717): a value that nothing reads would leave the package without the limit
//! that it names.

use yan_diag::Span;
use yan_hir as j;

use crate::desugar::{is_manifest, manifest, package_call};

/// Why a manifest cannot be used as written.
pub struct Issue {
    pub code: &'static str,
    pub span: Span,
    pub message: String,
}

enum Kind {
    Text,
    OneOf(&'static [&'static str]),
    /// A whole number of days.
    Days,
    Texts,
    /// A list of exact versions, `"@org/name x.y.z"`.
    Versions,
    /// A dict of strings.
    Pairs,
    /// A list of strings or a dict of them.
    Requirements,
    /// Read elsewhere, with its own checks.
    Other,
    /// Nothing reads it yet.
    Unbuilt,
}

const FIELDS: [(&str, Kind); 27] = [
    ("name", Kind::Text),
    ("version", Kind::Text),
    ("edition", Kind::Text),
    ("yan", Kind::Text),
    ("dependencies", Kind::Requirements),
    ("dev_dependencies", Kind::Requirements),
    ("tools", Kind::Requirements),
    ("bins", Kind::Pairs),
    ("overrides", Kind::Pairs),
    ("python", Kind::Other),
    ("exclude", Kind::Versions),
    ("capabilities", Kind::Texts),
    (
        "platform",
        Kind::OneOf(&["cli", "service", "job", "wasm", "freestanding"]),
    ),
    ("abort", Kind::Other),
    ("allow_ffi", Kind::Texts),
    ("native", Kind::Unbuilt),
    ("preview", Kind::Texts),
    ("members", Kind::Texts),
    ("approvers", Kind::Unbuilt),
    ("trust", Kind::Unbuilt),
    ("rebuilders", Kind::Unbuilt),
    ("min_release_age", Kind::Days),
    ("license", Kind::Text),
    ("license_policy", Kind::Unbuilt),
    ("profile", Kind::OneOf(&["embedded"])),
    ("embedded", Kind::Unbuilt),
    ("i18n", Kind::Unbuilt),
];

/// What the manifest of `m` holds that cannot be used as written; nothing for a module with none.
pub fn issues(m: &j::Module) -> Vec<Issue> {
    let mut named = m.items.iter().filter(|it| is_manifest(it));
    let Some(first) = named.next() else {
        return Vec::new();
    };
    // The first is the manifest, so a limit that another one names would be lost.
    let mut out: Vec<Issue> = named
        .map(|it| {
            let message = yan_diag::message("E250", &[("name", "package")]);
            issue("E250", it.span, message)
        })
        .collect();
    let Some((_, args)) = package_call(m) else {
        out.push(issue(
            "E018",
            first.span,
            yan_diag::message("E018.package_value", &[]),
        ));
        return out;
    };
    let mut names = std::collections::HashSet::new();
    for a in args {
        let (Some(n), j::ArgKind::Expr(e)) = (&a.name, &a.kind) else {
            out.push(issue(
                "E018",
                a.span,
                yan_diag::message("E018.unnamed_field", &[]),
            ));
            continue;
        };
        if !names.insert(n) {
            out.push(issue(
                "E018",
                a.span,
                format!("duplicate package.yag field `{n}`"),
            ));
            continue;
        }
        let Some((_, kind)) = FIELDS.iter().find(|(f, _)| f == n) else {
            let message = yan_diag::message("E018.manifest_field", &[("n", n)]);
            out.push(issue("E018", a.span, message));
            continue;
        };
        if n == "abort" && !manifest(m).is_some_and(|p| p.abort.is_some() && p.freestanding()) {
            out.push(issue("E018", a.span, yan_diag::message("E018.abort", &[])));
        }
        if let Some((code, span, message)) = bad(n, kind, e) {
            out.push(issue(code, span, message));
        }
    }
    out
}

fn issue(code: &'static str, span: Span, message: String) -> Issue {
    Issue {
        code,
        span,
        message,
    }
}

/// The first thing in `e` that the field `n` of `kind` does not take.
fn bad(n: &str, kind: &Kind, e: &j::Expr) -> Option<(&'static str, Span, String)> {
    let text = |e: &j::Expr| match &e.kind {
        j::ExprKind::Lit(j::Lit::Str { prefix, value, .. }) if prefix.is_empty() => {
            Some(value.clone())
        }
        _ => None,
    };
    let first = |es: Vec<&j::Expr>| es.into_iter().find(|e| text(e).is_none()).map(|e| e.span);
    let (at, want) = match (kind, &e.kind) {
        (Kind::Other, _) => return None,
        (Kind::Unbuilt, _) => {
            let what = format!("the manifest field `{n}`");
            let message = yan_diag::message("E017.unsupported", &[("what", &what)]);
            return Some(("E017", e.span, message));
        }
        (Kind::Text, _) => {
            // A script may compute its text; in `package.yag` that is E144.
            let other = match &e.kind {
                j::ExprKind::Lit(_) => text(e).is_none(),
                j::ExprKind::List(_) | j::ExprKind::Dict(_) => true,
                _ => false,
            };
            (other.then_some(e.span), "a string".to_owned())
        }
        (Kind::OneOf(of), _) => {
            let known = text(e).is_some_and(|v| of.contains(&&v[..]));
            let of: Vec<String> = of.iter().map(|v| format!("`\"{v}\"`")).collect();
            let want = match &of[..] {
                [one] => one.clone(),
                of => format!("one of {}", of.join(", ")),
            };
            ((!known).then_some(e.span), want)
        }
        (Kind::Days, _) => {
            let days = matches!(&e.kind, j::ExprKind::Lit(j::Lit::Int(d))
                if d.replace('_', "").parse::<u32>().is_ok());
            (
                (!days).then_some(e.span),
                "a whole number of days".to_owned(),
            )
        }
        (Kind::Texts | Kind::Requirements, j::ExprKind::List(xs)) => {
            (first(xs.iter().collect()), "strings".to_owned())
        }
        (Kind::Pairs | Kind::Requirements, j::ExprKind::Dict(kvs)) => (
            first(kvs.iter().flat_map(|(k, v)| [k, v]).collect()),
            "strings".to_owned(),
        ),
        (Kind::Versions, j::ExprKind::List(xs)) => {
            let bad = xs.iter().find(|e| !text(e).is_some_and(|v| version(&v)));
            (
                bad.map(|e| e.span),
                "strings like `\"@org/name x.y.z\"`".to_owned(),
            )
        }
        (Kind::Texts | Kind::Versions, _) => (Some(e.span), "a list of strings".to_owned()),
        (Kind::Pairs, _) => (Some(e.span), "a dict of strings".to_owned()),
        (Kind::Requirements, _) => (Some(e.span), "a list or a dict of strings".to_owned()),
    };
    at.map(|at| {
        let message = yan_diag::message("E018.field_value", &[("n", n), ("want", &want)]);
        ("E018", at, message)
    })
}

/// `@org/name x.y.z`.
fn version(text: &str) -> bool {
    text.split_once(' ')
        .is_some_and(|(name, version)| package_name(name) && published_version(version))
}

/// Whether `name` is `@org/name`: both are lowercase ASCII (19.3).
fn package_name(name: &str) -> bool {
    let part = |s: &str| {
        !s.is_empty()
            && s.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b"-_".contains(&b))
    };
    name.strip_prefix('@')
        .and_then(|n| n.split_once('/'))
        .is_some_and(|(org, name)| part(org) && part(name))
}

/// A complete published semver version (19.1, R643).
pub fn published_version(version: &str) -> bool {
    let (release, build) = version
        .split_once('+')
        .map_or((version, None), |(r, b)| (r, Some(b)));
    let (core, pre) = release
        .split_once('-')
        .map_or((release, None), |(c, p)| (c, Some(p)));
    let identifiers = |suffix: &str, prerelease: bool| {
        suffix.split('.').all(|part| {
            !part.is_empty()
                && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                && !(prerelease
                    && part.len() > 1
                    && part.starts_with('0')
                    && part.bytes().all(|b| b.is_ascii_digit()))
        })
    };
    dotted_version(core, 3)
        && pre.is_none_or(|p| identifiers(p, true))
        && build.is_none_or(|b| identifiers(b, false))
}

pub fn dotted_version(core: &str, min_components: usize) -> bool {
    (min_components..=3).contains(&core.split('.').count())
        && core.split('.').all(|p| {
            !p.is_empty()
                && p.bytes().all(|b| b.is_ascii_digit())
                && (p.len() == 1 || !p.starts_with('0'))
                && p.parse::<u64>().is_ok()
        })
}

#[cfg(test)]
mod tests {
    use super::issues;

    /// The code and the text of each issue of a manifest with `fields`.
    fn of(fields: &str) -> Vec<(&'static str, String)> {
        let src = format!("package: Package = Package({fields})\n");
        let (m, d) = yan_yag::parse("package.yag", &src, false);
        assert!(d.is_empty(), "{d:?}");
        let found = issues(&m.expect("parses")).into_iter();
        found
            .map(|i| {
                let at = |c: u32| c as usize - 1;
                (i.code, src[at(i.span.col)..at(i.span.end_col)].to_owned())
            })
            .collect()
    }

    #[test]
    fn a_value_of_another_kind_is_an_issue_at_the_value() {
        for (fields, at) in [
            ("name=3", "3"),
            ("capabilities=\"io\"", "\"io\""),
            ("capabilities=[\"io\", 3]", "3"),
            ("dependencies=3", "3"),
            ("dev_dependencies={\"a\": 1}", "1"),
            ("bins=[\"a\"]", "["),
            ("exclude=[\"@a/b 1.2\"]", "\"@a/b 1.2\""),
            ("exclude=[\"b 1.2.0\"]", "\"b 1.2.0\""),
            ("exclude=[\"@a/b 01.2.0\"]", "\"@a/b 01.2.0\""),
            ("exclude=[\"@/ 1.2.0\"]", "\"@/ 1.2.0\""),
            (
                "exclude=[\"@1a/b-c 1.2.0\", \"@a/B 1.2.0\"]",
                "\"@a/B 1.2.0\"",
            ),
            ("[\"io\"], license=\"MIT\"", "[\"io\"]"),
            ("platform=\"nonsense\"", "\"nonsense\""),
            ("profile=\"fast\"", "\"fast\""),
            ("min_release_age=-1", "-"),
            ("min_release_age=\"7\"", "\"7\""),
            ("nope=3", "nope=3"),
            ("license=\"MIT\", license=\"MIT\"", "license=\"MIT\""),
        ] {
            assert_eq!(of(fields), [("E018", at.to_owned())], "{fields}");
        }
        assert_eq!(of("trust=[]"), [("E017", "[".to_owned())]);
    }

    #[test]
    fn a_module_has_one_manifest() {
        let codes = |src: &str| {
            let (m, d) = yan_yag::parse("s.yag", src, false);
            assert!(d.is_empty(), "{d:?}");
            let found = issues(&m.expect("parses")).into_iter();
            found.map(|i| (i.code, i.span.line)).collect::<Vec<_>>()
        };
        let empty = "package: Package = Package()\n";
        let second = format!("{empty}package: Package = Package(capabilities=[\"io\"])\n");
        assert_eq!(codes(empty), []);
        assert_eq!(codes(&second), [("E250", 2)]);
        assert_eq!(codes("package: int = 1\n"), [("E018", 1)]);
    }

    #[test]
    fn what_a_field_takes_is_no_issue() {
        let fields = "name=\"@a/p\", dependencies={\"b\": \"@a/b 1.0\"}, tools=[\"@a/c 1.0\"], \
            bins={\"t\": \"main\"}, exclude=[\"@a/b 1.2.0\", \"@a/b 2.0.0-rc.1\"], \
            capabilities=[], platform=\"service\", min_release_age=30, license=\"MIT\", \
            profile=\"embedded\", members=[\"m\"], allow_ffi=[\"@a/p\"], preview=[]";
        assert_eq!(of(fields), []);
    }
}
