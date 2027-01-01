//! Module rewrites before elaboration: newtypes become one-field records and capability sets
//! expand in place (14.1, 7.1).

use std::collections::HashMap;

use yan_hir as j;

use yan_diag::Span;

use crate::Cx;

/// Marks the record a newtype became, so reflection still reports a newtype (`info`). `pred` is its
/// `where` clause, which reads the value as `value` (14.1).
pub(crate) fn newtype_mark(pred: Option<j::Expr>) -> j::Decorator {
    j::Decorator {
        path: vec!["newtype".into()],
        args: pred.map(|e| {
            vec![j::Arg {
                name: None,
                span: e.span,
                kind: j::ArgKind::Expr(e),
            }]
        }),
        span: Default::default(),
    }
}

/// The `where` clause of the newtype that record `it` stands for.
pub(crate) fn newtype_pred(it: &j::Item) -> Option<&j::Expr> {
    let mark = it.decorators.iter().find(|d| d.path == ["newtype"])?;
    match mark.args.as_deref()? {
        [
            j::Arg {
                kind: j::ArgKind::Expr(e),
                ..
            },
        ] => Some(e),
        _ => None,
    }
}

/// `type N = newtype[T]` is a record `N` with the one field `value: T`: built `N(v)`, unwrapped
/// `.value`, with no implicit conversion. `type S = uses a, B` names a set of capabilities that
/// `uses S` expands to; a set that reaches itself is E251, reported at the first set of the cycle.
pub(crate) fn module(m: &j::Module, cx: &mut Cx) -> j::Module {
    let mut sets: HashMap<String, (Vec<j::CapRef>, Span)> = HashMap::new();
    let mut order = Vec::new();
    for it in &m.items {
        if let j::ItemKind::Type(t) = &it.kind
            && let j::TypeRhs::Caps(cs) = &t.rhs
        {
            sets.insert(t.name.clone(), (cs.clone(), it.name_span));
            order.push(t.name.clone());
        }
    }
    let mut cyclic = Vec::new();
    for n in &order {
        if !cyclic.contains(n) && reaches(&sets, n, n, &mut Vec::new()) {
            let mut members = Vec::new();
            for o in &order {
                if reaches(&sets, o, n, &mut Vec::new()) && reaches(&sets, n, o, &mut Vec::new()) {
                    members.push(o.clone());
                }
            }
            cx.err(
                "E251",
                sets[n].1,
                n,
                yan_diag::message(
                    "E251",
                    &[("n", n), ("members", &members.join(" -> ").to_string())],
                ),
            );
            cyclic.extend(members);
        }
    }
    let mut out = m.clone();
    out.items.retain(
        |it| !matches!(&it.kind, j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Caps(_))),
    );
    for it in &mut out.items {
        match &mut it.kind {
            j::ItemKind::Type(t) if t.tparams.is_empty() => {
                if let j::TypeRhs::Newtype(ty) = &t.rhs {
                    it.decorators.push(newtype_mark(t.where_.clone()));
                    it.kind = j::ItemKind::Record(j::Record {
                        name: t.name.clone(),
                        tparams: Vec::new(),
                        doc: None,
                        fields: vec![j::Field {
                            decorators: Vec::new(),
                            vis: it.vis,
                            name: "value".into(),
                            ty: ty.clone(),
                            ty_span: Span::default(),
                            default: None,
                        }],
                        positional: 0,
                    });
                }
            }
            j::ItemKind::Func(f) | j::ItemKind::Lemma(f) => expand(f, &sets, &cyclic),
            j::ItemKind::Impl(i) => i
                .fns
                .iter_mut()
                .for_each(|(_, f)| expand(f, &sets, &cyclic)),
            j::ItemKind::Trait(t) => t
                .sigs
                .iter_mut()
                .chain(t.derived.iter_mut().flatten())
                .for_each(|(_, f)| expand(f, &sets, &cyclic)),
            _ => {}
        }
    }
    out
}

type Sets = HashMap<String, (Vec<j::CapRef>, Span)>;

fn set_name(c: &j::CapRef) -> Option<&str> {
    match c.path.as_slice() {
        [n] if c.alias.is_none() => Some(n),
        _ => None,
    }
}

/// Whether set `from` names set `to`, directly or through other sets.
fn reaches(sets: &Sets, from: &str, to: &str, seen: &mut Vec<String>) -> bool {
    if seen.iter().any(|s| s == from) {
        return false;
    }
    seen.push(from.to_owned());
    sets.get(from).is_some_and(|(cs, _)| {
        cs.iter()
            .filter_map(set_name)
            .any(|n| n == to || (sets.contains_key(n) && reaches(sets, n, to, seen)))
    })
}

fn expand(f: &mut j::FuncDef, sets: &Sets, cyclic: &[String]) {
    let Some(j::Uses::Caps(cs)) = &mut f.uses else {
        return;
    };
    let mut out = Vec::new();
    let mut seen = Vec::new();
    for c in cs.drain(..) {
        flatten(c, sets, cyclic, &mut seen, &mut out);
    }
    *cs = out;
}

fn flatten(
    c: j::CapRef,
    sets: &Sets,
    cyclic: &[String],
    seen: &mut Vec<String>,
    out: &mut Vec<j::CapRef>,
) {
    match set_name(&c).filter(|n| sets.contains_key(*n)) {
        Some(n) if cyclic.iter().any(|x| x == n) || seen.iter().any(|x| x == n) => {}
        Some(n) => {
            seen.push(n.to_owned());
            for m in sets[n].0.clone() {
                flatten(m, sets, cyclic, seen, out);
            }
        }
        None if !out.contains(&c) => out.push(c),
        None => {}
    }
}

/// One dependency as the manifest declares it: the kind of table, the local root name and the
/// requirement (R635).
#[derive(Clone, Debug, PartialEq)]
pub struct DepName {
    pub kind: DepKind,
    pub local: String,
    pub requirement: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DepKind {
    Normal,
    Dev,
    Tool,
}

impl DepKind {
    pub fn field(self) -> &'static str {
        match self {
            DepKind::Normal => "dependencies",
            DepKind::Dev => "dev_dependencies",
            DepKind::Tool => "tools",
        }
    }
}

/// What a package manifest (`package: Package = Package(...)`, 19.1) grants its modules.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Manifest {
    /// The capability ceiling; `None` when the manifest names none.
    pub capabilities: Option<Vec<String>>,
    /// The program-wide profile, `profile = "embedded"` (17.1, R320).
    pub profile: Option<String>,
    /// The capability bundle, `platform = "cli"` (7.4).
    pub platform: Option<String>,
    /// The function a panic calls on platform `freestanding`, `abort = "board.stop"` (17.1, RFC 0251).
    pub abort: Option<String>,
    /// Whether the field `abort` is there, whatever it holds (E018).
    pub has_abort: bool,
    /// The previews the package opts into (20.6).
    pub previews: Vec<String>,
    /// The requirements of `dependencies`, `dev_dependencies` and `tools`, as written (R642).
    pub requirements: Vec<String>,
    /// The package's own `name`.
    pub name: Option<String>,
    /// The required toolchain, `yan = "0.1.x"` (20.3).
    pub yan: Option<String>,
    /// Where `yan = ...` is written, for E025.
    pub yan_span: Span,
    /// The package's own `version`.
    pub version: Option<String>,
    /// The `edition` (20.4): `next` or a year.
    pub edition: Option<String>,
    /// The workspace members' directories, relative to the manifest (root only, 19.1).
    pub members: Vec<String>,
    /// The requirements of `dependencies` alone, the ones dependents inherit (R636).
    pub dependencies: Vec<String>,
    /// The requirements of `dev_dependencies` alone (R951).
    pub dev_dependencies: Vec<String>,
    /// The requirements of `tools` alone (R951).
    pub tools: Vec<String>,
    /// Whether `overrides` names any package (R636).
    pub has_overrides: bool,
    /// The `overrides` entries as written: key (`@org/name major`) and value (a path, R950).
    pub overrides: Vec<(String, String)>,
    /// The `bins` entries: tool name and the module path whose `main` it runs (RFC 0100 D1).
    pub bins: Vec<(String, String)>,
    /// The local root name and requirement of every entry of `dependencies`, `dev_dependencies` and
    /// `tools`, in that order (R635). A list entry is named by the last segment of its package name.
    pub dep_names: Vec<DepName>,
    /// The Python requirements of `python` (R638).
    pub python: Vec<String>,
    /// The packages the root consents to hold `ffi` modules or extern blocks (R1018).
    pub allow_ffi: Vec<String>,
    /// Set by the caller: the root of this package does not name it in its `allow_ffi` (E023).
    pub ffi_unconsented: bool,
}

impl Manifest {
    /// Whether its programs run on platform `freestanding`, which profile `embedded` implies (17.1).
    pub fn freestanding(&self) -> bool {
        self.platform.as_deref() == Some("freestanding")
            || self.profile.as_deref() == Some("embedded")
    }
}

/// The call [`bind_abort`] writes, a name that no source can.
pub(crate) const ABORT: &str = "std.panic.handled_by";

/// Gives the runtime the `abort` handler of `manifest` at the start of `m`'s `main` (RFC 0251 D1).
pub fn bind_abort(m: &mut j::Module, manifest: &Manifest) {
    let Some(path) = manifest.abort.as_ref().filter(|_| manifest.freestanding()) else {
        return;
    };
    let main = m.items.iter_mut().find_map(|it| match &mut it.kind {
        j::ItemKind::Func(f) if f.name == "main" => Some(f),
        _ => None,
    });
    let Some((at, body)) = main.and_then(|f| Some((f.name_span, f.body.as_mut()?))) else {
        return;
    };
    let expr = |kind| j::Expr {
        kind,
        span: at,
        paren: false,
    };
    let dotted = |path: &str| {
        let mut parts = path.split('.').map(str::to_owned);
        let first = expr(j::ExprKind::Name(parts.next().unwrap_or_default()));
        parts.fold(first, |e, p| expr(j::ExprKind::Attr(Box::new(e), p, at)))
    };
    let handler = j::Arg {
        name: None,
        kind: j::ArgKind::Expr(dotted(path)),
        span: at,
    };
    let call = j::ExprKind::Call(
        Box::new(expr(j::ExprKind::Name(ABORT.into()))),
        vec![handler],
    );
    body.stmts.insert(
        0,
        j::Stmt {
            kind: j::StmtKind::Expr(expr(call)),
            span: at,
        },
    );
}

/// The fields of the manifest table (19.1).
const MANIFEST_FIELDS: &[&str] = &[
    "name",
    "version",
    "edition",
    "yan",
    "dependencies",
    "dev_dependencies",
    "tools",
    "bins",
    "overrides",
    "python",
    "exclude",
    "capabilities",
    "platform",
    "abort",
    "allow_ffi",
    "native",
    "preview",
    "members",
    "approvers",
    "trust",
    "rebuilders",
    "min_release_age",
    "license",
    "license_policy",
    "profile",
    "embedded",
    "i18n",
];

/// E018: a `Package(...)` field outside the manifest table (R891).
pub(crate) fn fields(m: &j::Module, cx: &mut Cx) {
    let args = package_call(m).map(|(_, args)| args).unwrap_or_default();
    let mut names = std::collections::HashSet::new();
    let manifest_file = std::path::Path::new(cx.file)
        .file_name()
        .is_some_and(|n| n == "package.yag");
    let members_only = args.iter().any(|a| a.name.as_deref() == Some("members"));
    if manifest_file && !members_only {
        let span = m
            .items
            .iter()
            .find(|it| matches!(&it.kind, j::ItemKind::Const { name, .. } if name == "package"))
            .map(|it| it.span);
        for req in ["name", "version", "edition", "yan"] {
            if let Some(span) =
                span.filter(|_| !args.iter().any(|a| a.name.as_deref() == Some(req)))
            {
                cx.err(
                    "E018",
                    span,
                    "package",
                    yan_diag::message("E018.manifest_lacks", &[("req", req)]),
                );
            }
        }
    }
    for a in args {
        let Some(n) = &a.name else { continue };
        if !names.insert(n) {
            cx.err(
                "E018",
                a.span,
                "package",
                format!("duplicate package.yag field `{n}`"),
            );
        }
        if n == "abort" && !manifest(m).is_some_and(|p| p.abort.is_some() && p.freestanding()) {
            let msg = yan_diag::message("E018.abort", &[]);
            cx.err("E018", a.span, "package", msg);
        }
        if !MANIFEST_FIELDS.contains(&n.as_str()) {
            cx.err(
                "E018",
                a.span,
                "package",
                yan_diag::message("E018.manifest_field", &[("n", n)]),
            );
        }
    }
}

/// E144: a `package.yag` outside the data profile (17.3, R827).
pub(crate) fn profile(m: &j::Module, cx: &mut Cx) {
    let manifest_file = std::path::Path::new(cx.file)
        .file_name()
        .is_some_and(|n| n == "package.yag");
    if !manifest_file {
        return;
    }
    for (span, why) in yan_yag::profile::violations(m) {
        cx.err("E144", span, "package", why);
    }
}

/// E332: a manifest `edition` that is neither `next` nor a year of 2026 or later (20.4).
pub(crate) fn edition(m: &j::Module, cx: &mut Cx) {
    let Some(args) = package_args(m) else {
        return;
    };
    for a in args {
        let (Some(n), j::ArgKind::Expr(e)) = (&a.name, &a.kind) else {
            continue;
        };
        let j::ExprKind::Lit(j::Lit::Str { value, .. }) = &e.kind else {
            continue;
        };
        let year = value.len() == 4 && value.bytes().all(|b| b.is_ascii_digit());
        if n == "edition" && value != "next" && !(year && value.as_str() >= "2026") {
            cx.err(
                "E332",
                e.span,
                "package",
                yan_diag::message("E332", &[("value", value)]),
            );
        }
    }
}

/// The manifest a module declares at top level, as `package.yag` and script-form files do.
pub fn manifest(m: &j::Module) -> Option<Manifest> {
    let args = package_args(m)?;
    let strs = |name: &str| {
        args.iter().find_map(|a| match (&a.name, &a.kind) {
            (
                Some(n),
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::List(xs),
                    ..
                }),
            ) if n == name => Some(
                xs.iter()
                    .filter_map(|x| match &x.kind {
                        j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some(value.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
    };
    let reqs = |name: &str| -> Vec<String> {
        let value = args.iter().find_map(|a| match (&a.name, &a.kind) {
            (Some(n), j::ArgKind::Expr(e)) if n == name => Some(&e.kind),
            _ => None,
        });
        let lit = |e: &j::Expr| match &e.kind {
            j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some(value.clone()),
            _ => None,
        };
        match value {
            Some(j::ExprKind::List(xs)) => xs.iter().filter_map(lit).collect(),
            Some(j::ExprKind::Dict(kvs)) => kvs.iter().filter_map(|(_, v)| lit(v)).collect(),
            _ => Vec::new(),
        }
    };
    let dep_names = |name: &str, kind: DepKind| -> Vec<DepName> {
        let value = args.iter().find_map(|a| match (&a.name, &a.kind) {
            (Some(n), j::ArgKind::Expr(e)) if n == name => Some(&e.kind),
            _ => None,
        });
        let lit = |e: &j::Expr| match &e.kind {
            j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some(value.clone()),
            _ => None,
        };
        let entry = |local: Option<String>, requirement: String| {
            let package = requirement.split_whitespace().next().unwrap_or("");
            DepName {
                kind,
                local: local
                    .unwrap_or_else(|| package.rsplit('/').next().unwrap_or(package).to_owned()),
                requirement,
            }
        };
        match value {
            Some(j::ExprKind::List(xs)) => {
                xs.iter().filter_map(lit).map(|r| entry(None, r)).collect()
            }
            Some(j::ExprKind::Dict(kvs)) => kvs
                .iter()
                .filter_map(|(k, v)| Some(entry(Some(lit(k)?), lit(v)?)))
                .collect(),
            _ => Vec::new(),
        }
    };
    let pairs = |name: &str| -> Vec<(String, String)> {
        let value = args.iter().find_map(|a| match (&a.name, &a.kind) {
            (Some(n), j::ArgKind::Expr(e)) if n == name => Some(&e.kind),
            _ => None,
        });
        let lit = |e: &j::Expr| match &e.kind {
            j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some(value.clone()),
            _ => None,
        };
        match value {
            Some(j::ExprKind::Dict(kvs)) => kvs
                .iter()
                .filter_map(|(k, v)| Some((lit(k)?, lit(v)?)))
                .collect(),
            _ => Vec::new(),
        }
    };
    let string = |field: &str| {
        args.iter().find_map(|a| match (&a.name, &a.kind) {
            (
                Some(n),
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                    ..
                }),
            ) if n == field => Some(value.clone()),
            _ => None,
        })
    };
    Some(Manifest {
        name: string("name"),
        yan: string("yan"),
        yan_span: args
            .iter()
            .find_map(|a| match (&a.name, &a.kind) {
                (Some(n), j::ArgKind::Expr(e)) if n == "yan" => Some(e.span),
                _ => None,
            })
            .unwrap_or_default(),
        version: string("version"),
        edition: string("edition"),
        members: strs("members").unwrap_or_default(),
        dependencies: reqs("dependencies"),
        dev_dependencies: reqs("dev_dependencies"),
        tools: reqs("tools"),
        has_overrides: !reqs("overrides").is_empty(),
        overrides: pairs("overrides"),
        bins: pairs("bins"),
        dep_names: [
            ("dependencies", DepKind::Normal),
            ("dev_dependencies", DepKind::Dev),
            ("tools", DepKind::Tool),
        ]
        .into_iter()
        .flat_map(|(f, k)| dep_names(f, k))
        .collect(),
        python: strs("python").unwrap_or_default(),
        allow_ffi: strs("allow_ffi").unwrap_or_default(),
        ffi_unconsented: false,
        requirements: ["dependencies", "dev_dependencies", "tools"]
            .into_iter()
            .flat_map(reqs)
            .collect(),
        capabilities: strs("capabilities"),
        previews: strs("preview").unwrap_or_default(),
        profile: string("profile"),
        platform: string("platform"),
        abort: string("abort"),
        has_abort: args.iter().any(|a| a.name.as_deref() == Some("abort")),
    })
}

/// The arguments of the manifest constant (19.1), or `None` when a named
/// argument repeats.
pub fn package_args(m: &j::Module) -> Option<&[j::Arg]> {
    let (_, args) = package_call(m)?;
    let mut names = std::collections::HashSet::new();
    args.iter()
        .all(|a| a.name.as_ref().is_none_or(|n| names.insert(n)))
        .then_some(args)
}

/// The callee and arguments of the manifest constant, for source-preserving edits.
pub fn package_call(m: &j::Module) -> Option<(&j::Expr, &[j::Arg])> {
    let value = m.items.iter().find_map(|it| match &it.kind {
        j::ItemKind::Const { name, value, .. } if name == "package" => Some(value),
        _ => None,
    })?;
    let j::ExprKind::Call(f, args) = &value.kind else {
        return None;
    };
    if !matches!(&f.kind, j::ExprKind::Name(n) if n == "Package") {
        return None;
    }
    Some((f, args))
}

/// The module without its manifest constant, which is package data rather than an item.
pub(crate) fn without_manifest(m: &mut j::Module) {
    m.items
        .retain(|it| !matches!(&it.kind, j::ItemKind::Const { name, .. } if name == "package"));
}

/// E314: a function uses a capability the package's ceiling leaves out (19.1).
pub(crate) fn ceiling(m: &j::Module, caps: &[String], cx: &mut Cx) {
    for it in m.items.iter().filter(|it| !it.span.is_pulled()) {
        // A dependency is checked against its own manifest by the package driver (R1133).
        // A foreign library is a capability whatever its items say; `uses none` never exempts it
        // (12.2, R673).
        if let j::ItemKind::Extern(x) = &it.kind {
            if !caps.contains(&x.lib) {
                cx.err(
                    "E314",
                    it.span,
                    &x.lib,
                    yan_diag::message("E314.library_outside_package", &[("lib", &x.lib)]),
                );
            }
            continue;
        }
        let methods: Vec<_> = match &it.kind {
            j::ItemKind::Func(f) => vec![f],
            j::ItemKind::Impl(i) => i.fns.iter().map(|(_, f)| f).collect(),
            j::ItemKind::Trait(t) => t
                .sigs
                .iter()
                .filter_map(|(_, f)| f.body.as_ref().map(|_| f))
                .chain(t.derived.iter().flatten().map(|(_, f)| f))
                .collect(),
            _ => continue,
        };
        for f in methods {
            let Some(j::Uses::Caps(cs)) = &f.uses else {
                continue;
            };
            for c in cs {
                let n = c.path.join(".");
                let cap = if n.starts_with(char::is_uppercase) {
                    crate::cap_binding(&n)
                } else {
                    n.clone()
                };
                if caps.contains(&cap) {
                    continue;
                }
                let line = cx
                    .src
                    .lines()
                    .nth(f.name_span.line as usize - 1)
                    .unwrap_or("");
                let after = line.find(" uses ").map_or(0, |k| k + 6);
                let col = word_at(line, after, &n).map_or(f.name_span.col, |k| k as u32 + 1);
                let at = Span {
                    line: f.name_span.line,
                    col,
                    end_line: f.name_span.line,
                    end_col: col + n.len() as u32,
                };
                cx.err(
                    "E314",
                    at,
                    &f.name,
                    yan_diag::message("E314.outside_package_s", &[("n", &n)]),
                );
            }
        }
    }
}

/// The byte offset of `w` as a whole word in `line`, at or after `from`.
fn word_at(line: &str, from: usize, w: &str) -> Option<usize> {
    let ident = |c: char| c.is_alphanumeric() || c == '_';
    line[from.min(line.len())..]
        .match_indices(w)
        .map(|(k, _)| k + from)
        .find(|&k| {
            !line[..k].chars().next_back().is_some_and(ident)
                && !line[k + w.len()..].chars().next().is_some_and(ident)
        })
}

#[cfg(test)]
mod ceiling_selftest {
    #[test]
    fn executable_methods_use_the_packages_ceiling() {
        let src = r#"trait Display:
    def show(self: Self) uses io:
        io.print("default")
    def show_other(self: Self) uses io: ...
class Note:
    n: int
impl Display for Note:
    def show_other(self: Self) uses io:
        io.print("method")
"#;
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let manifest = crate::Manifest {
            capabilities: Some(Vec::new()),
            ..Default::default()
        };
        let (_, _, d) = crate::elaborate_in(
            "t.yag",
            src,
            &m.unwrap(),
            crate::Options::default(),
            Some(manifest),
        )
        .unwrap_or_else(|e| panic!("{}", e.what));
        let sites: Vec<_> = d
            .iter()
            .filter(|d| d.code == "E314")
            .map(|d| d.span.line)
            .collect();
        assert_eq!(sites, [2, 8], "{d:?}");
    }
}
