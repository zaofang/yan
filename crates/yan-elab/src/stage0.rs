//! Stage-0 constants (10.4): `let x: T = #e` is evaluated on the interpreter and its value
//! materialized as the constant.

use std::path::{Component, Path, PathBuf};

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;
use yan_interp::{Limits, Stage0, Stop};

use crate::{Cx, Globals, R, lower, unsupported};

/// Host policy for stage-zero evaluations during one analysis.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Analysis {
    #[default]
    Batch,
    Playground,
    Editor,
}

thread_local! {
    static HOST: std::cell::Cell<Option<Limits>> = const { std::cell::Cell::new(None) };
    static SERVED: std::cell::RefCell<Option<PathBuf>> = const { std::cell::RefCell::new(None) };
}

/// Confines compile-time file reads (`#embed`) to the served root for `f`, including any nested
/// elaboration it performs; `None` keeps the ordinary package-root rule.
pub fn with_served_root<T>(root: Option<&Path>, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<PathBuf>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SERVED.set(self.0.take());
        }
    }
    let _restore = Restore(SERVED.replace(root.map(Path::to_owned)));
    f()
}

/// Installs a host ceiling for an analysis, including any nested elaboration it performs.
pub fn with_analysis<T>(analysis: Analysis, f: impl FnOnce() -> T) -> T {
    let host = match analysis {
        Analysis::Batch => return f(),
        Analysis::Playground => Limits {
            depth: 128,
            steps: 100_000,
            heap: 16 << 20,
            deadline: None,
        },
        Analysis::Editor => Limits {
            depth: 256,
            steps: 500_000,
            heap: 32 << 20,
            deadline: Some(std::time::Instant::now() + std::time::Duration::from_millis(250)),
        },
    };
    struct Restore(Option<Limits>);
    impl Drop for Restore {
        fn drop(&mut self) {
            HOST.set(self.0);
        }
    }
    let _restore = Restore(HOST.replace(Some(host)));
    f()
}

pub(crate) fn host_limits(requested: Limits) -> Limits {
    let batch = Limits {
        heap: 2 << 30,
        ..requested
    };
    requested.capped_by(HOST.get().unwrap_or(batch))
}

pub(crate) fn unroll_budget() -> yan_core::budget::Work {
    yan_core::budget::Work::new(host_limits(Limits::stage0()).steps.min(100_000) as usize)
}

pub(crate) fn expansion_limit<T>(resource: &str) -> R<T> {
    crate::refuse(
        "E261",
        yan_diag::message("stage0.stage_evaluation_exceeded", &[("what", resource)]),
    )
}

/// The value of the stage-0 constant `name = #e`, or none after reporting why it has none.
pub(crate) fn constant(
    g: &Globals,
    it: &j::Item,
    name: &str,
    e: &j::Expr,
    at: Span,
    items: &[y::Item],
    cx: &mut Cx,
) -> R<Option<y::ConstVal>> {
    if let j::ExprKind::Call(f, args) = &e.kind
        && matches!(&f.kind, j::ExprKind::Name(n) if n == "embed")
    {
        return embed(name, args, cx);
    }
    let j::ItemKind::Const { ty, .. } = &it.kind else {
        unreachable!("a constant")
    };
    let fname = format!("__stage0_{name}");
    if let Some(owner) = cx.links.homes.get(name).cloned() {
        cx.links.homes.insert(fname.clone(), owner);
    }
    let f = j::FuncDef {
        unsafe_at: None,
        name: fname.clone(),
        name_span: at,
        tparams: Vec::new(),
        params: Vec::new(),
        ret: Some(j::RetType {
            ty: Some(ty.clone()),
            fail: Vec::new(),
            from: Vec::new(),
        }),
        uses: None,
        body: Some(j::Body {
            doc: None,
            contracts: Vec::new(),
            stmts: vec![j::Stmt {
                kind: j::StmtKind::Return(Some(e.clone())),
                span: at,
            }],
        }),
        infer_fail: false,
    };
    let errors = |cx: &Cx| {
        cx.diags
            .iter()
            .filter(|d| d.severity == yan_diag::Severity::Error)
            .count()
    };
    let before = errors(cx);
    let sig = crate::sig(g, &f, cx)?;
    let fd = lower::function(g, &f, &sig, false, cx)?;
    if errors(cx) > before {
        return Ok(None);
    }
    let mut module = y::Module {
        header: Vec::new(),
        path: vec!["stage0".into()],
        items: items.to_vec(),
    };
    module.items.push(y::Item {
        attrs: Vec::new(),
        kind: y::ItemKind::Fn(fd),
        span: at,
    });
    if cx.untrusted {
        cx.err("E261", at, name, yan_diag::message("E261", &[]));
        return Ok(None);
    }
    let (std_fns, std_records) = (&g.std_fns, &g.std_records);
    let (std_fn, std_record) = (
        |n: &str| std_fns.contains(n),
        |n: &str| std_records.contains(n),
    );
    let ran = {
        let access = crate::package::reflects(&cx.links.homes, &std_fn, &std_record);
        let (r, steps) = yan_interp::stage0(&module, &module, &fname, limits(it)?, &access);
        crate::stage0_profile::add(cx.file, at, &format!("`{name}`"), steps);
        r
    };
    let (code, msg) = match ran {
        Ok(Stage0::Value(v)) => return Ok(Some(v)),
        Ok(Stage0::Type(_)) => ("E262", yan_diag::message("stage0.type_cross_into", &[])),
        Ok(Stage0::Decls(_)) => ("E262", yan_diag::message("stage0.decl_cross_into", &[])),
        Ok(Stage0::NotMaterializable(what)) => (
            "E262",
            yan_diag::message("stage0.not_materializable", &[("what", what)]),
        ),
        // A layout query with no answer (RFC 0083 D3).
        Err(Stop::Panic(p)) if p.kind == yan_interp::LAYOUT_DEFAULT && (cx.ffi || cx.std) => {
            return unsupported(yan_diag::message(
                "E017.stage_byte_layout",
                &[("message", &p.message.to_string())],
            ));
        }
        Err(Stop::Panic(p)) if p.kind == yan_interp::LAYOUT_DEFAULT => ("E914", p.message),
        Err(Stop::Panic(p)) if p.kind == yan_interp::NO_LAYOUT => ("E915", p.message),
        Err(Stop::Panic(p)) if p.kind == yan_interp::NO_FIELD => ("E203", p.message),
        Err(Stop::Panic(p)) if p.kind == yan_interp::STAGE0_EXTERN => {
            ("E268", extern_diagnostic(&p.message, name))
        }
        Err(Stop::Panic(p)) => (
            "E260",
            yan_diag::message(
                "stage0.stage_evaluation_panicked",
                &[
                    ("kind", &p.kind.to_string()),
                    ("message", &p.message.to_string()),
                ],
            ),
        ),
        Err(Stop::Limit(what)) => (
            "E261",
            yan_diag::message("stage0.stage_evaluation_exceeded", &[("what", what)]),
        ),
        Err(Stop::Unsupported(what)) => {
            return unsupported(yan_diag::message(
                "E017.stage",
                &[("what", &what.to_string())],
            ));
        }
    };
    cx.err(code, at, name, msg);
    Ok(None)
}

pub(crate) fn extern_diagnostic(what: &str, callee: &str) -> String {
    yan_diag::message("E268", &[("what", what), ("callee", callee)])
}

/// An item may request a per-evaluation budget within the host ceiling.
pub(crate) fn limits(it: &j::Item) -> R<Limits> {
    let mut l = Limits::stage0();
    for d in it.decorators.iter().filter(|d| d.path == ["limit"]) {
        for a in d.args.iter().flatten() {
            let j::ArgKind::Expr(j::Expr {
                kind: j::ExprKind::Lit(j::Lit::Int(n)),
                ..
            }) = &a.kind
            else {
                return unsupported(yan_diag::message("E017.limit_value_integer", &[]));
            };
            let n: u64 = n.replace('_', "").parse().or_else(|_| {
                crate::unsupported(yan_diag::message(
                    "E017.limit_value",
                    &[("n", &n.to_string())],
                ))
            })?;
            match a.name.as_deref() {
                Some("stage0_depth") => l.depth = usize::try_from(n).unwrap_or(usize::MAX),
                Some("stage0_steps") => l.steps = n,
                Some("stage0_heap") => l.heap = usize::try_from(n).unwrap_or(usize::MAX),
                _ => return unsupported(yan_diag::message("E017.limit", &[])),
            }
        }
    }
    Ok(host_limits(l))
}

/// `#embed(path)`: the file's text, from inside the package root (E267). The root is the
/// nearest directory above the module with a `yan.toml`, else the module's own directory.
fn embed(name: &str, args: &[j::Arg], cx: &mut Cx) -> R<Option<y::ConstVal>> {
    let [
        j::Arg {
            kind:
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                    span,
                    ..
                }),
            ..
        },
    ] = args
    else {
        return unsupported(yan_diag::message("E017.embed_other_than", &[]));
    };
    let dir = Path::new(cx.file)
        .parent()
        .filter(|d| !d.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let served = SERVED.with_borrow(Clone::clone);
    let root = dir
        .ancestors()
        .take_while(|d| served.as_deref().is_none_or(|s| d.starts_with(s)))
        .find(|d| d.join("yan.toml").is_file())
        .unwrap_or(dir);
    let outside_root = |cx: &mut Cx| {
        cx.err(
            "E267",
            *span,
            name,
            yan_diag::message("E267", &[("value", value)]),
        );
        Ok(None)
    };
    let path = normalize(&dir.join(value));
    if path.starts_with("..") || !path.starts_with(normalize(root)) {
        return outside_root(cx);
    }
    let failed = |e: &dyn std::fmt::Display| {
        unsupported(yan_diag::message(
            "E017.embedding",
            &[("path", &path.display().to_string()), ("e", &e.to_string())],
        ))
    };
    // Beneath a served root the file is read from that root without following a symlink.
    if let Some(served) = &served {
        if !path.starts_with(served) {
            return outside_root(cx);
        }
        return match yan_rt::beneath::read_source(served, &path) {
            Ok(text) => Ok(Some(y::ConstVal::Lit(y::Literal::Str(text)))),
            Err(e) => failed(&e),
        };
    }
    // Resolve the normalized path, and only open the resolved target after checking it.
    let target = match (path.canonicalize(), root.canonicalize()) {
        (Ok(target), Ok(root)) if target.starts_with(&root) => Ok(target),
        (Ok(_), Ok(_)) => return outside_root(cx),
        (Err(e), _) | (_, Err(e)) => Err(e),
    };
    match target.and_then(std::fs::read_to_string) {
        Ok(text) => Ok(Some(y::ConstVal::Lit(y::Literal::Str(text)))),
        Err(e) => failed(&e),
    }
}

/// `p` with `.` and `..` resolved lexically.
fn normalize(p: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for c in p.components() {
        match c {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            c => out.push(c),
        }
    }
    out
}

/// The module's stage-0 constants `name = #e` with their expressions, each after the stage-0
/// constants it reads, directly or through the module's functions it calls, so a constant's value
/// does not depend on item order (16.5, law 4). A cycle is left in source order, where the read
/// that closes it reports the unbound name.
pub(crate) fn in_dependency_order(items: &[j::Item]) -> Vec<(&j::Item, &str, &j::Expr)> {
    use std::collections::{BTreeSet, HashMap, HashSet};
    let stage0: Vec<(&j::Item, &str, &j::Expr)> = items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Const {
                name,
                value:
                    j::Expr {
                        kind: j::ExprKind::Stage(e),
                        ..
                    },
                ..
            } => Some((it, name.as_str(), &**e)),
            _ => None,
        })
        .collect();
    let bodies: HashMap<&str, &[j::Stmt]> = items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Func(f) => f.body.as_ref().map(|b| (f.name.as_str(), &b.stmts[..])),
            _ => None,
        })
        .collect();
    fn names<'e>(e: &'e j::Expr, out: &mut BTreeSet<&'e str>) {
        lower::walk(e, &mut |e| {
            if let j::ExprKind::Name(n) = &e.kind {
                out.insert(n.as_str());
            }
        });
    }
    fn stmt_names<'e>(stmts: &'e [j::Stmt], out: &mut BTreeSet<&'e str>) {
        for s in stmts {
            lower::stmt_exprs(s).into_iter().for_each(|e| names(e, out));
            lower::sub_blocks(s)
                .into_iter()
                .for_each(|b| stmt_names(b, out));
        }
    }
    let index: HashMap<&str, usize> = stage0.iter().enumerate().map(|(i, c)| (c.1, i)).collect();
    // The stage-0 constants each one reads, through the functions it reaches.
    let reads: Vec<BTreeSet<usize>> = stage0
        .iter()
        .map(|(_, _, e)| {
            let mut seen = BTreeSet::new();
            names(e, &mut seen);
            let mut called = HashSet::new();
            while let Some(f) = seen
                .iter()
                .copied()
                .find(|n| bodies.contains_key(n) && !called.contains(n))
            {
                called.insert(f);
                stmt_names(bodies[f], &mut seen);
            }
            seen.iter().filter_map(|n| index.get(n).copied()).collect()
        })
        .collect();
    fn visit(i: usize, reads: &[BTreeSet<usize>], state: &mut [u8], out: &mut Vec<usize>) {
        if state[i] != 0 {
            return;
        }
        state[i] = 1;
        for &d in &reads[i] {
            visit(d, reads, state, out);
        }
        state[i] = 2;
        out.push(i);
    }
    let (mut state, mut order) = (vec![0; stage0.len()], Vec::new());
    for i in 0..stage0.len() {
        visit(i, &reads, &mut state, &mut order);
    }
    order.into_iter().map(|i| stage0[i]).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hir(source: &str) -> j::Module {
        let (ast, d) = yan_yn::parse("budget.yn", source);
        assert!(d.is_empty(), "{d:?}");
        let (h, d) = yan_yn::lower("budget.yn", source, &ast).expect("lowers");
        assert!(d.is_empty(), "{d:?}");
        h
    }

    fn request(source: &str) -> Limits {
        limits(&hir(source).items[0]).expect("valid decorator")
    }

    #[test]
    fn nested_loop_iterations_and_statements_share_the_budget() {
        let source = "sum_it() -> int =\n  var t = 0\n  #for i in [1, 2]\n    #for j in [3, 4]\n      t += i + j\n  t\n";
        let m = hir(source);
        let opts = crate::Options {
            yn: true,
            ..Default::default()
        };
        let result = with_analysis(Analysis::Playground, || {
            HOST.set(Some(Limits {
                steps: 6,
                ..Limits::stage0()
            }));
            crate::elaborate("budget.yn", source, &m, opts)
        });
        match result {
            Ok((_, d)) => assert!(d.iter().any(|d| d.code == "E261"), "{d:?}"),
            Err(d) => assert_eq!(d.code, Some("E261")),
        }
    }

    #[test]
    fn playground_requests_cannot_raise_the_host_ceiling() {
        let source = "@limit(stage0_steps: 1000000000, stage0_heap: 1000000000)\nlet x: int = #1\n";
        let requested = with_analysis(Analysis::Playground, || request(source));
        assert_eq!(requested.steps, 100_000);
        assert_eq!(requested.heap, 16 << 20);
    }

    #[test]
    fn editor_requests_inherit_the_analysis_deadline() {
        let source = "@limit(stage0_depth: 100000, stage0_steps: 1000000000)\nlet x: int = #1\n";
        let requested = with_analysis(Analysis::Editor, || request(source));
        assert_eq!(requested.steps, 500_000);
        assert_eq!(requested.depth, 256);
        assert!(requested.deadline.is_some());
        assert!(request(source).deadline.is_none());
    }

    #[test]
    fn heap_defaults_to_one_gib_and_accepts_a_request_in_bytes() {
        assert_eq!(request("let x: int = #1\n").heap, 1 << 30);
        assert_eq!(
            request("@limit(stage0_heap: 4_096)\nlet x: int = #1\n").heap,
            4096
        );
    }
}
