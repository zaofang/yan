//! Extern blocks, `unsafe`, inline assembly and `@export` (12).

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals, P, R, Sig, unsupported};

/// The `core.ffi` types beyond the C scalars.
pub(crate) const FOREIGN: [&str; 6] = ["Ptr", "CStr", "CString", "Owned", "View", "MutView"];

/// Functions with returns-twice semantics (12.5, E906).
const RETURNS_TWICE: [&str; 6] = [
    "setjmp",
    "_setjmp",
    "sigsetjmp",
    "savectx",
    "vfork",
    "getcontext",
];

/// A C scalar of `core.ffi` (12.3), from the target description (RFC 0083 D4).
pub(crate) fn c_scalar(name: &str) -> Option<Ty> {
    Some(match yan_core::target::Target::host().c_scalar(name)? {
        "int" => Ty::Int,
        "float" => Ty::Float,
        "unit" => Ty::Unit,
        "i8" => Ty::Fixed("i8"),
        "u8" => Ty::Fixed("u8"),
        "i16" => Ty::Fixed("i16"),
        "u16" => Ty::Fixed("u16"),
        "i32" => Ty::Fixed("i32"),
        "u32" => Ty::Fixed("u32"),
        "u64" => Ty::Fixed("u64"),
        "f32" => Ty::Fixed("f32"),
        other => unreachable!("target description scalar `{other}`"),
    })
}

/// A type that may cross an extern signature (12.3, E904).
fn is_c(g: &Globals, t: &Ty) -> bool {
    match t {
        Ty::Int | Ty::Float | Ty::Fixed(_) | Ty::Bool | Ty::Unit | Ty::Err => true,
        Ty::Foreign("View" | "MutView", ts) => ts.iter().all(|t| is_c_elem(g, t)),
        Ty::Foreign(..) => true,
        Ty::Fn(_, ps, r) => ps.iter().all(|p| is_c(g, p)) && is_c(g, r),
        Ty::Option(t) => matches!(**t, Ty::Fn(..) | Ty::Foreign("Ptr" | "Owned", _)),
        Ty::Data(n) => g.is_layout_c(n),
        _ => false,
    }
}

/// The element of a `View` or `MutView` that crosses (12.5): it lies in a C array, so it is a C
/// value type, not `c_void`, a callback or another view (12.3, E904).
fn is_c_elem(g: &Globals, t: &Ty) -> bool {
    !matches!(
        t,
        Ty::Unit | Ty::Fn(..) | Ty::Foreign("View" | "MutView", _)
    ) && is_c(g, t)
}

/// Why the parameter type `t` cannot cross an extern signature (E904).
fn not_c(t: &Ty) -> String {
    match t {
        Ty::Foreign(v @ ("View" | "MutView"), _) => yan_diag::message("E904.view", &[("v", v)]),
        _ => yan_diag::message("E904", &[("t", &t.to_string())]),
    }
}

/// A type of the C profile `yan_abi_v1` (12.7). An owned `List` or `str` crosses only when
/// owned: as a `take` parameter or a result (SPEC_QUESTIONS).
fn is_profile(g: &Globals, t: &Ty, owned: bool) -> bool {
    match t {
        Ty::Int | Ty::Float | Ty::Fixed(_) | Ty::Bool | Ty::Char | Ty::Unit | Ty::Err => true,
        Ty::Str | Ty::List(_) => owned,
        Ty::Foreign("View" | "MutView", ts) => ts.iter().all(|t| is_profile(g, t, true)),
        Ty::Option(t) => is_profile(g, t, owned),
        Ty::Tuple(ts) => ts.iter().all(|t| is_profile(g, t, owned)),
        Ty::Data(n) => {
            let fields = g.records.get(n).into_iter().flatten().map(|f| &f.ty);
            let variants = g.sums.get(n).into_iter().flatten();
            let mut all = fields.chain(variants.flat_map(|(_, fs)| fs.iter().map(|f| &f.ty)));
            all.all(|t| is_profile(g, t, true))
        }
        _ => false,
    }
}

/// The built-in capability names (7.1), which a library's capability must not shadow.
const BUILTIN_CAPABILITIES: [&str; 22] = [
    "alloc",
    "sched",
    "rand",
    "fault",
    "io",
    "log",
    "metrics",
    "net",
    "fs",
    "tmp",
    "time",
    "env",
    "proc",
    "signals",
    "crypto_rand",
    "py",
    "toolchain",
    "nondet",
    "shield",
    "gpu",
    "critical_section",
    "cluster",
];

/// Registers an extern block's functions as callable and checks its declarations.
pub(crate) fn collect(g: &mut Globals, x: &j::Extern, at: Span, cx: &mut Cx) -> R<()> {
    if BUILTIN_CAPABILITIES.contains(&x.lib.as_str()) {
        cx.err(
            "E913",
            at,
            &x.lib,
            yan_diag::message("E913", &[("lib", &x.lib)]),
        );
    }
    if let Some(link) = x.link.as_deref().filter(|l| !yan_rt::ffi::valid_link(l)) {
        cx.err(
            "E919",
            at,
            &x.lib,
            yan_diag::message("E919", &[("link", link)]),
        );
    }
    if !cx.ffi {
        cx.err("E902", at, &x.lib, yan_diag::message("E902", &[]));
    }
    for xi in &x.items {
        let j::XItem::Fn {
            attrs,
            safe,
            name,
            name_span,
            params,
            variadic,
            ret,
            uses_none,
            ..
        } = xi
        else {
            continue;
        };
        if RETURNS_TWICE.contains(&name.as_str()) {
            cx.err(
                "E906",
                *name_span,
                name,
                yan_diag::message("E906", &[("name", name)]),
            );
        }
        let mut ps = Vec::new();
        for p in params {
            let t = g.ty(&p.ty, cx, p.ty_span)?;
            if !is_c(g, &t) {
                cx.err("E904", p.ty_span, name, not_c(&t));
            }
            ps.push(P {
                name: p.name.clone(),
                conv: if matches!(t, Ty::Foreign("MutView", _)) {
                    y::Conv::Inout
                } else {
                    y::Conv::Let
                },
                ty: t,
                default: None,
                positional: true,
                span: p.ty_span,
            });
        }
        let ret = match ret {
            Some((t, sp)) => {
                let t = g.ty(t, cx, *sp)?;
                if !is_c(g, &t) {
                    cx.err(
                        "E904",
                        *sp,
                        name,
                        yan_diag::message("E904.c_type", &[("t", &t.to_string())]),
                    );
                }
                t
            }
            None => Ty::Unit,
        };
        let fail = slot_check(attrs, &ret, name, cx).then(|| Ty::Data("SysError".into()));
        for d in attrs.iter().filter(|d| d.path == ["thread_affine"]) {
            cx.err("E921", d.span, name, yan_diag::message("E921", &[]));
        }
        g.externs.insert(name.clone(), (*safe, *variadic));
        g.fns.insert(
            name.clone(),
            Sig {
                tparams: Vec::new(),
                params: ps,
                ret,
                fail,
                caps: if *uses_none {
                    Vec::new()
                } else {
                    vec![x.lib.clone()]
                },
                cap_tys: Vec::new(),
                from: Vec::new(),
                ghosts: Vec::new(),
            },
        );
    }
    Ok(())
}

/// The error-slot markers (RFC 0135 D1, D2).
pub(crate) const SLOTS: [&str; 2] = ["errno", "last_error"];

/// Whether the extern item `name` reads an error slot, so fails with `SysError`; E920 for a
/// marker that is malformed or does not fit the result `ret`.
fn slot_check(attrs: &[j::Decorator], ret: &Ty, name: &str, cx: &mut Cx) -> bool {
    let marks: Vec<&j::Decorator> = attrs
        .iter()
        .filter(|d| matches!(d.path.as_slice(), [p] if SLOTS.contains(&p.as_str())))
        .collect();
    let [d] = marks.as_slice() else {
        if let Some(d) = marks.get(1) {
            cx.err("E920", d.span, name, yan_diag::message("E920.twice", &[]));
        }
        return !marks.is_empty();
    };
    let marker = d.path[0].as_str();
    let bad = |cx: &mut Cx, key: &str| {
        cx.err(
            "E920",
            d.span,
            name,
            yan_diag::message(key, &[("marker", marker), ("t", &ret.to_string())]),
        );
    };
    // The host is the only target (RFC 0083 D4).
    if marker == "last_error" && !cfg!(windows) {
        bad(cx, "E920.last_error");
    } else if *ret == Ty::Unit {
        bad(cx, "E920.no_result");
    } else {
        let arg = match d.args.as_deref() {
            None | Some([]) => return true,
            Some(
                [
                    j::Arg {
                        name: None,
                        kind: j::ArgKind::Expr(e),
                        ..
                    },
                ],
            ) => Some(e),
            Some(_) => None,
        };
        let int = |e: &j::Expr| match &e.kind {
            j::ExprKind::Lit(j::Lit::Int(_)) => true,
            j::ExprKind::Unary("-", x) => matches!(x.kind, j::ExprKind::Lit(j::Lit::Int(_))),
            _ => false,
        };
        let pointer = matches!(ret, Ty::Foreign("Ptr" | "Owned", _) | Ty::Option(_));
        match arg.map(|e| &e.kind) {
            Some(j::ExprKind::Name(n)) if n == "null" && pointer => {}
            Some(_) if arg.is_some_and(int) && matches!(ret, Ty::Int | Ty::Fixed(_)) => {
                let negative = matches!(arg.map(|e| &e.kind), Some(j::ExprKind::Unary(..)));
                if negative && matches!(ret, Ty::Fixed(t) if t.starts_with('u')) {
                    bad(cx, "E920");
                }
            }
            _ => bad(cx, "E920"),
        }
    }
    true
}

pub(crate) fn lower(g: &Globals, x: &j::Extern, cx: &mut Cx) -> R<y::Extern> {
    let mut items = Vec::new();
    for xi in &x.items {
        items.push(match xi {
            j::XItem::Fn {
                attrs,
                safe,
                name,
                name_span,
                params,
                variadic,
                uses_none,
                nonblocking,
                ..
            } => {
                let sig = &g.fns[name];
                let named: Vec<(&str, &Ty)> = sig
                    .params
                    .iter()
                    .map(|p| (p.name.as_str(), &p.ty))
                    .collect();
                let attrs = crate::access::lower(name, attrs, &named, &sig.ret, *name_span, cx)?;
                let params = params
                    .iter()
                    .zip(&sig.params)
                    .map(|(p, s)| match (&s.ty, p.callback) {
                        (Ty::Fn(_, ps, r), Some(c)) => y::XParam::Callback {
                            name: p.name.clone(),
                            escaping: c == j::Callback::Escaping,
                            ty: y::FnType {
                                params: ps.iter().map(|t| (y::Conv::Let, t.core())).collect(),
                                ret: Box::new(r.core()),
                                uses: None,
                                fail: None,
                            },
                        },
                        (t, _) => y::XParam::Value {
                            name: p.name.clone(),
                            ty: t.core(),
                        },
                    })
                    .collect();
                y::XItem::Fn {
                    attrs,
                    safe: *safe,
                    name: name.clone(),
                    params,
                    variadic: *variadic,
                    ret: sig.ret.core(),
                    from: Vec::new(),
                    uses_none: *uses_none,
                    nonblocking: *nonblocking,
                }
            }
            j::XItem::Static {
                safe,
                name,
                ty,
                ty_span,
            } => y::XItem::Static {
                safe: *safe,
                name: name.clone(),
                ty: g.ty(ty, cx, *ty_span)?.core(),
            },
            j::XItem::Type { .. } => {
                return unsupported(yan_diag::message("E017.extern_types", &[]));
            }
        });
    }
    Ok(y::Extern {
        abi: x.abi.clone(),
        lib: x.lib.clone(),
        link: x.link.clone(),
        items,
    })
}

/// E907: an `@export` item is `pub` and its signature uses only C profile types.
pub(crate) fn export(g: &Globals, it: &j::Item, cx: &mut Cx) -> R<()> {
    let j::ItemKind::Func(f) = &it.kind else {
        return unsupported(yan_diag::message("E017.export_item_function", &[]));
    };
    if !it.vis.is_pub() {
        cx.err(
            "E907",
            f.name_span,
            &f.name,
            yan_diag::message("E907", &[("name", &f.name)]),
        );
    }
    let sig = &g.fns[&f.name];
    for p in &sig.params {
        if !is_profile(g, &p.ty, p.conv == y::Conv::Sink) {
            let at = type_after(cx.src, p.span);
            cx.err(
                "E907",
                at,
                &f.name,
                yan_diag::message("E907.c_profile_type", &[("text", cx.text(at))]),
            );
        }
    }
    if !is_profile(g, &sig.ret, true) {
        cx.err(
            "E907",
            f.name_span,
            &f.name,
            yan_diag::message("E907.result_c_profile", &[("ret", &sig.ret.to_string())]),
        );
    }
    Ok(())
}

/// The type written after a parameter's name: `xs: List[int]` from the span of `xs`.
fn type_after(src: &str, name: Span) -> Span {
    let line = src.lines().nth(name.line as usize - 1).unwrap_or("");
    let from = (name.col as usize - 1).min(line.len());
    let Some(colon) = line[from..].find(':') else {
        return name;
    };
    let rest = &line[from + colon + 1..];
    let col = (from + colon + 1 + rest.len() - rest.trim_start().len() + 1) as u32;
    let len = rest
        .trim_start()
        .find([',', ')', '='])
        .unwrap_or(rest.trim_start().len());
    Span {
        line: name.line,
        col,
        end_line: name.line,
        end_col: col + rest.trim_start()[..len].trim_end().chars().count() as u32,
    }
}

/// Register classes and explicit registers of the target (12.9, E911).
pub(crate) fn register_ok(class: bool, name: &str) -> bool {
    let classes: &[&str] = if cfg!(target_arch = "aarch64") {
        &["reg", "vreg", "vreg_low16", "preg"]
    } else {
        &[
            "reg", "reg_abcd", "reg_byte", "xmm_reg", "ymm_reg", "zmm_reg", "kreg",
        ]
    };
    if class {
        return classes.contains(&name);
    }
    if cfg!(target_arch = "aarch64") {
        let num = |p: &str, n: u32| {
            name.strip_prefix(p)
                .and_then(|d| d.parse::<u32>().ok())
                .is_some_and(|d| d < n)
        };
        return ["x", "w"].iter().any(|p| num(p, 31))
            || ["v", "q", "d", "s", "h", "b"].iter().any(|p| num(p, 32))
            || ["sp", "lr", "fp", "xzr", "wzr"].contains(&name);
    }
    let base = [
        "ax", "bx", "cx", "dx", "si", "di", "bp", "sp", "al", "bl", "cl", "dl", "ah", "bh", "ch",
        "dh",
    ];
    let wide = |p: &str| name.strip_prefix(p).is_some_and(|r| base.contains(&r));
    let numbered = |p: &str, ns: std::ops::Range<u32>, suffixes: &[&str]| {
        ns.into_iter()
            .any(|n| suffixes.iter().any(|s| name == format!("{p}{n}{s}")))
    };
    base.contains(&name)
        || wide("e")
        || wide("r")
        || ["sil", "dil", "bpl", "spl"].contains(&name)
        || numbered("r", 8..16, &["", "d", "w", "b"])
        || ["xmm", "ymm", "zmm"]
            .iter()
            .any(|p| numbered(p, 0..32, &[""]))
        || numbered("k", 0..8, &[""])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn view(v: &'static str, t: Ty) -> Ty {
        Ty::Foreign(v, vec![t])
    }

    /// A view's element lies in a C array, so it must be a C value (12.3, 12.5, E904).
    #[test]
    fn a_view_crosses_only_with_a_c_value_element() {
        let g = Globals::default();
        let handle = Ty::Foreign("Ptr", vec![Ty::Unit]);
        for ok in [Ty::Fixed("i32"), Ty::Int, Ty::Float, handle] {
            assert!(is_c(&g, &view("View", ok.clone())), "{ok}");
            assert!(is_c(&g, &view("MutView", ok.clone())), "{ok}");
        }
        let callback = Ty::Fn(false, vec![Ty::Int], Box::new(Ty::Int));
        let nested = view("View", Ty::Fixed("u8"));
        for bad in [
            Ty::Str,
            Ty::Unit,
            callback,
            nested,
            Ty::List(Box::new(Ty::Int)),
        ] {
            assert!(!is_c(&g, &view("View", bad.clone())), "{bad}");
            assert!(!is_c(&g, &view("MutView", bad.clone())), "{bad}");
        }
        assert!(not_c(&view("MutView", Ty::Str)).starts_with("a `MutView` crosses"));
    }
}
