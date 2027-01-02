//! Extern blocks, `unsafe`, inline assembly and `@export` (12).

use yan_core::ast as y;
use yan_core::target::{Os, Target};
use yan_diag::Span;
use yan_hir as j;

use crate::ty::Ty;
use crate::{Cx, Globals, P, R, Sig, unsupported};

/// The `core.ffi` types beyond the C scalars.
pub(crate) const FOREIGN: [&str; 6] = ["Ptr", "CStr", "CString", "Owned", "RawCell", "Uninit"];

/// The index in [`FOREIGN`] of the `core.ffi` type that type path `path` names in an ffi module
/// where `own` says which bare type names the module declares: a bare name, unless the module
/// declares its own type of a built-in std type's name, `CStr`, which then hides it (R1274), or
/// one named through its std module, `ffi.CStr` (`yan_core::std_copy::BUILT_IN`, RFC 0234 D3).
pub(crate) fn foreign(path: &[String], own: &dyn Fn(&str) -> bool) -> Option<usize> {
    let built_in = |n: &str| yan_core::std_copy::built_in_module(n);
    let (name, hidden) = match path {
        [n] => (n, built_in(n).is_some() && own(n)),
        [m, n] if built_in(n) == Some(m.as_str()) => (n, false),
        _ => return None,
    };
    FOREIGN.iter().position(|f| f == name).filter(|_| !hidden)
}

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
    Some(match yan_core::target::Target::current().c_scalar(name)? {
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
        t if capability(g, t) => false,
        Ty::Int | Ty::Float | Ty::Fixed(_) | Ty::Bool | Ty::Unit | Ty::Err => true,
        Ty::View(t) | Ty::MutView(t) => is_c_elem(g, t),
        Ty::Foreign(n, _) => !matches!(*n, "RawCell" | "Uninit"),
        // A C callback cannot fail (12.5).
        Ty::Fn(_, ps, r, None, _) => ps.iter().all(|p| is_c(g, p)) && is_c(g, r),
        Ty::Option(t) => matches!(**t, Ty::Fn(..) | Ty::Foreign("Ptr" | "Owned", _)),
        Ty::Data(n) => g.is_layout_c(n),
        _ => false,
    }
}

/// Whether an extern static of type `t` holds a value a program can read (12.1): C owns it, so it
/// is no `Owned`, and nothing says how long a view of it would last.
fn holds_value(g: &Globals, t: &Ty) -> bool {
    match t {
        Ty::Unit | Ty::Fn(..) | Ty::View(_) | Ty::MutView(_) => false,
        Ty::Foreign("Owned" | "CStr", _) => false,
        Ty::Option(o) => matches!(**o, Ty::Foreign("Ptr", _)) && is_c(g, t),
        t => is_c(g, t),
    }
}

/// The signature of an extern item.
fn item_sig(params: Vec<P>, ret: Ty, fail: Option<Ty>, caps: Vec<String>) -> Sig {
    Sig {
        tparams: Vec::new(),
        params,
        ret,
        fail,
        caps,
        cap_tys: Vec::new(),
        from: Vec::new(),
        ghosts: Vec::new(),
        is_unsafe: false,
        cond_ret: false,
    }
}

/// Why `t` cannot be an argument of a C variadic past its parameters (12.3, E904): C reads a scalar
/// there, not an array or a record, and the call keeps what it passes.
pub(crate) fn not_further(g: &Globals, t: &Ty) -> Option<String> {
    let callback = |t: &Ty| matches!(t, Ty::Fn(..));
    let refused = match t {
        Ty::View(_) | Ty::MutView(_) | Ty::Foreign("Owned", _) | Ty::Unit | Ty::Data(_) => true,
        Ty::Option(o) => callback(o) || matches!(**o, Ty::Foreign("Owned", _)),
        t => callback(t),
    };
    (refused || !is_c(g, t)).then(|| yan_diag::message("E904.further", &[("t", &t.to_string())]))
}

/// Whether C would reach a capability through `t` (12.3).
fn capability(g: &Globals, t: &Ty) -> bool {
    matches!(
        t,
        Ty::Foreign(..) | Ty::View(_) | Ty::MutView(_) | Ty::Option(_) | Ty::Data(_)
    ) && yan_core::facts::facts(&|n| g.decl(n), &t.core()).capability
}

/// The element of a `View` or `MutView` that crosses (12.5): it lies in a C array, so it is a C
/// value type, not `c_void`, a callback or another view (12.3, E904).
fn is_c_elem(g: &Globals, t: &Ty) -> bool {
    !matches!(t, Ty::Unit | Ty::Fn(..) | Ty::View(_) | Ty::MutView(_)) && is_c(g, t)
}

/// Why the parameter type `t` cannot cross an extern signature (E904).
fn not_c(g: &Globals, t: &Ty) -> String {
    match t {
        t if capability(g, t) => yan_diag::message("E904.capability", &[("t", &t.to_string())]),
        Ty::View(_) => yan_diag::message("E904.view", &[("v", "View")]),
        Ty::MutView(_) => yan_diag::message("E904.view", &[("v", "MutView")]),
        _ => yan_diag::message("E904", &[("t", &t.to_string())]),
    }
}

/// A type of the C profile `yan_abi_v1` (12.7). An owned `List` or `str` crosses only when
/// owned: as a `take` parameter or a result (SPEC_QUESTIONS).
fn is_profile(g: &Globals, t: &Ty, owned: bool) -> bool {
    profile(g, t, owned, &mut Vec::new())
}

/// `inside` has the records and sums that hold `t`: C has no struct that holds itself.
fn profile<'g>(g: &'g Globals, t: &'g Ty, owned: bool, inside: &mut Vec<&'g str>) -> bool {
    match t {
        Ty::Int | Ty::Float | Ty::Fixed(_) | Ty::Bool | Ty::Char | Ty::Unit | Ty::Err => true,
        Ty::StrView => inside.is_empty(),
        Ty::Str => owned,
        Ty::List(t) => owned && profile(g, t, true, inside),
        Ty::View(t) | Ty::MutView(t) => profile(g, t, true, inside),
        Ty::Option(t) => profile(g, t, owned, inside),
        Ty::Tuple(ts) | Ty::Union(ts) => ts.iter().all(|t| profile(g, t, owned, inside)),
        Ty::Data(n) => {
            let fields = g.records.get(n).into_iter().flatten().map(|f| &f.ty);
            let variants = g.sums.get(n).into_iter().flatten();
            let mut all = fields.chain(variants.flat_map(|(_, fs)| fs.iter().map(|f| &f.ty)));
            if inside.contains(&n.as_str()) {
                return false;
            }
            inside.push(n);
            let all = all.all(|t| profile(g, t, true, inside));
            inside.pop();
            all
        }
        _ => false,
    }
}

/// Registers an extern block's functions as callable and checks its declarations.
pub(crate) fn collect(g: &mut Globals, x: &j::Extern, at: Span, cx: &mut Cx) -> R<()> {
    if yan_core::sharing::BUILT_IN.contains(&x.lib.as_str()) {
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
        if let j::XItem::Static {
            safe,
            name,
            ty,
            ty_span,
        } = xi
        {
            let t = g.ty(ty, cx, *ty_span)?;
            if !holds_value(g, &t) {
                let msg = match capability(g, &t) {
                    true => not_c(g, &t),
                    false => yan_diag::message("E904.static", &[("t", &t.to_string())]),
                };
                cx.err("E904", *ty_span, name, msg);
            }
            g.externs.insert(name.clone(), (*safe, false));
            g.extern_statics.insert(name.clone());
            g.fns.insert(
                name.clone(),
                item_sig(Vec::new(), t, None, vec![x.lib.clone()]),
            );
            continue;
        }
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
        let mut tys = Vec::new();
        for p in params {
            let t = g.ty(&p.ty, cx, p.ty_span)?;
            if !is_c(g, &t) {
                cx.err("E904", p.ty_span, name, not_c(g, &t));
            }
            tys.push(t);
        }
        let bound = counts(name, params, &tys, cx);
        for (k, (p, t)) in params.iter().zip(tys).enumerate() {
            if bound.iter().any(|b| b.at == k) {
                continue;
            }
            ps.push(P {
                name: p.name.clone(),
                conv: match (&t, p.callback) {
                    // C keeps it, and drops it with the function it gets for that (12.5).
                    (_, Some(j::Callback::Escaping)) => y::Conv::Sink,
                    _ => y::Conv::Let,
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
                        match capability(g, &t) {
                            true => not_c(g, &t),
                            false => yan_diag::message("E904.c_type", &[("t", &t.to_string())]),
                        },
                    );
                }
                t
            }
            None => Ty::Unit,
        };
        let fail = slot_check(attrs, &ret, name, cx).then(|| g.std_ty("SysError"));
        for d in attrs.iter().filter(|d| d.path == ["thread_affine"]) {
            cx.err("E921", d.span, name, yan_diag::message("E921", &[]));
        }
        g.externs.insert(name.clone(), (*safe, *variadic));
        if !bound.is_empty() {
            g.extern_counts.insert(name.clone(), bound);
        }
        let caps = match *uses_none {
            true => Vec::new(),
            false => vec![x.lib.clone()],
        };
        g.fns.insert(name.clone(), item_sig(ps, ret, fail, caps));
    }
    for xi in &x.items {
        if let j::XItem::Fn {
            name,
            ret: Some((_, at)),
            ..
        } = xi
        {
            check_free(g, name, *at, cx);
        }
    }
    Ok(())
}

/// The free function of an `Owned[T, f]` result of the extern item `name` is an extern item that
/// takes a `Ptr[T]`, or a `Ptr[c_char]` for a `CStr` (12.5).
fn check_free(g: &Globals, name: &str, at: Span, cx: &mut Cx) {
    let ret = &g.fns[name].ret;
    let owned = match ret {
        Ty::Option(t) => t,
        t => t,
    };
    let Ty::Foreign("Owned", ts) = owned else {
        return;
    };
    let [t, Ty::Data(f)] = ts.as_slice() else {
        return cx.err("E201", at, name, yan_diag::message("E201.owned", &[]));
    };
    let Some(free) = g.fns.get(f).filter(|_| g.externs.contains_key(f)) else {
        let msg = yan_diag::message("E200.find_function_2", &[("n", f)]);
        return cx.err("E200", at, name, msg);
    };
    let c_char = c_scalar("c_char").expect("a C scalar");
    let pointee = if *t == Ty::Foreign("CStr", Vec::new()) {
        &c_char
    } else {
        t
    };
    let takes =
        matches!(free.params.as_slice(), [p] if p.ty == Ty::Foreign("Ptr", vec![pointee.clone()]));
    if !takes {
        cx.err(
            "E201",
            at,
            name,
            yan_diag::message("E201.free_fn", &[("f", f), ("t", &pointee.to_string())]),
        );
    }
}

/// The error-slot markers (RFC 0135 D1, D2).
pub(crate) const SLOTS: [&str; 2] = ["errno", "last_error"];

/// Whether the extern item `name` reads an error slot, so fails with `SysError`; E923 for a
/// marker that is malformed or does not fit the result `ret`.
fn slot_check(attrs: &[j::Decorator], ret: &Ty, name: &str, cx: &mut Cx) -> bool {
    let marks: Vec<&j::Decorator> = attrs
        .iter()
        .filter(|d| matches!(d.path.as_slice(), [p] if SLOTS.contains(&p.as_str())))
        .collect();
    let [d] = marks.as_slice() else {
        if let Some(d) = marks.get(1) {
            cx.err("E923", d.span, name, yan_diag::message("E923.twice", &[]));
        }
        return !marks.is_empty();
    };
    let marker = d.path[0].as_str();
    let bad = |cx: &mut Cx, key: &str| {
        cx.err(
            "E923",
            d.span,
            name,
            yan_diag::message(key, &[("marker", marker), ("t", &ret.to_string())]),
        );
    };
    if marker == "last_error" && Target::current().os != Os::Windows {
        bad(cx, "E923.last_error");
    } else if *ret == Ty::Unit {
        bad(cx, "E923.no_result");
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
                    bad(cx, "E923");
                }
            }
            _ => bad(cx, "E923"),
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
                let bound = g.extern_counts.get(name).map(Vec::as_slice).unwrap_or(&[]);
                let mut written = sig.params.iter();
                let params = params
                    .iter()
                    .enumerate()
                    .map(|(k, p)| {
                        if let Some(b) = bound.iter().find(|b| b.at == k) {
                            return y::XParam::Count {
                                name: b.name.clone(),
                                ty: b.ty.core(),
                                views: b.views.clone(),
                            };
                        }
                        let s = written.next().expect("one `Sig` parameter per written one");
                        xparam(p, s)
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

/// A parameter of an extern item written as a value or a callback, typed `s`.
fn xparam(p: &j::XParam, s: &P) -> y::XParam {
    match (&s.ty, p.callback) {
        (Ty::Fn(_, ps, r, ..), Some(c)) => y::XParam::Callback {
            name: p.name.clone(),
            escaping: c == j::Callback::Escaping,
            ty: y::FnType {
                par: false,
                once: false,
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
    }
}

/// A parameter of an extern item bound to the common length of some of its views,
/// `count: c_uint = len(params)` (12.5, #2191 D1). A call never passes it.
#[derive(Clone, Debug)]
pub(crate) struct Bound {
    /// Its position among the item's written parameters.
    pub at: usize,
    pub name: String,
    pub ty: Ty,
    /// The view parameters it is the length of.
    pub views: Vec<String>,
}

/// A C integer type a count may have: every `core.ffi` integer, not `bool` or a float.
fn is_c_int(t: &Ty) -> bool {
    matches!(t, Ty::Int)
        || matches!(
            t,
            Ty::Fixed("i8" | "u8" | "i16" | "u16" | "i32" | "u32" | "i64" | "u64")
        )
}

/// The counts of extern item `item` bound with `= len(v, ...)`, checked once here for both
/// backends (12.5, #2191 D1). Any other default, a `len` of something that is not a view
/// parameter of the item, a count of a non-integer type and a view bound twice are E922.
fn counts(item: &str, params: &[j::XParam], tys: &[Ty], cx: &mut Cx) -> Vec<Bound> {
    let is_view = |n: &str| {
        params
            .iter()
            .zip(tys)
            .any(|(p, t)| p.name == n && matches!(t, Ty::View(_) | Ty::MutView(_)))
    };
    let mut out: Vec<Bound> = Vec::new();
    for (k, (p, t)) in params.iter().zip(tys).enumerate() {
        let Some(d) = &p.default else {
            continue;
        };
        let names = match &d.kind {
            j::ExprKind::Call(f, args)
                if matches!(&f.kind, j::ExprKind::Name(n) if n == "len")
                    && !args.is_empty()
                    && p.callback.is_none() =>
            {
                args.iter()
                    .map(|a| match (&a.name, &a.kind) {
                        (None, j::ArgKind::Expr(e)) => match &e.kind {
                            j::ExprKind::Name(n) => Ok(n.clone()),
                            _ => Err(a.span),
                        },
                        _ => Err(a.span),
                    })
                    .collect::<Result<Vec<_>, Span>>()
            }
            _ => {
                cx.err("E922", d.span, item, yan_diag::message("E922", &[]));
                continue;
            }
        };
        let names = match names {
            Ok(ns) => ns,
            Err(at) => {
                cx.err("E922", at, item, yan_diag::message("E922", &[]));
                continue;
            }
        };
        if let Some(v) = names.iter().find(|v| !is_view(v)) {
            let msg = yan_diag::message("E922.not_view", &[("arg", v), ("name", item)]);
            cx.err("E922", d.span, item, msg);
            continue;
        }
        if !is_c_int(t) {
            let msg = yan_diag::message("E922.type", &[("name", &p.name), ("t", &t.to_string())]);
            cx.err("E922", p.ty_span, item, msg);
            continue;
        }
        let twice = names.iter().enumerate().find_map(|(i, v)| {
            let first = out
                .iter()
                .find(|b| b.views.contains(v))
                .map(|b| b.name.clone());
            let repeated = names[..i].contains(v).then(|| p.name.clone());
            first.or(repeated).map(|f| (v.clone(), f))
        });
        if let Some((v, first)) = twice {
            let msg = yan_diag::message(
                "E922.twice",
                &[("view", &v), ("first", &first), ("second", &p.name)],
            );
            cx.err("E922", d.span, item, msg);
            continue;
        }
        out.push(Bound {
            at: k,
            name: p.name.clone(),
            ty: t.clone(),
            views: names,
        });
    }
    out
}

/// E922 when a call of an extern item writes one of its bound counts, by name or as a
/// positional argument past the ones the call passes; the compiler passes them (12.5).
pub(crate) fn count_written(
    g: &Globals,
    name: &str,
    args: &[j::Arg],
    recv: bool,
) -> Option<(Span, String)> {
    let bound = g.extern_counts.get(name)?;
    let passed = g.fns.get(name)?.params.len();
    let msg = |b: &Bound| {
        yan_diag::message(
            "E922.written",
            &[("count", &b.name), ("views", &b.views.join("`, `"))],
        )
    };
    for a in args {
        if let Some(n) = &a.name
            && let Some(b) = bound.iter().find(|b| b.name == *n)
        {
            return Some((a.span, msg(b)));
        }
    }
    let positional: Vec<&j::Arg> = args.iter().filter(|a| a.name.is_none()).collect();
    let given = positional.len() + usize::from(recv);
    if given > passed && given <= passed + bound.len() {
        let extra = passed.saturating_sub(usize::from(recv));
        return Some((positional[extra].span, msg(&bound[0])));
    }
    None
}

/// E907: an `@export` item is `pub` and its signature uses only C profile types.
pub(crate) fn export(g: &Globals, it: &j::Item, cx: &mut Cx) -> R<()> {
    let j::ItemKind::Func(f) = &it.kind else {
        return unsupported(yan_diag::message("E017.export_item_function", &[]));
    };
    // A copy of another module's function, which that module checks.
    if f.name.contains('.') {
        return Ok(());
    }
    if !it.vis.is_pub() {
        cx.err(
            "E907",
            f.name_span,
            &f.name,
            yan_diag::message("E907", &[("name", &f.name)]),
        );
    }
    for (symbol, ..) in crate::exports::export_symbols(std::slice::from_ref(it)) {
        if !yan_core::attrs::is_c_name(&symbol) {
            let message = yan_diag::message("E907.c_name", &[("symbol", &symbol)]);
            cx.err("E907", f.name_span, &f.name, message);
        }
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
    if let Some(e) = &sig.fail
        && !is_profile(g, e, true)
    {
        let message = yan_diag::message("E907.error_c_profile", &[("e", &e.to_string())]);
        cx.err("E907", f.name_span, &f.name, message);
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
        match v {
            "View" => Ty::View(Box::new(t)),
            _ => Ty::MutView(Box::new(t)),
        }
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
        let callback = Ty::Fn(
            crate::ty::FnKind::default(),
            vec![Ty::Int],
            Box::new(Ty::Int),
            None,
            None,
        );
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
        assert!(not_c(&g, &view("MutView", Ty::Str)).starts_with("a `MutView` crosses"));
    }
}
