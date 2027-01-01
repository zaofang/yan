//! The decorators the elaborator applies: `@derive` (10.4), `@expect` (18.2), `@deprecated`
//! (20.5), `@messages` (17.5), `@export` and `@layout(c)` (12), `@forbid(alloc)` (5.7),
//! `@limit` (10.4) and `@inline`.

use std::ops::Range;

use yan_diag::Span;
use yan_hir as j;

use crate::stdlib::STD;
use crate::ty::Ty;
use crate::{Cx, Globals, R, ffi, lower, unsupported};
use yan_core::facts::{Base, CInt, Class, Repr, facts};

pub(crate) use yan_core::derive::{DERIVABLE, FIELD_TRAITS};
/// The compiler derives these itself (6.2).
const AUTO: [&str; 3] = ["Send", "Sync", "Freeze"];

/// Whether `it` has `@derive(name)`.
pub(crate) fn derives(it: &j::Item, name: &str) -> bool {
    it.decorators.iter().any(|d| {
        d.path == ["derive"]
            && d.args.as_deref().unwrap_or_default().iter().any(|a| {
                matches!(&a.kind, j::ArgKind::Expr(j::Expr { kind: j::ExprKind::Name(n), .. }) if n == name)
            })
    })
}

/// The name in `@wire(name: "...")` among a field's or variant's decorators (R874, R878); any
/// other decorator with arguments there is not supported yet.
pub(crate) fn wire_name(ds: &[j::Decorator]) -> R<Option<String>> {
    let mut out = None;
    for d in ds {
        if d.path != ["wire"] {
            // An argument-free decorator is an annotation, carried to Core on the field.
            if d.args.is_none() && d.path.len() == 1 {
                continue;
            }
            return unsupported(yan_diag::message(
                "E017.decorator_field_variant",
                &[("path", &d.path.join(".").to_string())],
            ));
        }
        let args = d.args.as_deref().unwrap_or_default();
        out = match args {
            [
                j::Arg {
                    name: Some(n),
                    kind:
                        j::ArgKind::Expr(j::Expr {
                            kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                            ..
                        }),
                    ..
                },
            ] if n == "name" => Some(value.clone()),
            _ => {
                return unsupported(yan_diag::message("E017.field_variant_wire", &[]));
            }
        };
    }
    Ok(out)
}

/// What `@wire(...)` on a record or sum sets (R886): the rename map, the json tag key of a sum
/// and whether unknown members are ignored.
#[derive(Default)]
pub(crate) struct ItemWire {
    pub names: Vec<(String, String, Span)>,
    pub tag: Option<String>,
    pub ignore: bool,
}

fn str_lit(e: &j::Expr) -> Option<&str> {
    match &e.kind {
        j::ExprKind::Lit(j::Lit::Str { value, .. }) => Some(value),
        _ => None,
    }
}

/// The `Wire` marks of the item-level `@wire(...)` decorators of `it`, in written order: what
/// raise prints them back from, since elaboration keeps them only in schema literals. A
/// malformed one (E331) has none.
pub(crate) fn wire_marks(it: &j::Item) -> Vec<yan_surface::Mark> {
    use yan_surface::WireArg;
    let arg = |a: &j::Arg| -> Option<WireArg> {
        let j::ArgKind::Expr(e) = &a.kind else {
            return None;
        };
        Some(match (a.name.as_deref()?, &e.kind) {
            ("names", j::ExprKind::Dict(entries)) => WireArg::Names(
                entries
                    .iter()
                    .map(|(k, v)| {
                        let (key, named) = match &k.kind {
                            j::ExprKind::Name(n) => (n.as_str(), true),
                            _ => (str_lit(k)?, false),
                        };
                        Some((key.to_owned(), str_lit(v)?.to_owned(), named))
                    })
                    .collect::<Option<_>>()?,
            ),
            ("tag", _) => WireArg::Tag(str_lit(e)?.to_owned()),
            ("unknown", _) => WireArg::Unknown(match str_lit(e)? {
                "ignore" => true,
                "reject" => false,
                _ => return None,
            }),
            _ => return None,
        })
    };
    if !matches!(it.kind, j::ItemKind::Record(_) | j::ItemKind::Type(_)) {
        return Vec::new();
    }
    it.decorators
        .iter()
        .filter(|d| d.path == ["wire"])
        .filter_map(|d| {
            let args = d.args.as_deref()?.iter().map(arg).collect::<Option<_>>()?;
            Some(yan_surface::Mark::Wire(args))
        })
        .collect()
}

/// Reads the item-level `@wire(names: {...}, tag: "...", unknown: "ignore")` of record or sum
/// `it` (R886); E331 for a malformed one.
pub(crate) fn item_wire(it: &j::Item, item: &str, cx: &mut Cx) -> ItemWire {
    let is_sum = matches!(it.kind, j::ItemKind::Type(_));
    let mut out = ItemWire::default();
    for d in it.decorators.iter().filter(|d| d.path == ["wire"]) {
        for a in d.args.as_deref().unwrap_or_default() {
            let j::ArgKind::Expr(e) = &a.kind else {
                cx.err("E331", a.span, item, yan_diag::message("E331", &[]));
                continue;
            };
            match (a.name.as_deref(), &e.kind) {
                (Some("names"), j::ExprKind::Dict(entries)) => {
                    for (k, v) in entries {
                        let key = match &k.kind {
                            j::ExprKind::Name(n) => Some(n.as_str()),
                            _ => str_lit(k),
                        };
                        match (key, str_lit(v)) {
                            (Some(k), Some(v)) => out.names.push((k.into(), v.into(), a.span)),
                            _ => cx.err(
                                "E331",
                                a.span,
                                item,
                                yan_diag::message("E331.names_maps_field", &[]),
                            ),
                        }
                    }
                }
                (Some("tag"), _) if !is_sum => cx.err(
                    "E331",
                    a.span,
                    item,
                    yan_diag::message("E331.wire_tag_sum", &[]),
                ),
                (Some("tag"), _) => match str_lit(e) {
                    Some(t) => out.tag = Some(t.into()),
                    None => cx.err(
                        "E331",
                        a.span,
                        item,
                        yan_diag::message("E331.tag_string", &[]),
                    ),
                },
                (Some("unknown"), _) => match str_lit(e) {
                    Some("ignore") => out.ignore = true,
                    Some("reject") => out.ignore = false,
                    _ => cx.err(
                        "E331",
                        a.span,
                        item,
                        yan_diag::message("E331.unknown_ignore_reject", &[]),
                    ),
                },
                _ => cx.err("E331", a.span, item, yan_diag::message("E331", &[])),
            }
        }
    }
    out
}

/// Checks `it`'s decorators after the item was lowered; its diagnostics start at `start`.
pub(crate) fn check(
    g: &Globals,
    it: &j::Item,
    module: &[j::Decorator],
    start: usize,
    cx: &mut Cx,
) -> R<()> {
    let item = it.kind.name().to_owned();
    if let j::ItemKind::Impl(i) = &it.kind {
        // A derived impl's methods are the block's, checked at the trait.
        if cx.site.is_none() {
            crate::method_attrs::check(&i.fns, &item, !crate::is_index_impl(i), cx);
            crate::method_attrs::check_subs(&i.subs, &item, cx);
        }
        let outer: Vec<_> = it.decorators.iter().chain(module).cloned().collect();
        methods(i, &outer, &item, cx)?;
        subs(i, cx)?;
    }
    let func = match &it.kind {
        j::ItemKind::Func(f) => Some(f),
        _ => None,
    };
    deny(&it.decorators, module, &item, start..cx.diags.len(), cx);
    for (k, d) in it.decorators.iter().enumerate() {
        let args = d.args.as_deref().unwrap_or_default();
        match d.path.join(".").as_str() {
            "derive" => {
                for a in args {
                    let j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Name(t),
                        ..
                    }) = &a.kind
                    else {
                        return unsupported(yan_diag::message("E017.derive_argument_trait", &[]));
                    };
                    let why = if AUTO.contains(&t.as_str()) {
                        &yan_diag::message("decorators.auto_trait_compiler", &[])
                    } else if t == "Cli" {
                        if let Err(msg) = crate::cli::schema(g, &item) {
                            cx.err("E269", a.span, &item, msg);
                        }
                        continue;
                    } else if DERIVABLE.contains(&t.as_str()) {
                        // Its value is one integer whose last field is the most significant, so
                        // the integer's order is not the fields' order (10.4).
                        if matches!(t.as_str(), "Ord" | "TotalOrd") && g.bits(&item).is_some() {
                            return unsupported(yan_diag::message(
                                "E017.layout_bits_ord",
                                &[("t", t)],
                            ));
                        }
                        if FIELD_TRAITS.contains(&t.as_str()) {
                            fields(g, it, &item, t, cx);
                        }
                        continue;
                    } else if g.derived_blocks.contains(t) {
                        continue;
                    } else {
                        &yan_diag::message("decorators.derived_body", &[])
                    };
                    cx.err(
                        "E269",
                        a.span,
                        &item,
                        yan_diag::message("E269", &[("t", t), ("why", why)]),
                    );
                }
            }
            "expect" => {
                expect(d, &item, start..cx.diags.len(), cx)?;
            }
            "messages" => {
                let j::ItemKind::Record(c) = &it.kind else {
                    return unsupported(yan_diag::message("E017.messages_item_class", &[]));
                };
                for f in &c.fields {
                    if let Some(
                        e @ j::Expr {
                            kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                            ..
                        },
                    ) = &f.default
                        && let Some((code, msg)) = message_error(value)
                    {
                        cx.err(
                            code,
                            e.span,
                            &item,
                            format!("`{}`: {}", f.name, yan_diag::message(msg, &[])),
                        );
                    }
                }
            }
            "export" => ffi::export(g, it, cx)?,
            "forbid" => forbids(func, args, cx)?,
            "layout" => layout(g, it, args, &item, decorator_span(it, k), cx),
            "linear" | "newtype" if matches!(it.kind, j::ItemKind::Record(_)) => {}
            "reentrant" => reentrant(it, cx),
            // Read where an off-node start names it (`cluster_spawn`, E721).
            "remote" if matches!(it.kind, j::ItemKind::Func(_)) => {}
            "remote" => return unsupported(yan_diag::message("E017.remote_item_function", &[])),
            // Read by the profile check (E321).
            "stack" => {}
            "constant_time" => {
                if let Some(f) = func {
                    crate::consttime::check(f, cx);
                }
            }
            "deny" => {}
            // Read when the type is declared (`item_wire`).
            "wire" => {}
            "deprecated" | "inline" | "limit" | "test_support" => {}
            // Read when the item is lowered (`with_prove`).
            "prove" if matches!(it.kind, j::ItemKind::Func(_)) => {}
            // Carried to Core, where `yan test` reads it (R301).
            "cases" if cases(it).is_some() => {}
            "cases" => {
                return unsupported(yan_diag::message("decorators.cases_other_than", &[]));
            }
            // Carried to Core, where `yan test --explore` reads it (R304).
            "explore" if explore(it).is_some() => {}
            "explore" => {
                return unsupported(yan_diag::message("decorators.explore_other_than", &[]));
            }
            // Carried to Core, where `yan test` reads the trace it binds (7.6).
            "replay" if replay(it).is_some() => {}
            "replay" => {
                return unsupported(yan_diag::message("decorators.replay_other_than", &[]));
            }
            "capability" if matches!(it.kind, j::ItemKind::Trait(_)) => {}
            // Carried to Core, where the checker reads the sharing class (R342).
            "shared" if it.decorators.iter().any(|d| d.path == ["capability"]) => {}
            // Carried to Core, where the auto-trait facts read it (RFC 0135 D4).
            "thread_affine" if matches!(it.kind, j::ItemKind::Extern(_)) => {}
            "thread_affine" => cx.err(
                "E921",
                decorator_span(it, k),
                &item,
                yan_diag::message("E921", &[]),
            ),
            "output_only" => output_only(it, cx),
            // Read when attribute functions are applied (`attrfn`).
            "attribute" if matches!(it.kind, j::ItemKind::Func(_)) => {}
            // Read with `@derive(Cli)` (RFC 0019 D14).
            "help" if g.clis.contains_key(&item) => {}
            "help" => cx.err(
                "E269",
                decorator_span(it, k),
                &item,
                yan_diag::message("E269.help_derive_cli", &[]),
            ),
            other => {
                return unsupported(yan_diag::message("E017.decorator", &[("other", other)]));
            }
        }
    }
    Ok(())
}

/// The width of the built-in integer type `name` as any surface spells it, in bits.
fn int_bits(name: &str) -> Option<u32> {
    use yan_names::{Surface, type_row};
    let row = [Surface::Yir, Surface::Yag, Surface::Yn]
        .into_iter()
        .find_map(|s| type_row(name, s))?;
    let digits = match row.yir {
        "int" => "64",
        "float" => return None,
        n => n.strip_prefix(['u', 'i'])?,
    };
    digits.parse().ok()
}

/// The `N` of `@layout(bits(uN))`: the first argument is `bits(...)` of one unsigned type.
fn bits_container(args: &[j::Arg]) -> Option<u32> {
    let [
        j::Arg {
            kind:
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Call(f, a),
                    ..
                }),
            ..
        },
    ] = args
    else {
        return None;
    };
    let (
        j::ExprKind::Name(f),
        [
            j::Arg {
                kind:
                    j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Name(t),
                        ..
                    }),
                ..
            },
        ],
    ) = (&f.kind, a.as_slice())
    else {
        return None;
    };
    (f == "bits").then_some(())?;
    int_bits(t).filter(|_| t.starts_with(['u']) || t.starts_with("uint"))
}

/// The case budget of a property test's `@cases(n)` (R301), when it is well formed.
pub(crate) fn cases(it: &j::Item) -> Option<u32> {
    let j::ItemKind::Func(f) = &it.kind else {
        return None;
    };
    let d = it.decorators.iter().find(|d| d.path == ["cases"])?;
    match d.args.as_deref()? {
        [
            j::Arg {
                kind:
                    j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Lit(j::Lit::Int(n)),
                        ..
                    }),
                ..
            },
        ] if crate::package::own_name(&f.name).starts_with("test_") => {
            n.replace('_', "").parse().ok().filter(|&n| n > 0)
        }
        _ => None,
    }
}

/// The sched handler `@explore` pins on a `test_` function (R304), when it is well formed:
/// `None` for a bare `@explore`, which leaves the choice to the estimate, else `explore(bound)`
/// or `pct(depth, runs)` with its positive integer arguments.
pub(crate) fn explore(it: &j::Item) -> Option<Option<(&'static str, Vec<u64>)>> {
    let j::ItemKind::Func(f) = &it.kind else {
        return None;
    };
    let d = it.decorators.iter().find(|d| d.path == ["explore"])?;
    if !crate::package::own_name(&f.name).starts_with("test_") {
        return None;
    }
    let Some(args) = d.args.as_deref() else {
        return Some(None);
    };
    let [
        j::Arg {
            name: None,
            kind:
                j::ArgKind::Expr(j::Expr {
                    kind: j::ExprKind::Call(h, hargs),
                    ..
                }),
            ..
        },
    ] = args
    else {
        return None;
    };
    let j::ExprKind::Name(h) = &h.kind else {
        return None;
    };
    let (h, arity) = match h.as_str() {
        "explore" => ("explore", 1),
        "pct" => ("pct", 2),
        _ => return None,
    };
    let ns: Option<Vec<u64>> = hargs
        .iter()
        .map(|a| match &a.kind {
            j::ArgKind::Expr(j::Expr {
                kind: j::ExprKind::Lit(j::Lit::Int(n)),
                ..
            }) if a.name.is_none() => n.replace('_', "").parse().ok().filter(|&n| n > 0),
            _ => None,
        })
        .collect();
    ns.filter(|ns| ns.len() == arity).map(|ns| Some((h, ns)))
}

/// The stored trace `@replay(path)` binds a `test_` function to (7.6): written once, on a test
/// with no value parameters, as one string literal, a relative path under `tests/traces/` with
/// no `..` component.
pub(crate) fn replay(it: &j::Item) -> Option<&str> {
    let j::ItemKind::Func(f) = &it.kind else {
        return None;
    };
    let mut ds = it.decorators.iter().filter(|d| d.path == ["replay"]);
    let d = ds.next()?;
    if ds.next().is_some() || !f.params.is_empty() {
        return None;
    }
    let [
        j::Arg {
            name: None,
            kind: j::ArgKind::Expr(e),
            ..
        },
    ] = d.args.as_deref()?
    else {
        return None;
    };
    let path = str_lit(e)?;
    let under = path.strip_prefix("tests/traces/")?;
    (crate::package::own_name(&f.name).starts_with("test_")
        && !under.is_empty()
        && under
            .split('/')
            .all(|c| !c.is_empty() && c != "." && c != ".."))
    .then_some(path)
}

/// The layout `@layout(args)` fixes (5.2, RFC 0083 D5), or why the arguments name none.
pub(crate) fn repr(args: &[j::Arg]) -> Result<Repr, String> {
    let unsigned = |a: &j::Arg| match &a.kind {
        j::ArgKind::Expr(j::Expr {
            kind: j::ExprKind::Name(t),
            ..
        }) if t.starts_with('u') => int_bits(t),
        _ => None,
    };
    let c_int = |a: &j::Arg| match &a.kind {
        j::ArgKind::Expr(j::Expr {
            kind: j::ExprKind::Name(t),
            ..
        }) => match yan_core::target::Target::current().c_scalar(t) {
            Some("int") => CInt::of("i64"),
            Some(c) => CInt::of(c),
            None => CInt::of(&format!("{}{}", t.chars().next()?, int_bits(t)?)),
        },
        _ => None,
    };
    let power = |a: &j::Arg| match &a.kind {
        j::ArgKind::Expr(j::Expr {
            kind: j::ExprKind::Lit(j::Lit::Int(n)),
            ..
        }) => n.parse::<u64>().ok().filter(|n| n.is_power_of_two()),
        _ => None,
    };
    let (mut base, mut packed, mut align) = (None, None, None);
    for a in args {
        let j::ArgKind::Expr(e) = &a.kind else {
            return Err(yan_diag::message("decorators.argument_layout_layout", &[]));
        };
        let (name, inner) = match &e.kind {
            j::ExprKind::Name(n) => (n.as_str(), None),
            j::ExprKind::Call(f, x) if let j::ExprKind::Name(n) = &f.kind => {
                (n.as_str(), Some(x.as_slice()))
            }
            _ => return Err(yan_diag::message("decorators.argument_layout_layout", &[])),
        };
        let b = match (name, inner) {
            ("ordered", None) => Base::Ordered { tag: None },
            ("ordered", Some([t])) if t.name.as_deref() == Some("tag") => Base::Ordered {
                tag: Some(unsigned(t).ok_or(&yan_diag::message("decorators.ordered_tag_un", &[]))?),
            },
            ("c", None) => Base::C { tag: None },
            ("c", Some([t])) if t.name.as_deref() == Some("tag") => Base::C {
                tag: Some(c_int(t).ok_or(&yan_diag::message("decorators.c_tag_integer", &[]))?),
            },
            ("transparent", None) => Base::Transparent,
            ("bits", Some([t])) => {
                Base::Bits(unsigned(t).ok_or(&yan_diag::message("decorators.bits_un_takes", &[]))?)
            }
            ("packed" | "align", Some([n])) if n.name.is_none() => {
                let n = power(n).ok_or(yan_diag::message(
                    "decorators.n_takes_power",
                    &[("name", name)],
                ))?;
                let slot = if name == "packed" {
                    &mut packed
                } else {
                    &mut align
                };
                if slot.replace(n).is_some() {
                    return Err(yan_diag::message(
                        "decorators.given_twice",
                        &[("name", name)],
                    ));
                }
                continue;
            }
            _ => {
                return Err(yan_diag::message("decorators.layout", &[("name", name)]));
            }
        };
        if base.replace(b).is_some() {
            return Err(yan_diag::message("decorators.layout_one_ordered", &[]));
        }
    }
    let base = base.unwrap_or(Base::Ordered { tag: None });
    if matches!(base, Base::Transparent | Base::Bits(_)) && (packed.is_some() || align.is_some()) {
        return Err(yan_diag::message("decorators.packed_align_modify", &[]));
    }
    if packed.is_some() && align.is_some() {
        return Err(yan_diag::message("decorators.layout_packed_align", &[]));
    }
    Ok(Repr {
        base,
        packed,
        align,
    })
}

/// `@layout(..)` (5.2, RFC 0083 D5): E918 for arguments that name no layout, E916 for a field
/// whose own layout is not fixed, and E908 for a `bits` record whose widths do not fit.
fn layout(g: &Globals, it: &j::Item, args: &[j::Arg], item: &str, at: Span, cx: &mut Cx) {
    let r = match repr(args) {
        Ok(r) => r,
        Err(msg) => return cx.err("E918", at, item, msg),
    };
    if let Base::Bits(_) = r.base {
        return bits_layout(it, args, item, cx);
    }
    let fields: Vec<&crate::Field> = match &it.kind {
        j::ItemKind::Record(c) => g.records.get(&c.name).into_iter().flatten().collect(),
        j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Sum(_)) => g
            .sums
            .get(&t.name)
            .into_iter()
            .flatten()
            .flat_map(|(_, fs)| fs)
            .collect(),
        _ => return cx.err("E918", at, item, yan_diag::message("E918", &[])),
    };
    if r.base == Base::Transparent {
        let sized = fields.iter().filter(|f| f.ty != Ty::Unit).count();
        let one = matches!(it.kind, j::ItemKind::Record(_)) && sized == 1;
        if !one {
            let msg = &yan_diag::message("E918.transparent_class_exactly", &[]);
            return cx.err("E918", at, item, msg.into());
        }
    }
    if let Base::Ordered { tag: Some(_) } = r.base
        && matches!(it.kind, j::ItemKind::Record(_))
    {
        return cx.err("E918", at, item, yan_diag::message("E918.class_tag", &[]));
    }
    if let Base::C { tag: Some(t) } = r.base {
        let variants = match &it.kind {
            j::ItemKind::Type(t) => g.sums.get(&t.name).map_or(0, Vec::len),
            _ => 0,
        };
        if !fields.is_empty() || variants == 0 {
            return cx.err("E918", at, item, yan_diag::message("E918.c_tag_enum", &[]));
        }
        if variants as u128 > 1 << (t.bits - u32::from(t.signed)) {
            let (t, n) = (t.name(), variants.to_string());
            let msg = yan_diag::message("E918.c_tag_narrow", &[("t", &t), ("n", &n)]);
            return cx.err("E918", at, item, msg);
        }
    }
    // A type parameter's layout is its argument's (RFC 0209 D2): a field is judged with each
    // type parameter standing for a portable type, and an instance whose argument has no fixed
    // layout has default layout itself.
    let owner = match &it.kind {
        j::ItemKind::Record(c) => c.name.as_str(),
        j::ItemKind::Type(t) => t.name.as_str(),
        _ => "",
    };
    let portable: Vec<(String, Ty)> = g
        .type_params
        .get(owner)
        .into_iter()
        .flatten()
        .enumerate()
        .filter(|(k, _)| !g.value_params.get(owner).is_some_and(|v| v[*k]))
        .map(|(_, n)| (n.clone(), Ty::Unit))
        .collect();
    for f in fields {
        let class = facts(&|n| g.decl(n), &f.ty.subst(&portable).core()).class;
        if class >= Class::Default {
            let what = if class == Class::None {
                &yan_diag::message("decorators.layout_2", &[])
            } else {
                &yan_diag::message("decorators.default_layout", &[])
            };
            cx.err(
                "E916",
                f.ty_span,
                item,
                yan_diag::message("E916", &[("name", &f.name.to_string()), ("what", what)]),
            );
        }
    }
}

/// E908: the field widths of a `@layout(bits(uN))` record sum to `N`.
fn bits_layout(it: &j::Item, args: &[j::Arg], item: &str, cx: &mut Cx) {
    let (Some(n), j::ItemKind::Record(c)) = (bits_container(args), &it.kind) else {
        return cx.err("E908", it.span, item, yan_diag::message("E908", &[]));
    };
    let mut sum = 0;
    for f in &c.fields {
        let w = match &f.ty {
            j::Type::Named { path, args } if path.len() == 1 && args.is_empty() => {
                int_bits(&path[0])
            }
            _ => None,
        };
        match w {
            Some(w) => sum += w,
            None => cx.err(
                "E908",
                f.ty_span,
                item,
                yan_diag::message("E908.field_bits_layout", &[("name", &f.name)]),
            ),
        }
    }
    if sum != n {
        cx.err(
            "E908",
            it.span,
            item,
            yan_diag::message(
                "E908.field_widths_sum",
                &[("sum", &sum.to_string()), ("n", &n.to_string())],
            ),
        );
    }
}

/// The code named by decorator argument `a`, if it is a bare name.
pub(crate) fn code_of(a: &j::Arg) -> Option<&str> {
    match &a.kind {
        j::ArgKind::Expr(j::Expr {
            kind: j::ExprKind::Name(n),
            ..
        }) => Some(n),
        _ => None,
    }
}

/// Whether `code` is a W8xx lint code.
fn is_lint(code: &str) -> bool {
    code.len() == 4 && code.starts_with("W8") && code[2..].bytes().all(|b| b.is_ascii_digit())
}

/// The scoped and checking attributes of each method of a written impl (RFC 0125): `@expect`
/// and `@deny` range over the method's own diagnostics, `@forbid` and `@constant_time` check its
/// body. `outer` is the impl's and the module's attributes.
fn methods(i: &j::Impl, outer: &[j::Decorator], item: &str, cx: &mut Cx) -> R<()> {
    let ranges = std::mem::take(&mut cx.method_ranges);
    // An impl that was refused, or whose methods lower elsewhere, has no ranges.
    if ranges.len() != i.fns.len() {
        return Ok(());
    }
    // Last method first: dropping a diagnostic moves only the ranges after it.
    for ((decs, f), range) in i.fns.iter().zip(ranges).rev() {
        for d in decs {
            match d.path.join(".").as_str() {
                "forbid" => forbids(Some(f), d.args.as_deref().unwrap_or_default(), cx)?,
                "constant_time" => crate::consttime::check(f, cx),
                _ => {}
            }
        }
        deny(decs, outer, item, range.clone(), cx);
        let mut end = range.end;
        for d in decs.iter().filter(|d| d.path == ["expect"]) {
            end -= expect(d, item, range.start..end, cx)?;
        }
    }
    Ok(())
}

/// The checking attributes of each `sub` of an impl (RFC 0137): the check runs on the body where
/// it is written, once, whether or not anything subscripts the type.
fn subs(i: &j::Impl, cx: &mut Cx) -> R<()> {
    for (decs, f) in &i.subs {
        for d in decs {
            match d.path.join(".").as_str() {
                "forbid" => forbids(Some(f), d.args.as_deref().unwrap_or_default(), cx)?,
                "constant_time" => crate::consttime::check(f, cx),
                _ => {}
            }
        }
    }
    Ok(())
}

/// `@expect(code)` (18.2) over the diagnostics in `range`: drops those of `code`, W810 when
/// there is none. Returns how many it dropped.
fn expect(d: &j::Decorator, item: &str, range: Range<usize>, cx: &mut Cx) -> R<usize> {
    let Some(code) = d
        .args
        .as_deref()
        .unwrap_or_default()
        .first()
        .and_then(code_of)
    else {
        return unsupported(yan_diag::message("E017.expect_without_code", &[]));
    };
    let before = cx.diags.len();
    let mut k = 0;
    cx.diags.retain(|x| {
        k += 1;
        !range.contains(&(k - 1)) || *x.code != *code
    });
    let dropped = before - cx.diags.len();
    let denied = cx
        .diags
        .iter()
        .any(|x| x.code == "E277" && x.span == d.span);
    if cx.site.is_some() {
        // Counted over every impl the block produced; W810 is raised at the trait.
        if let Some((_, _, n)) = cx.derived_expects.get_mut(&d.span) {
            *n += dropped + usize::from(denied);
        }
    } else if dropped == 0 && !denied {
        cx.warn(
            "W810",
            d.span,
            item,
            yan_diag::message("W810", &[("code", code)]),
        );
    }
    Ok(dropped)
}

/// `@deny(code)` (18.2, R797) on `own`, or enclosing it on `outer`: the lint is an error in
/// `range`; E277 for an `@expect` of the same code on `own`, E278 for a code that is not a W8xx
/// lint.
fn deny(
    own: &[j::Decorator],
    outer: &[j::Decorator],
    item: &str,
    range: Range<usize>,
    cx: &mut Cx,
) {
    // A module's `@@deny` encloses every item (Yan Agent has no attribute on a nested item).
    let denials = own
        .iter()
        .map(|d| (true, d))
        .chain(outer.iter().map(|d| (false, d)))
        .filter(|(_, d)| d.path == ["deny"]);
    for (is_own, d) in denials {
        for code in d
            .args
            .as_deref()
            .unwrap_or_default()
            .iter()
            .filter_map(code_of)
        {
            if !is_lint(code) {
                if is_own {
                    cx.err(
                        "E278",
                        d.span,
                        item,
                        yan_diag::message("E278", &[("code", code)]),
                    );
                }
                continue;
            }
            for e in own {
                let expects = e.path == ["expect"]
                    && e.args
                        .as_deref()
                        .unwrap_or_default()
                        .first()
                        .and_then(code_of)
                        == Some(code);
                if expects {
                    cx.err(
                        "E277",
                        e.span,
                        item,
                        yan_diag::message("E277", &[("code", code)]),
                    );
                }
            }
            for dg in &mut cx.diags[range.clone()] {
                if dg.code == code && dg.severity == yan_diag::Severity::Warning {
                    dg.severity = yan_diag::Severity::Error;
                }
            }
        }
    }
}

/// An expression that allocates (5.7, R447).
pub(crate) fn allocates(x: &j::Expr) -> bool {
    use j::ExprKind as K;
    matches!(
        x.kind,
        K::List(_) | K::Set(_) | K::Dict(_) | K::Comp { .. } | K::FStr { .. }
    )
}

/// An `Rc` or `Arc` count operation: construction and `share` (5.7, R447).
pub(crate) fn counts_rc(x: &j::Expr) -> bool {
    let j::ExprKind::Call(c, _) = &x.kind else {
        return false;
    };
    let counted = |n: &str| matches!(n, "Rc" | "Arc");
    match &c.kind {
        j::ExprKind::Name(n) => counted(n),
        j::ExprKind::Attr(b, m, _) => {
            m == "share" || matches!(&b.kind, j::ExprKind::Name(n) if counted(n))
        }
        _ => false,
    }
}

/// `@forbid(...)` on the function `f` (5.7). E900 for every expression that allocates under
/// `alloc`, and every `Rc` or `Arc` count operation under `rc`. Not transitive; the profile check
/// owns the call graph.
fn forbids(f: Option<&j::FuncDef>, args: &[j::Arg], cx: &mut Cx) -> R<()> {
    for a in args {
        match code_of(a) {
            Some("alloc") => {
                // Whether a comprehension is built is known once the module is in Yan Core (R480).
                let comp = |x: &j::Expr| matches!(x.kind, j::ExprKind::Comp { .. });
                forbid(f, cx, "alloc", |x| allocates(x) && !comp(x));
                if let Some(f) = f {
                    let at = find(f, comp).into_iter().map(|x| (x.span, f.name.clone()));
                    cx.built.extend(at);
                }
            }
            Some("rc") => forbid(f, cx, "rc", counts_rc),
            _ => return unsupported(yan_diag::message("E017.forbid_other_than", &[])),
        }
    }
    Ok(())
}

/// Every expression of `f`'s body satisfying `hit`, in source order.
pub(crate) fn find(f: &j::FuncDef, hit: impl Fn(&j::Expr) -> bool) -> Vec<&j::Expr> {
    let mut found = Vec::new();
    let mut stack: Vec<&[j::Stmt]> = f.body.iter().map(|b| b.stmts.as_slice()).collect();
    while let Some(stmts) = stack.pop() {
        for s in stmts {
            for e in lower::stmt_exprs(s) {
                lower::walk(e, &mut |x| {
                    if hit(x) {
                        found.push(x);
                    }
                });
            }
            stack.extend(lower::sub_blocks(s));
        }
    }
    found.sort_by_key(|x| (x.span.line, x.span.col));
    found
}

/// E900 for each comprehension of a `@forbid(alloc)` function that `m` builds.
pub(crate) fn forbid_built(m: &yan_core::ast::Module, cx: &mut Cx) {
    let found = std::mem::take(&mut cx.built);
    if found.is_empty() {
        return;
    }
    let fused = yan_opt::fused(m);
    for (at, name) in found.into_iter().filter(|(at, _)| !fused.contains(at)) {
        let msg = yan_diag::message("decorators.forbid_alloc_allocates", &[("name", &name)]);
        cx.err("E900", at, &name, msg);
    }
}

fn forbid(f: Option<&j::FuncDef>, cx: &mut Cx, what: &str, hit: impl Fn(&j::Expr) -> bool) {
    let Some(f) = f else {
        return;
    };
    let found: Vec<Span> = find(f, hit).into_iter().map(|x| x.span).collect();
    for at in found {
        let msg = match what {
            "alloc" => yan_diag::message(
                "decorators.forbid_alloc_allocates",
                &[("name", &f.name.to_string())],
            ),
            _ => yan_diag::message(
                "decorators.forbid_counts_reference",
                &[("name", &f.name.to_string()), ("what", what)],
            ),
        };
        cx.err("E900", at, &f.name, msg);
    }
}

/// E715: in a `@reentrant` handler, a local bound from actor state and used after a suspension
/// (9.6, R397). Only top-level statements are followed.
fn reentrant(it: &j::Item, cx: &mut Cx) {
    let j::ItemKind::Func(f) = &it.kind else {
        return;
    };
    let Some(j::Param::Value { name: state, .. }) = f.params.first() else {
        return;
    };
    let mut reads: Vec<(String, Span)> = Vec::new();
    let mut suspended = false;
    let mut flagged = Vec::new();
    for s in f.body.iter().flat_map(|b| &b.stmts) {
        let mut used = Vec::new();
        let mut suspends = false;
        let mut state_read = None;
        for e in lower::stmt_exprs(s) {
            lower::walk(e, &mut |x| match &x.kind {
                j::ExprKind::Name(n) => used.push(n.clone()),
                j::ExprKind::Attr(b, _, _) if matches!(&b.kind, j::ExprKind::Name(n) if n == state) =>
                {
                    state_read.get_or_insert(x.span);
                }
                j::ExprKind::Call(c, _) => {
                    if let j::ExprKind::Attr(b, m, _) = &c.kind {
                        suspends |=
                            m == "sleep" && matches!(&b.kind, j::ExprKind::Name(n) if n == "time");
                    }
                }
                _ => {}
            });
        }
        if suspended {
            for (n, at) in &reads {
                if used.contains(n) && !flagged.contains(at) {
                    flagged.push(*at);
                }
            }
        }
        suspended |= suspends;
        if let (j::StmtKind::Assign { target, .. }, Some(at)) = (&s.kind, state_read)
            && let j::ExprKind::Name(n) = &target.kind
        {
            reads.push((n.clone(), at));
        }
    }
    for at in flagged {
        cx.err(
            "E715",
            at,
            &f.name,
            yan_diag::message("E715", &[("name", &f.name)]),
        );
    }
}

pub(crate) fn decorator_span(it: &j::Item, k: usize) -> Span {
    it.decorators[k].span
}

/// The first MessageFormat 2 problem in `m` that 17.5 names: unbalanced braces (E551),
/// unbalanced markup (E555), or a `.match` with no `*` arm that misses a plural category of
/// the source locale (E554). The source locale is English, whose categories are one and other.
fn message_error(m: &str) -> Option<(&'static str, &'static str)> {
    let mut depth = 0i32;
    let mut tags: Vec<String> = Vec::new();
    let mut chars = m.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        match c {
            '\\' => {
                chars.next();
            }
            '{' => {
                depth += 1;
                let rest = &m[i + 1..];
                let body = &rest[..rest.find('}').unwrap_or(rest.len())];
                if let Some(t) = body.strip_prefix('#') {
                    if !t.trim_end().ends_with('/') {
                        tags.push(name_of(t));
                    }
                } else if let Some(t) = body.strip_prefix('/')
                    && tags.pop() != Some(name_of(t))
                {
                    return Some(("E555", "E555.markup_closes_tag"));
                }
            }
            '}' => {
                depth -= 1;
                if depth < 0 {
                    return Some(("E551", "E551.closes_nothing"));
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Some(("E551", "E551.never_closed"));
    }
    if !tags.is_empty() {
        return Some(("E555", "E555.markup_opens_tag"));
    }
    if m.trim_start().starts_with('.') && m.contains(".match") {
        let keys: Vec<&str> = m
            .lines()
            .skip_while(|l| !l.trim_start().starts_with(".match"))
            .skip(1)
            .filter_map(|l| l.split("{{").next())
            .flat_map(str::split_whitespace)
            .collect();
        let covered = keys.contains(&"*") || (keys.contains(&"one") && keys.contains(&"other"));
        if !covered {
            return Some(("E554", "E554.match_misses_plural"));
        }
    }
    None
}

fn name_of(t: &str) -> String {
    t.split(|c: char| c.is_whitespace() || c == '/')
        .next()
        .unwrap_or("")
        .to_owned()
}

/// E282 once per field of `it` whose type does not implement the derived trait `tr`, at the
/// field's type annotation (R872, R873).
fn fields(g: &Globals, it: &j::Item, item: &str, tr: &str, cx: &mut Cx) {
    // A value that no variant names has no name on the wire (R1649).
    if tr == "Wire" && g.is_c_enum(item) {
        let msg = yan_diag::message("E282.c_enum_wire", &[("name", item)]);
        return cx.err("E282", it.span, item, msg);
    }
    let owned: Vec<(String, &[crate::Field])> = match &it.kind {
        j::ItemKind::Record(c) => g
            .records
            .get(&c.name)
            .map(|fs| vec![(c.name.clone(), fs.as_slice())])
            .unwrap_or_default(),
        j::ItemKind::Type(t) => g
            .sums
            .get(&t.name)
            .map(|vs| {
                vs.iter()
                    .map(|(v, fs)| (v.clone(), fs.as_slice()))
                    .collect()
            })
            .unwrap_or_default(),
        _ => return,
    };
    for (owner, fs) in owned {
        for f in fs {
            if tr == "Wire" {
                if matches!(&f.ty, Ty::Option(e) if matches!(**e, Ty::Option(_))) {
                    cx.err(
                        "E330",
                        f.ty_span,
                        item,
                        yan_diag::message("E330", &[("owner", &owner), ("name", &f.name)]),
                    );
                } else if matches!(&it.kind, j::ItemKind::Type(_))
                    && f.wire_name() == g.tag_of(item)
                {
                    cx.err(
                        "E330",
                        f.ty_span,
                        item,
                        yan_diag::message(
                            "E330.clashes_json_tag",
                            &[
                                ("owner", &owner),
                                ("name", &f.name),
                                ("tag_of", g.tag_of(item)),
                                ("item", item),
                            ],
                        ),
                    );
                }
            }
            // A parameter of a generic sum is checked where the sum is instantiated.
            let probe;
            let f = match g.type_params.get(item) {
                Some(ps) => {
                    let map: Vec<_> = ps.iter().map(|p| (p.clone(), Ty::Int)).collect();
                    probe = crate::Field {
                        vis: f.vis,
                        name: f.name.clone(),
                        ty: f.ty.subst(&map),
                        ty_span: f.ty_span,
                        default: None,
                        wire: f.wire.clone(),
                        attrs: Vec::new(),
                    };
                    &probe
                }
                None => f,
            };
            let Err(msg) = field_ok(g, &owner, f, tr) else {
                continue;
            };
            cx.err("E282", f.ty_span, item, msg);
            if tr == "Wire"
                && has_capability(&f.ty)
                && let Some(d) = cx.diags.last_mut()
            {
                d.notes
                    .push(yan_diag::message("E282.note_capabilities_never_wire", &[]));
            }
            // A float is not `Ord` but has the total order `TotalOrd` (RFC 0169 D6).
            if tr == "Ord"
                && offender(g, &f.ty, "TotalOrd").is_none()
                && let Some(d) = cx.diags.last_mut()
            {
                d.notes.push(yan_diag::message("E282.note_total_ord", &[]));
            }
        }
    }
}

/// Whether `t` names the type parameter `p`.
fn names(t: &Ty, p: &str) -> bool {
    t.subst(&[(p.to_owned(), Ty::Unit)]) != *t
}

/// E282 for a type argument of generic sum `sum` that a derived trait of the sum cannot hold:
/// a capability, a callable, a type without the derive (design D6). What the trait needs of a
/// parameter it needs of the fields that name it (R1183), so nothing of one that no field names.
pub(crate) fn instance(g: &Globals, sum: &str, args: &[Ty], span: Span, cx: &mut Cx) {
    let Some(ps) = g.type_params.get(sum) else {
        return;
    };
    for tr in FIELD_TRAITS {
        if !g.derived.contains(&(tr.to_owned(), sum.to_owned())) {
            continue;
        }
        for (p, t) in ps.iter().zip(args) {
            let record = g.records.get(sum).into_iter().flatten();
            let variants = g.sums.get(sum).into_iter().flatten().flat_map(|(_, fs)| fs);
            if !record.chain(variants).any(|f| names(&f.ty, p)) {
                continue;
            }
            let f = crate::Field {
                vis: j::Vis::Private,
                name: p.clone(),
                ty: t.clone(),
                ty_span: span,
                default: None,
                wire: None,
                attrs: Vec::new(),
            };
            let Err(msg) = field_ok(g, sum, &f, tr) else {
                continue;
            };
            cx.err(
                "E282",
                span,
                "",
                yan_diag::message("E282", &[("sum", sum), ("msg", &msg)]),
            );
            if tr == "Wire"
                && has_capability(t)
                && let Some(d) = cx.diags.last_mut()
            {
                d.notes
                    .push(yan_diag::message("E282.note_capabilities_never_wire", &[]));
            }
        }
    }
}

fn field_ok(g: &Globals, owner: &str, f: &crate::Field, tr: &str) -> Result<(), String> {
    if tr == "Wire" {
        return crate::wire::schema(g, owner, f, &f.ty, &mut Vec::new()).map(|_| ());
    }
    match offender(g, &f.ty, tr) {
        None => Ok(()),
        Some(t) => Err(yan_diag::message(
            "decorators.type_which_does",
            &[
                ("owner", owner),
                ("name", &f.name.to_string()),
                ("t", &t.to_string()),
                (
                    "else",
                    (if matches!(t, Ty::Data(n) if !STD.caps.contains(n)) {
                        "derive"
                    } else {
                        "implement"
                    }),
                ),
                ("tr", tr),
            ],
        )),
    }
}

/// The first type inside `t` that cannot implement `tr`. Std types not listed here are assumed to.
fn offender<'a>(g: &Globals, t: &'a Ty, tr: &str) -> Option<&'a Ty> {
    let all = |ts: &'a [Ty]| ts.iter().find_map(|t| offender(g, t, tr));
    match t {
        Ty::Fn(..) => Some(t),
        Ty::Data(n) if STD.caps.contains(n) => Some(t),
        Ty::Data(n) if g.std_records.contains(n) || g.std_sums.contains(n) => None,
        Ty::Data(n) => (!g.derived.contains(&(tr.to_owned(), n.clone()))
            && !g.impls.contains_key(&(tr.to_owned(), n.clone())))
        .then_some(t),
        // Floats are neither `Hash` (R344) nor `Ord` (RFC 0169 D2); they are `TotalOrd`.
        t if t.is_float() && matches!(tr, "Hash" | "Ord") => Some(t),
        Ty::Set(_) | Ty::Dict(..) if matches!(tr, "Ord" | "Hash" | "TotalOrd") => Some(t),
        Ty::List(e) | Ty::Set(e) | Ty::Option(e) => offender(g, e, tr),
        Ty::Dict(k, v) => offender(g, k, tr).or_else(|| offender(g, v, tr)),
        Ty::Tuple(ts) => all(ts),
        _ => None,
    }
}

fn has_capability(t: &Ty) -> bool {
    match t {
        Ty::Data(n) => STD.caps.contains(n),
        Ty::List(e) | Ty::Set(e) | Ty::Option(e) => has_capability(e),
        Ty::Dict(k, v) => has_capability(k) || has_capability(v),
        Ty::Tuple(ts) => ts.iter().any(has_capability),
        _ => false,
    }
}

/// `@output_only` on a capability trait: no operation returns a value or declares `fail` (RFC 0101 D2).
fn output_only(it: &j::Item, cx: &mut Cx) {
    let j::ItemKind::Trait(t) = &it.kind else {
        return cx.err(
            "E338",
            it.span,
            it.kind.name(),
            yan_diag::message("E338", &[]),
        );
    };
    if !it.decorators.iter().any(|d| d.path == ["capability"]) {
        return cx.err("E338", it.span, &t.name, yan_diag::message("E338", &[]));
    }
    for (_, f) in &t.sigs {
        let returns = f.ret.as_ref().is_some_and(|r| {
            !r.fail.is_empty() || r.ty.as_ref().is_some_and(|ty| *ty != j::Type::None)
        });
        if returns {
            cx.err(
                "E338",
                f.name_span,
                &t.name,
                yan_diag::message(
                    "E338.output_trait_but",
                    &[("name", &f.name), ("name2", &t.name)],
                ),
            );
        }
    }
}
