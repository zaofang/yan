//! M0 validator and type checker over Yan IR.
//!
//! It reports only what it can prove from the module alone. A type it cannot work out, such as
//! a std result or a generic instance, is unknown and never produces a mismatch.

mod actor_msg;
#[cfg(test)]
mod actor_msg_tests;
#[cfg(test)]
mod actor_state_tests;
mod addr_word;
#[cfg(test)]
mod array_storage_tests;
mod attrs;
mod body_caps;
mod body_end;
mod bounds;
#[cfg(test)]
mod bounds_tests;
mod brought;
#[cfg(test)]
mod cap_arg_mode_tests;
#[cfg(test)]
mod cap_sharing_tests;
mod captures;
mod carried;
#[cfg(test)]
mod carried_tests;
mod changes;
#[cfg(test)]
mod changes_tests;
mod clause_ty;
#[cfg(test)]
mod clause_ty_tests;
mod closure_auto;
#[cfg(test)]
mod closure_auto_tests;
mod const_lits;
#[cfg(test)]
mod const_places_tests;
mod contracts;
mod cover;
mod ctor_fits;
#[cfg(test)]
mod ctor_fits_tests;
mod ex_panics;
mod exhaustive;
#[cfg(test)]
mod extern_values_tests;
mod failing_escape;
mod flags;
mod float_keys;
mod flow;
mod fn_fits;
#[cfg(test)]
mod fn_shape_tests;
#[cfg(test)]
mod fn_type_uses_tests;
#[cfg(test)]
mod fn_value_callee_tests;
#[cfg(test)]
mod fn_value_caps_tests;
mod foreign_args;
#[cfg(test)]
mod foreign_args_tests;
mod freestanding;
#[cfg(test)]
mod freestanding_tests;
mod hand_back;
mod heap_use;
#[cfg(test)]
mod heap_use_tests;
#[cfg(test)]
mod impl_head_tests;
mod impls;
#[cfg(test)]
mod impls_tests;
mod inherited;
mod inst;
mod intrinsic_args;
#[cfg(test)]
mod intrinsic_args_tests;
mod keeps;
#[cfg(test)]
mod keeps_tests;
pub mod known;
mod linear_targs;
mod linear_ty;
#[cfg(test)]
mod linear_ty_tests;
#[cfg(test)]
mod lit_fit_tests;
mod loans;
mod lock_free;
mod methods;
#[cfg(test)]
mod module_places_tests;
mod nondet;
#[cfg(test)]
mod nondet_tests;
mod once_tasks;
mod one_place;
mod operand_ty;
#[cfg(test)]
mod operand_ty_tests;
pub mod own;
mod own_name;
#[cfg(test)]
mod own_name_tests;
mod passing;
mod pat_fits;
mod post;
mod raise_up;
#[cfg(test)]
mod release_tests;
#[cfg(test)]
mod send_ty_tests;
#[cfg(test)]
mod std_hof_tests;
#[cfg(test)]
mod std_passing_tests;
#[cfg(test)]
mod std_ptr_args_tests;
mod targ_count;
#[cfg(test)]
mod targ_count_tests;
mod top_level;
#[cfg(test)]
mod top_level_tests;
mod unsafe_ops;
#[cfg(test)]
mod unsafe_ops_tests;
#[cfg(test)]
mod unsafe_values_tests;
#[cfg(test)]
mod view_copy_tests;
#[cfg(test)]
mod view_lent_tests;
#[cfg(test)]
mod view_read_tests;
mod views;
mod widen;
#[cfg(test)]
mod written_impls_tests;

pub use flags::{
    closure_drop_flags, drop_flags, flag_suffix, flagged_drop, owned_binders, return_check_at,
};
pub use inherited::on_entry;
pub use loans::is_temporary;
pub use post::check_optimized;
pub use views::par_exports;

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::mem;

use yan_callgraph::{Cap, Edge, Graph};
use yan_core::ast::*;
use yan_core::auto_traits::{auto_traits, holds_mutex};
use yan_core::bindings::Site;
use yan_core::failing::call_fail_type;
use yan_core::{intrinsics, subst, type_text};
use yan_diag::{Applicability, Diagnostic, Span};

use inst::{Facts, GenericCall, at_calls, own_tparam, tparams};

/// The type of a handler of `alloc`: the operation, the block, its size, its alignment and the new
/// size, for a block or null. `mem.serving` makes one of an `Allocator`.
const ALLOC_HANDLER: &str = "Fn(let i64, let Ptr[u8], let i64, let i64, let i64) -> Ptr[u8]";

/// Types whose `copy` is E416: they implement `Share` (4.2).
const SHARE: [&str; 5] = ["Rc", "Arc", "Weak", "Sender", "Receiver"];
/// A function of a std trait called through a bound, and the trait (#2668).
type BoundCall = (String, String);

/// E017 for a generic function instantiated with a type the module defines no function of where
/// the function, or a generic function it forwards to, calls that function through a bound on a
/// std trait: a std capability's handler type (`pool() -> Sched`), whose operations a call
/// through a bound does not reach yet (#2668).
fn generic_bound_calls(
    g: &Globals,
    file: &str,
    src: &str,
    through: &Facts<BoundCall>,
    calls: &[GenericCall],
    diags: &mut Vec<Diagnostic>,
) {
    for (c, t, (m, tr)) in at_calls(g, through, calls) {
        let TArg::Type(ty_arg @ Type::Named(n)) = t else {
            continue;
        };
        let ty = n.path.join(".");
        // A type parameter of the caller passes the fact on to its own callers (`forwarded`).
        let forwards = g
            .body(&c.caller)
            .is_some_and(|(_, f, outer)| own_tparam(f, outer, t).is_some());
        if n.args.is_empty()
            && !forwards
            && g.decl(&ty).is_none()
            && !g.methods.has(ty_arg, m.as_str())
        {
            let msg = yan_diag::message(
                "E017.std_trait_function_handler",
                &[
                    ("m", m.as_str()),
                    ("tr", tr.as_str()),
                    ("callee", c.callee.as_str()),
                    ("ty", ty.as_str()),
                ],
            );
            diags.push(error(file, src, &c.item, "E017", c.span, msg));
        }
    }
}

/// What the names of trait `t` stand for in its impl `i` (R1216): `Self`, the associated types
/// and the trait's type parameters.
pub fn impl_env(i: &Impl, t: &Trait) -> yan_core::subst::Env {
    let (own, _) = methods::assoc_env(i);
    let mut args = i.trait_.args.clone();
    yan_core::subst::targs(&mut args, &own, &mut |_| {});
    let mut env = own;
    env.extend(yan_core::subst::env(&t.tparams, &args));
    env
}

pub fn check(file: &str, src: &str, m: &Module) -> Vec<Diagnostic> {
    check_in(file, src, m, false)
}

/// [`check`] for `--level release` (8.5) when `release` is set.
pub fn check_in(file: &str, src: &str, m: &Module, release: bool) -> Vec<Diagnostic> {
    check_after(file, src, m, release, &[])
}

/// [`check_in`] with the loan analysis (#3561 step 1) beside the old passes. `prior` holds the
/// elaborator's diagnostics: a body the surface pass already reports a borrow error in is left
/// to it.
pub fn check_after(
    file: &str,
    src: &str,
    m: &Module,
    release: bool,
    prior: &[Diagnostic],
) -> Vec<Diagnostic> {
    let build = Build {
        release,
        ..Default::default()
    };
    check_build(file, src, m, build, prior)
}

/// What the program is built for.
#[derive(Clone, Copy, Default)]
pub struct Build {
    /// `--level release` (8.5).
    pub release: bool,
    /// Platform `freestanding` (7.3), which profile `embedded` implies (17.1).
    pub freestanding: bool,
    /// The manifest names that platform and no function for a panic to call (R1645).
    pub no_abort: bool,
}

/// [`check_after`] for `build`.
pub fn check_build(
    file: &str,
    src: &str,
    m: &Module,
    build: Build,
    prior: &[Diagnostic],
) -> Vec<Diagnostic> {
    run(file, src, m, build, Loans::Beside(prior)).0
}

/// Where the loan analysis (#3561) runs while it lives beside the old passes.
#[derive(Clone, Copy)]
enum Loans<'a> {
    /// Only in a body where neither the old passes nor `prior` report E402, E406 or E414.
    Beside(&'a [Diagnostic]),
    /// Not at all.
    Off,
    /// In every body, its findings kept apart.
    Alone,
}

const BORROW_CODES: [&str; 3] = ["E402", "E406", "E414"];

/// The borrow findings (E402, E406, E414) the differential gate of #3561 compares.
pub struct BorrowVerdicts {
    /// The old passes' in this crate.
    pub old: Vec<Diagnostic>,
    /// The part of `old` the view pass reports, which step 3 switches off.
    pub views: Vec<Diagnostic>,
    /// The loan analysis's, run alone in every body.
    pub loans: Vec<Diagnostic>,
}

pub fn borrow_verdicts(file: &str, src: &str, m: &Module) -> BorrowVerdicts {
    let mut old = run(file, src, m, Build::default(), Loans::Off).0;
    old.retain(|d| BORROW_CODES.contains(&d.code.as_str()));
    let (_, loans, views) = run(file, src, m, Build::default(), Loans::Alone);
    BorrowVerdicts { old, views, loans }
}

fn run(
    file: &str,
    src: &str,
    m: &Module,
    build: Build,
    loans: Loans<'_>,
) -> (Vec<Diagnostic>, Vec<Diagnostic>, Vec<Diagnostic>) {
    // The passes see each place argument through a variable, as the backends pass it (RFC
    // 0191); the loan analysis sees the place.
    let (lent, unlent) = yan_core::lent::unlend(m);
    let original = m;
    let m: &Module = &lent;
    let mut g = Globals::new(m);
    g.bare = build.freestanding.then(|| heap_use::Bare::new(m));
    let g = g;
    let mut diags = Vec::new();
    let module = m.path.join(".");
    for u in unlent {
        let what = yan_diag::message(u.what, &[]);
        let msg = yan_diag::message("E017.unsupported", &[("what", &what)]);
        diags.push(error(
            file,
            src,
            &qualified(&module, &u.item),
            "E017",
            u.at,
            msg,
        ));
    }
    let alone: std::cell::RefCell<Vec<Diagnostic>> = Default::default();
    let viewed: std::cell::RefCell<Vec<Diagnostic>> = Default::default();
    attrs::check(file, src, m, &mut diags);
    attrs::exports(file, src, m, &mut diags);
    impls::check(&g, file, src, m, &mut diags);
    float_keys::check(file, src, m, &mut diags);
    const_lits::check(file, src, m, &mut diags);
    let mut graph = Graph::default();
    let has_invariant = std::cell::Cell::new(false);
    let asked: std::cell::RefCell<Facts<inst::Trait>> = Default::default();
    let bound_calls: std::cell::RefCell<Facts<BoundCall>> = Default::default();
    let dispatches: std::cell::RefCell<inst::Dispatches> = Default::default();
    let generic_calls: std::cell::RefCell<Vec<GenericCall>> = Default::default();
    let handlers: std::cell::RefCell<Vec<bounds::Handler>> = Default::default();
    let task_roots: std::cell::RefCell<HashSet<String>> = Default::default();
    let once_pending: std::cell::RefCell<Vec<once_tasks::Pending>> = Default::default();
    let changes: std::cell::RefCell<changes::Changes> = Default::default();
    let unserved: std::cell::RefCell<heap_use::Bodies> = Default::default();
    // `outer` holds the type parameters of the impl a method belongs to (RFC 0114).
    // `key` is the body's call-graph key: its path, or `Type.m` for a method (#2739).
    let body = |key: String,
                (def, placed): (&FnDef, &FnDef),
                outer: &[TParam],
                is_gen: bool,
                ends: bool,
                item: String,
                diags: &mut Vec<Diagnostic>| {
        ex_panics::check(file, src, &item, def, diags);
        let start = diags.len();
        match loans {
            Loans::Beside(_) => views::signature(&g, file, src, &item, def, diags),
            _ => views::check(&g, file, src, &item, def, diags),
        }
        // The `from` rules are on the signature and leave the body to the loan analysis.
        let body_start = diags.len();
        if matches!(loans, Loans::Alone) {
            let mut sig = Vec::new();
            views::signature(&g, file, src, &item, def, &mut sig);
            let borrow = (diags[start..].iter())
                .filter(|d| BORROW_CODES.contains(&d.code.as_str()) && !sig.contains(d));
            viewed.borrow_mut().extend(borrow.cloned());
        }
        let mut cx = Cx::new(&g, file, src, item.clone(), def, is_gen);
        cx.outer = outer;
        cx.key = key.clone();
        cx.contracts(&def.contracts);
        if let Some(sig) = g.methods.stated(&key) {
            cx.inherits(def, sig);
        }
        if let Some(b) = &def.body {
            let entry = cx.flow.cur;
            cx.block(b);
            cx.body_end(entry, b, def.name_span, ends);
        }
        cx.finish();
        cx.flow_findings();
        has_invariant.set(has_invariant.get() || cx.has_invariant);
        diags.append(&mut cx.diags);
        match loans {
            Loans::Beside(prior) => {
                let elaborated = prior
                    .iter()
                    .filter(|d| d.item == item || format!("{module}.{}", d.item) == item);
                let reported: HashSet<String> = (diags[body_start..].iter().chain(elaborated))
                    .map(|d| d.code.clone())
                    .collect();
                loans::check(&g, file, src, &item, placed, &reported, diags);
            }
            Loans::Off => {}
            Loans::Alone => {
                let none = HashSet::new();
                loans::check(&g, file, src, &item, placed, &none, &mut alone.borrow_mut());
            }
        }
        let asks = (mem::take(&mut cx.asked).into_iter()).map(|(a, t)| ((type_text(&t), a), t));
        (asked.borrow_mut().entry(key.clone()).or_default()).extend(asks);
        (bound_calls.borrow_mut().entry(key.clone()).or_default())
            .extend(inst::bound_facts(mem::take(&mut cx.bound_calls)));
        let ds = mem::take(&mut cx.dispatches).into_iter();
        (dispatches.borrow_mut().entry(key.clone()).or_default()).extend(ds.map(|d| (d.text(), d)));
        task_roots
            .borrow_mut()
            .extend(mem::take(&mut cx.task_calls));
        once_pending.borrow_mut().append(&mut cx.once_pending);
        for (cap, ty, span) in mem::take(&mut cx.handlers) {
            handlers.borrow_mut().push(bounds::Handler {
                caller: key.clone(),
                item: cx.item.clone(),
                cap,
                ty,
                span,
            });
        }
        for (callee, targs, span) in mem::take(&mut cx.generic_calls) {
            generic_calls.borrow_mut().push(GenericCall {
                caller: key.clone(),
                item: cx.item.clone(),
                callee,
                targs,
                span,
            });
        }
        if build.freestanding {
            (unserved.borrow_mut()).add(&key, &cx.item, &cx.unserved, &cx.callees);
        }
        cx.callees.extend(mem::take(&mut cx.unserved.served));
        let own = mem::take(&mut cx.changes);
        changes.borrow_mut().add(&key, &cx.item, own, &cx.callees);
        cx.callees
    };
    for (it, orig) in m.items.iter().zip(&original.items) {
        match (&it.kind, &orig.kind) {
            (ItemKind::Fn(f) | ItemKind::Gen(f), ItemKind::Fn(o) | ItemKind::Gen(o)) => {
                let key = f.path.join(".");
                let c = body(
                    key.clone(),
                    (f, o),
                    &[],
                    matches!(it.kind, ItemKind::Gen(_)),
                    matches!(it.kind, ItemKind::Gen(_)),
                    format!("{module}.{key}"),
                    &mut diags,
                );
                graph.add_fn(&key, c, caps(f));
            }
            (ItemKind::Impl(imp), ItemKind::Impl(oimp)) => {
                if let (_, Some(a)) = methods::assoc_env(imp) {
                    let what = format!(
                        "associated type `{a}`, which grows past the instantiation bound (R772)"
                    );
                    diags.push(error(
                        file,
                        src,
                        &format!("{module}.{}", imp.trait_.path.join(".")),
                        "E017",
                        it.span,
                        yan_diag::message("E017.unsupported", &[("what", &what)]),
                    ));
                }
                let is_drop = imp.trait_.path.last().is_some_and(|n| n == "Drop");
                for (f, o) in imp.fns.iter().zip(&oimp.fns) {
                    let item = format!("{module}.{}", f.path.join("."));
                    if is_drop {
                        check_drop(&g, file, src, &item, f, imp, it.span, &mut diags);
                    }
                    let name = f.path.join(".");
                    let key = (g.methods.impl_body(imp, &name))
                        .expect("every impl body has a key")
                        .to_owned();
                    let c = body(
                        key.clone(),
                        (f, o),
                        &imp.tparams,
                        false,
                        false,
                        item,
                        &mut diags,
                    );
                    graph.add_fn(&key, c, caps(f));
                }
            }
            (ItemKind::Trait(t), ItemKind::Trait(ot)) => {
                let own = methods::implicit(t);
                let stated = |f: &FnDef| f.body.is_some() || !f.contracts.is_empty();
                for (f, o) in (t.sigs.iter().zip(&ot.sigs)).filter(|(f, _)| stated(f)) {
                    let key = format!("{}.{}", t.path.join("."), f.path.join("."));
                    // The `Self` of a default body or a clause and the trait's parameters are
                    // its own (#2793 item 2).
                    let c = body(
                        key.clone(),
                        (f, o),
                        &own,
                        false,
                        false,
                        format!("{module}.{}", f.path.join(".")),
                        &mut diags,
                    );
                    graph.add_fn(&key, c, caps(f));
                }
            }
            (ItemKind::Test(t), ItemKind::Test(o)) => {
                let def = |body: &Block| FnDef {
                    vis: Vis::Private,
                    is_unsafe: false,
                    path: t.path.clone(),
                    name_span: it.span,
                    tparams: Vec::new(),
                    params: Vec::new(),
                    ret: Type::Named(Named {
                        path: vec!["Unit".into()],
                        args: Vec::new(),
                    }),
                    from: Vec::new(),
                    fail: None,
                    contracts: Vec::new(),
                    body: Some(body.clone()),
                };
                body(
                    t.path.join("."),
                    (&def(&t.body), &def(&o.body)),
                    &[],
                    false,
                    // A test passes where its body ends (RFC 0220 D1).
                    true,
                    format!("{module}.{}", t.path.join(".")),
                    &mut diags,
                );
            }
            (ItemKind::Lazy(_) | ItemKind::Const(_), _) => {
                top_level::item(&g, file, src, &module, it, &mut diags)
            }
            _ => {}
        }
    }
    for f in task_roots.take() {
        graph.add_task_root(&f);
    }
    once_tasks::report(&graph, once_pending.take(), file, src, &mut diags);
    let changes = changes.take();
    let calls = generic_calls.borrow();
    changes.check(&g, (file, src), &calls, &dispatches.borrow(), &mut diags);
    if !diags
        .iter()
        .any(|d| d.severity == yan_diag::Severity::Error)
    {
        changes.written_impls(&g, (file, src), &calls, &mut diags);
    }
    drop(calls);
    // The bounds step of 22.3's check order, at the calls as written (#2140 item 11).
    bounds::check(
        &g,
        file,
        src,
        &generic_calls.borrow(),
        &handlers.take(),
        &mut diags,
    );
    // 8.4: recursion needs `decreases` only in a module that uses contracts.
    // Facts about type parameters are decided where the type arguments are known (#2775).
    let mut analysis = inst::Analysis::new();
    let (generic_calls, dispatches, deep) =
        inst::resolved(&g, dispatches.take(), generic_calls.take(), &mut analysis);
    let asked = inst::forwarded(
        &g,
        asked.take(),
        &generic_calls,
        |t, a| inst::lacks(&g, *a, t),
        &mut analysis,
    );
    let through = inst::forwarded(
        &g,
        bound_calls.take(),
        &generic_calls,
        |_, _| false,
        &mut analysis,
    );
    let facts: Vec<(&String, &Type)> = (asked.iter())
        .flat_map(|(k, f)| f.values().map(move |t| (k, t)))
        .chain((through.iter()).flat_map(|(k, f)| f.values().map(move |t| (k, t))))
        .chain((dispatches.iter()).flat_map(|(k, d)| d.values().map(move |d| (k, d.receiver()))))
        .collect();
    inst::undecided(
        &g,
        (file, src),
        &generic_calls,
        &facts,
        deep,
        &mut diags,
        &mut analysis,
    );
    inst::generic_asks(
        &g,
        file,
        src,
        &asked,
        &generic_calls,
        &mut diags,
        &mut analysis,
    );
    if let Some(d) = analysis.diagnostic(file, src) {
        diags.push(d);
    } else {
        generic_bound_calls(&g, file, src, &through, &generic_calls, &mut diags);
    }
    diags.extend(freestanding::abort_calls(
        &g,
        (file, src),
        build.freestanding,
        &module,
    ));
    // One that has no handler matters once the program is right otherwise.
    if !diags
        .iter()
        .any(|d| d.severity == yan_diag::Severity::Error)
    {
        diags.extend(freestanding::unbound(&g, (file, src), &module));
    }
    if build.freestanding {
        diags.extend(freestanding::check(
            &g,
            (file, src),
            &graph,
            &unserved.into_inner(),
            &module,
            build.no_abort,
        ));
    }
    if build.release {
        // The platform binds a default handler for each capability `main` reaches (7.3).
        let users = graph.users(g.fns.contains_key("main").then_some("main"), |c| {
            c.name == "toolchain" || c.ty == "Toolchain"
        });
        let def = |k: &str| g.body(k).map(|(_, f, _)| f);
        for f in users.into_iter().filter_map(def) {
            diags.push(error(
                file,
                src,
                &format!("{module}.{}", f.path.join(".")),
                "E318",
                f.name_span,
                yan_diag::message("E318.release_build_never", &[]),
            ));
        }
    }
    // Every body the graph has: functions, impl methods and trait default bodies (#2739).
    let bodies = || {
        g.fns
            .iter()
            .chain(&g.methods.defs)
            .map(|(k, f)| (k.as_str(), *f))
    };
    let contracts = has_invariant.get()
        || bodies().any(|(_, f)| {
            f.contracts.iter().any(|c| {
                matches!(
                    c,
                    Contract::Requires(_) | Contract::Ensures(_) | Contract::Example(..)
                )
            })
        });
    for (key, f) in bodies().filter(|_| contracts) {
        let decreases = f
            .contracts
            .iter()
            .any(|c| matches!(c, Contract::Decreases(_)));
        // A dispatched call is not recursion through a function body (R901, decision #2747).
        if !decreases && graph.recursive(key, &[Edge::Dyn]) {
            diags.push(error(
                file,
                src,
                &format!("{module}.{}", f.path.join(".")),
                "E602",
                f.name_span,
                yan_diag::message("E602.recursive_function_decreases", &[("key", key)]),
            ));
        }
    }
    (diags, alone.take(), viewed.take())
}

/// 5.4: a `drop` body uses no capability except `alloc`, and a `@linear` type, or one that holds
/// a `@linear` value (R1533), has no `Drop`.
#[allow(clippy::too_many_arguments)]
fn check_drop(
    g: &Globals,
    file: &str,
    src: &str,
    item: &str,
    f: &FnDef,
    imp: &Impl,
    impl_span: Span,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(Param::Cap { name, .. }) = f
        .params
        .iter()
        .find(|p| matches!(p, Param::Cap { ty, .. } if ty.path.last().is_none_or(|n| n != "Alloc")))
    {
        diags.push(error(
            file,
            src,
            item,
            "E421",
            f.name_span,
            yan_diag::message("E421.drop_takes_capability", &[("name", &name.to_string())]),
        ));
    }
    if g.holds_linear_ty(&imp.for_ty, linear_ty::Reach::Parts, None) {
        diags.push(error(
            file,
            src,
            item,
            "E421",
            impl_span,
            yan_diag::message("E421.linear_type_implement", &[]),
        ));
    }
}

/// The capabilities `f` takes.
fn caps(f: &FnDef) -> Vec<Cap> {
    f.params
        .iter()
        .filter_map(|p| match p {
            Param::Cap { name, ty } => Some(Cap {
                name: name.to_string(),
                ty: ty.path.last().cloned().unwrap_or_default(),
            }),
            Param::Value { .. } => None,
        })
        .collect()
}

/// `once Fn(..)`: a closure called at most once, which may own a `@linear` value (R815, R816).
fn is_once_fn(t: &Type) -> bool {
    matches!(t, Type::Fn(ft) if ft.once)
}

/// E327's fix (R816): `once` before the literal at `at`, and before the `Fn` of a plain function
/// type its `let` declares on the same line, so the binding takes the marked literal (E328).
fn with_once_fix(d: Diagnostic, src: &str, at: Span) -> Diagnostic {
    let word = |col: u32, w: &'static str| {
        let end_col = col + w.len() as u32;
        let span = Span {
            line: at.line,
            col,
            end_line: at.line,
            end_col,
        };
        (span, w, if w == "fn" { "once fn" } else { "once Fn" })
    };
    let mut edits = vec![word(at.col, "fn")];
    let line = src
        .lines()
        .nth(at.line.saturating_sub(1) as usize)
        .unwrap_or("");
    let head = line.get(..at.col.saturating_sub(1) as usize).unwrap_or("");
    if let Some(colon) = head.rfind(": ") {
        let ty = &head[colon + 2..];
        let skip = if ty.starts_with("par Fn(") { 4 } else { 0 };
        if ty[skip..].starts_with("Fn(") {
            edits.push(word((colon + 3 + skip) as u32, "Fn"));
        }
    }
    d.with_fix_edits(Applicability::Auto, "mark the closure `once`", &edits)
}

fn error(file: &str, src: &str, item: &str, code: &str, span: Span, message: String) -> Diagnostic {
    let line = src
        .lines()
        .nth(span.line.saturating_sub(1) as usize)
        .unwrap_or("");
    let from = (span.col.saturating_sub(1) as usize).min(line.len());
    let to = if span.end_line == span.line {
        (span.end_col.saturating_sub(1) as usize).clamp(from, line.len())
    } else {
        line.len()
    };
    let quote = line.get(from..to).unwrap_or("");
    Diagnostic::error(code, file, span, quote, message).with_item(item)
}

/// A module item a name stands for where no binding shadows it (`Cx::module_name`), with the
/// type of its value where it has one.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum ModuleName {
    /// A constant, of its declared type: read-only data (10.4, R346).
    Const(Type),
    /// A function, of its function type where it is not generic (7.2).
    Fn(Option<Type>),
    /// A sum's variant, of its sum where it has no fields and the sum no type parameters.
    Ctor(Option<Type>),
    /// A `lazy` item, read by calling it (R1325).
    Lazy,
    /// An extern static, read by calling it (12.1).
    Static,
}

impl ModuleName {
    /// The type of the item's value, where it has one.
    fn ty(self) -> Option<Type> {
        match self {
            ModuleName::Const(t) => Some(t),
            ModuleName::Fn(t) | ModuleName::Ctor(t) => t,
            ModuleName::Lazy | ModuleName::Static => None,
        }
    }
}

/// `path` under `module`, unless the item already names its module.
fn qualified(module: &str, path: &str) -> String {
    if path.starts_with(&format!("{module}.")) {
        path.to_owned()
    } else {
        format!("{module}.{path}")
    }
}

fn base(t: &Type) -> Option<&str> {
    match t {
        Type::Named(n) => n.path.last().map(String::as_str),
        _ => None,
    }
}

fn conv_text(c: Conv) -> &'static str {
    match c {
        Conv::Let => "let",
        Conv::Inout => "inout",
        Conv::Sink => "sink",
    }
}

/// Parameter conventions and types, return, failure and capabilities (E271 compares these).
fn signature(f: &FnDef) -> String {
    let params: Vec<String> = f
        .params
        .iter()
        .map(|p| match p {
            Param::Value { conv, ty, .. } => format!("{} {}", conv_text(*conv), type_text(ty)),
            Param::Cap { ty, .. } => format!("cap {}", type_text(&Type::Named(ty.clone()))),
        })
        .collect();
    let fail = f.fail.as_ref().map(type_text).unwrap_or_default();
    format!(
        "({}) -> {} fail {fail}",
        params.join(", "),
        type_text(&f.ret)
    )
}

struct Globals<'m> {
    /// The module itself, for the shared facts that read its items (`yan_core::bindings`).
    ast: &'m Module,
    module: String,
    fns: HashMap<String, &'m FnDef>,
    gens: HashSet<String>,
    records: HashMap<String, &'m Record>,
    /// Sum name to variant names, with the prelude's `Option` and `Result`.
    sums: HashMap<String, Vec<String>>,
    /// Variant name to its sum.
    variant_of: HashMap<String, String>,
    /// Each variant's fields, by sum and variant name.
    variant_fields: HashMap<(String, String), &'m [Field]>,
    sum_defs: HashMap<String, &'m Sum>,
    /// The sums that are C enums (12.3).
    c_enums: HashSet<String>,
    linear: HashSet<String>,
    /// Types whose drop is observable, and what the module's constructors say about patterns.
    obs: own::Observable,
    ctors: own::Ctors,
    /// On platform `freestanding`, which types hold no memory (`heap_use`).
    bare: Option<heap_use::Bare>,
    /// Trait functions, extern functions and lazy statics: callable, but not bodies of the
    /// module. An impl's methods are not here: `methods` holds them (#2770 item 3).
    other_fns: HashSet<String>,
    /// The `lazy` items, by their path in the module (RFC 0139 D3).
    lazies: HashMap<String, &'m Lazy>,
    /// Extern function items, by bare name and by `lib.name` (12.1).
    foreign: HashMap<String, foreign_args::Foreign<'m>>,
    /// Extern statics, by bare name (12.1): module names no binding is (`Cx::module_name`).
    statics: HashSet<String>,
    /// The traits the module declares, by name: its own, a sibling module's it names (R1225),
    /// and a std trait's the elaborator wrote in, marked `@std` (#2770 item 4). The one lookup
    /// for a trait's signatures, whichever module declares it.
    traits: HashMap<String, &'m Trait>,
    /// Which of `traits` declare std traits (`yan_core::trait_call::is_std_declaration`).
    std_traits: HashSet<String>,
    decls: HashMap<String, yan_core::facts::Decl>,
    /// The sharing class of the capabilities the module's `cap` types name (7.1, R342).
    sharing: yan_core::sharing::Sharing,
    /// Records marked `@newtype`: one `value` field over the base type.
    newtypes: HashSet<String>,
    /// Impl methods and trait default bodies, by call-graph key (#2739).
    methods: methods::Methods<'m>,
    /// Which parameters of the module's bodies keep a hidden `@linear` value to one call (R1530).
    keeps: keeps::Keeps,
}

impl<'m> Globals<'m> {
    /// A record's, sum's or newtype's declaration, for the structural facts (6.4).
    fn decl(&self, name: &str) -> Option<yan_core::facts::Decl> {
        self.decls.get(name).cloned()
    }

    /// Whether the module declares a record, sum or newtype by the bare name `name`, which
    /// hides a built-in std type of that name from the module's own type names (17.2).
    fn declares_type(&self, name: &str) -> bool {
        self.decls.contains_key(name)
    }

    /// The base type of newtype `n` at its arguments.
    fn newtype_base(&self, n: &Named) -> Option<Type> {
        let name = n.path.join(".");
        match self.decls.get(&name)?.at(&n.args) {
            yan_core::facts::Body::Newtype(t) => Some(t),
            yan_core::facts::Body::Record(mut fs)
                if fs.len() == 1 && self.newtypes.contains(&name) =>
            {
                Some(fs.remove(0).1)
            }
            _ => None,
        }
    }

    fn new(m: &'m Module) -> Self {
        let mut g = Globals {
            ast: m,
            module: m.path.join("."),
            fns: HashMap::new(),
            gens: HashSet::new(),
            records: HashMap::new(),
            sums: HashMap::new(),
            variant_of: HashMap::new(),
            variant_fields: HashMap::new(),
            sum_defs: HashMap::new(),
            c_enums: HashSet::new(),
            linear: HashSet::new(),
            obs: own::Observable::new(m),
            ctors: own::ctors(&m.items),
            bare: None,
            other_fns: HashSet::new(),
            lazies: HashMap::new(),
            foreign: HashMap::new(),
            statics: HashSet::new(),
            traits: HashMap::new(),
            std_traits: HashSet::new(),
            decls: yan_core::facts::decls(&m.items),
            sharing: yan_core::sharing::Sharing::of(&m.items),
            newtypes: HashSet::new(),
            methods: methods::Methods::new(&m.items),
            keeps: keeps::Keeps::default(),
        };
        for it in yan_core::prelude::items().iter().chain(&m.items) {
            let linear = it.attrs.iter().any(|a| a.name == "linear");
            match &it.kind {
                ItemKind::Fn(f) => {
                    g.fns.insert(f.path.join("."), f);
                }
                ItemKind::Gen(f) => {
                    g.fns.insert(f.path.join("."), f);
                    g.gens.insert(f.path.join("."));
                }
                ItemKind::Record(r) => {
                    let name = r.path.join(".");
                    if linear {
                        g.linear.insert(name.clone());
                    }
                    if it.attrs.iter().any(|a| a.name == "newtype") {
                        g.newtypes.insert(name.clone());
                    }
                    g.records.insert(name, r);
                }
                ItemKind::Sum(s) => {
                    let name = s.path.join(".");
                    if linear {
                        g.linear.insert(name.clone());
                    }
                    g.variant_of
                        .extend(s.variants.iter().map(|v| (v.name.clone(), name.clone())));
                    for v in &s.variants {
                        if let Some(fs) = &v.fields {
                            g.variant_fields
                                .insert((name.clone(), v.name.clone()), fs.as_slice());
                        }
                    }
                    if yan_core::facts::decl(&it.attrs, &it.kind)
                        .is_some_and(|(_, d)| d.c_enum().is_some())
                    {
                        g.c_enums.insert(name.clone());
                    }
                    g.sum_defs.insert(name.clone(), s);
                    g.sums
                        .insert(name, s.variants.iter().map(|v| v.name.clone()).collect());
                }
                ItemKind::Trait(t) => {
                    // A call through a bound names the trait (`Same.same`, #2679); a bare name
                    // is how hand-written Yan Core may still spell one. A std trait's functions
                    // are no functions of the module: `std_bound_call` admits a call of one, and
                    // a handler type that has none is E017 (`generic_bound_calls`).
                    let tr = t.path.join(".");
                    if yan_core::trait_call::is_std_declaration(it) {
                        g.std_traits.insert(tr.clone());
                    } else {
                        g.other_fns.extend(t.sigs.iter().flat_map(|f| {
                            let n = f.path.join(".");
                            [format!("{tr}.{n}"), n]
                        }));
                    }
                    g.traits.insert(tr, t);
                }
                // An impl's methods are `methods`' bodies, by the key a call resolves to (#2770
                // item 3): one record of which methods the module has.
                ItemKind::Extern(x) => {
                    for xi in &x.items {
                        if let XItem::Static { name, .. } = xi {
                            g.statics.insert(name.clone());
                        }
                        let item = match xi {
                            XItem::Fn {
                                name, uses_none, ..
                            } => Some((name, *uses_none)),
                            XItem::Static { name, .. } => Some((name, false)),
                            XItem::Type { .. } => None,
                        };
                        if let Some((name, uses_none)) = item {
                            let cap = yan_core::facts::foreign_capability(&x.lib, uses_none);
                            if let Some(f) = foreign_args::Foreign::of(xi, cap) {
                                g.foreign.insert(name.clone(), f.clone());
                                g.foreign.insert(format!("{}.{name}", x.lib), f);
                            }
                        }
                    }
                }
                // A read `Path()` is a view of the value (`top_level`).
                ItemKind::Lazy(l) => {
                    let p = l.path.join(".");
                    let key = p.strip_prefix(&format!("{}.", g.module)).unwrap_or(&p);
                    g.lazies.insert(key.to_owned(), l);
                    g.other_fns.insert(qualified(&g.module, &p));
                    g.other_fns.insert(
                        p.strip_prefix(&format!("{}.", g.module))
                            .unwrap_or(&p)
                            .to_owned(),
                    );
                }
                _ => {}
            }
        }
        g
    }

    /// Whether `tr` names a std trait the module declares, marked `@std` (R1351).
    fn is_std_trait(&self, tr: &str) -> bool {
        self.std_traits.contains(tr)
    }

    /// Whether `tr` names a std trait the module does not declare: a call through a bound on
    /// it has no signature to be checked against, so it is E200 (R1351, #2782 item 4).
    fn is_undeclared_std_trait(&self, tr: &str) -> bool {
        yan_core::trait_call::std_trait(tr) && !self.traits.contains_key(tr)
    }

    /// Trait `tr` and the traits it reaches through its supertraits (10.2), each once.
    fn with_supers(&self, tr: &str) -> Vec<String> {
        let mut trs = vec![tr.to_owned()];
        let mut i = 0;
        while let Some(tr) = trs.get(i).cloned() {
            i += 1;
            for s in self.traits.get(&tr).into_iter().flat_map(|t| &t.supers) {
                let s = s.path.join(".");
                if !trs.contains(&s) {
                    trs.push(s);
                }
            }
        }
        trs
    }

    fn function(&self, path: &str) -> Option<(&str, &'m FnDef)> {
        let key = path
            .strip_prefix(&format!("{}.", self.module))
            .unwrap_or(path);
        self.fns.get_key_value(key).map(|(k, f)| (k.as_str(), *f))
    }

    /// A body of the module by its call-graph key, with the type parameters of the impl it
    /// belongs to: a function by its path, or a method body by `Type.m` or `Trait.m` (decision
    /// #2747). The one lookup through which facts about a body's type parameters reach its
    /// callers, for functions and methods alike (#2758).
    fn body(&self, key: &str) -> Option<(&str, &'m FnDef, &[TParam])> {
        if let Some((k, f)) = self.function(key) {
            return Some((k, f, &[]));
        }
        let (k, f) = self.methods.defs.get_key_value(key)?;
        Some((k.as_str(), *f, self.methods.outer(k)))
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Param(Conv),
    Cap,
    Let,
    Var,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum How {
    Read,
    Inout,
    Sink,
    Ret,
    Store,
    Move,
    Drop,
}

impl How {
    fn escapes(self) -> bool {
        matches!(self, How::Sink | How::Ret | How::Store)
    }
}

#[derive(Clone)]
struct Binding {
    id: yan_flow::Binding,
    ty: Option<Type>,
    kind: Kind,
    span: Span,
    /// The `par` block and branch that made this binding.
    tag: Option<(usize, usize)>,
    /// Bound by `let` or `var` in this body, not a parameter.
    local: bool,
    /// A parameter of the function or of a closure, which its caller passes; not a join
    /// point's.
    param: bool,
    /// A `comptime` parameter, whose value is known at stage 0 (10.4).
    comptime: bool,
    try_at: Option<Span>,
    /// How many uses of this name were recorded when its value became the `try` result of
    /// `try_at`: a later one inspects it (E311).
    try_uses: usize,
    /// How many uses of this name were recorded before this binding: later ones are its own.
    uses_from: usize,
    /// What the bound closure fails with, when it is fail-transparent (4.6).
    fails: Option<Type>,
    /// Captures that make the bound closure non-escaping: E406, or E306 for a capability (R467).
    bad_captures: Vec<(&'static str, Span)>,
    /// The capabilities the bound closure captures: name and type (R1025).
    cap_captures: Vec<(Name, Type)>,
    /// Capabilities a closure's body passes on, by name and type text (E714).
    body_caps: Vec<(Name, String)>,
    /// The functions of the module a closure's body calls: task roots when it runs in a task.
    body_calls: Vec<String>,
    /// The held E714 initializers written in a closure's body, reported when it runs in a task.
    body_once: Vec<Span>,
    /// The captures that keep the closures this binding may hold from an auto trait, through
    /// inner closures too (6.4, R1041): a closure has the auto traits of what it captures, and
    /// a binding of one is checked as the closure it holds (R1292, `closure_auto`).
    auto_captures: Vec<(carried::Auto, Name)>,
    /// The value type this binding views whole: it holds a `lazy` item's view (`top_level`).
    lazy: Option<Type>,
    /// The places this view lends (`carried::lent_by`): a read through it reads them (#4369),
    /// and what is written through a unique view is written there (RFC 0221).
    lends: Vec<Name>,
}

/// The markers a closure captures (7.1): `nondet` when its body runs a task-dependent operation
/// (R1025), `shield` when it opens a `shield` block, written in its `uses` or not
/// (`yan_core::nondet::runs`).
fn markers(c: &Closure) -> Vec<(Name, Type)> {
    use yan_core::nondet::{Marker, runs};
    let marked = |n: &str| matches!(&c.uses, Some(CapSet::Names(ns)) if ns.iter().any(|u| u == n));
    (Marker::ALL.into_iter())
        .filter(|m| marked(m.name().0) || runs(&c.body, *m))
        .map(|m| {
            let (n, t) = m.name();
            let path = vec![t.to_owned()];
            (
                n.to_owned(),
                Type::Named(Named {
                    path,
                    args: Vec::new(),
                }),
            )
        })
        .collect()
}

type Shadowed = (Name, Option<Binding>, Option<Vec<How>>);

/// The bindings and views in scope where a block starts.
struct Scope {
    env: HashMap<Name, Binding>,
    views: own::Views,
}

/// What a `match` arm's binders shadowed, to restore when the arm ends.
struct ArmScope {
    order_len: usize,
    outer: Vec<Shadowed>,
    /// Binders that view the scrutinee, forgotten when the arm ends.
    viewing: Vec<Name>,
}

struct Cx<'g, 'm> {
    g: &'g Globals<'m>,
    file: &'g str,
    src: &'g str,
    item: String,
    def: &'g FnDef,
    /// The type parameters of the impl `def` is a method of, if any (RFC 0114).
    outer: &'g [TParam],
    is_gen: bool,
    /// The result type `ret` checks against: the function's, or the innermost closure's.
    ret: Type,
    /// The failure a `?` or `fail` passes up into: the function's, or the innermost closure's
    /// ([`yan_core::failing::body_fail`], R1544); a closure without `fail` bound at a function
    /// type without `fail` is fail-transparent (4.6, R1339). `None`: a raise is E310 (R1543).
    fail: Option<Type>,
    env: HashMap<Name, Binding>,
    /// Bindings in order, for the end-of-body checks.
    order: Vec<Name>,
    uses: HashMap<Name, Vec<How>>,
    /// The number of uses of each name at the entry of each enclosing loop, outermost first
    /// (E311 on a `try` result assigned in a loop).
    loop_uses: Vec<HashMap<Name, usize>>,
    /// Names a scope bound and its end took out of scope, with no outer binding to restore: a
    /// read of one is E200 (a `par` whose branches jump out exports nothing, #3148).
    out_of_scope: HashSet<Name>,
    /// Bindings whose block ended, with their own uses, for the end-of-body checks.
    retired: Vec<(Name, Binding, Vec<How>)>,
    flow: flow::Flow,
    reported: HashSet<Name>,
    next_par: usize,
    /// Accesses inside `par` branches to places bound outside them: name, par, branch, written.
    par_uses: Vec<(Name, usize, usize, bool)>,
    /// Each `par` block's span, by its id.
    par_spans: Vec<Span>,
    /// Values that are not Freeze a `par` branch reaches, by name or through a closure it calls:
    /// name, par, branch (E709, R1041).
    par_frozen: Vec<(Name, usize, usize)>,
    /// Uses of a non-Send or non-Sync outer binding in a `par` branch, reported at the end when
    /// no other branch used it (that case is E417 at the second use).
    par_by_type: Vec<(Name, usize, Span, &'static str, String)>,
    with_depth: usize,
    /// Names bound to `std.sched.main_thread()`, and the `par` blocks opened in the scope of a
    /// `with sched` that binds one: their branches all run on the first thread (RFC 0135 D5).
    main_thread: HashSet<Name>,
    main_thread_depth: usize,
    main_thread_pars: HashSet<usize>,
    /// Bindings of an actor's state taken for a message, or of the result that holds it
    /// (`actor_msg`, 6.4).
    actor_taken: HashSet<Name>,
    callees: HashSet<(String, Edge)>,
    /// What it does outside every `with alloc = ...` block (`heap_use`).
    unserved: heap_use::Unserved,
    /// This body's key in the call graph.
    key: String,
    /// `par` branches the walk is in, closure bodies included: a call there runs in a task.
    task_depth: usize,
    /// `unsafe` blocks the walk is in, a closure's body in the block it is written in; the body
    /// of an `unsafe fn` is in none (`unsafe_ops`, R1013).
    unsafe_depth: usize,
    /// Whether the next statement is alone in its `unsafe` block and binds `alloc`: the block is
    /// for the binding, and the body is no part of it (R1612).
    binds_alone: bool,
    /// Functions of the module called in a task: the call graph's task roots (R393).
    task_calls: HashSet<String>,
    /// E714 candidates outside every `par` branch, settled by the call graph.
    once_pending: Vec<once_tasks::Pending>,
    /// The held E714 initializers of the closure body walked last, for its binding.
    closure_once: Vec<Span>,
    /// The kind of edge `call` records: `become` makes it a tail transfer.
    edge: Edge,
    /// The auto traits this body asks of types that name its type parameters, its own or its
    /// impl's: of a value it sends to another task or shares between tasks (#2775 item 2, #4801).
    asked: Vec<(inst::Trait, Type)>,
    /// This body's type parameters, its own or its impl's, through whose bound on a std trait it
    /// calls a function: the parameter, the function and the trait (#2668).
    bound_calls: HashSet<(Name, BoundCall)>,
    /// Calls to generic bodies of the module, functions and resolved methods (#2758): the
    /// callee's key, its type arguments (`Methods::call_targs`) and the call's span.
    generic_calls: Vec<(String, Vec<Option<TArg>>, Span)>,
    /// The values bound as handlers, with the capability each is for (7.3).
    handlers: Vec<(Named, Type, Span)>,
    /// Calls through a bound on a receiver whose type names this body's type parameters, and
    /// coercions of such a value to `dyn`: its instantiations resolve them (#2775 item 1).
    dispatches: Vec<inst::Dispatch>,
    has_invariant: bool,
    /// Each join point's parameter names, so a jump's arguments carry their captures in.
    jps: HashMap<Name, Vec<Name>>,
    /// The `let`s of `par` branch join point bodies whose names the `par` exports
    /// (`bindings::jp_exports`), and their bindings, held from the body's end to the `par`'s.
    jp_exports: HashMap<*const Stmt, Vec<Name>>,
    jp_stash: Vec<(Name, Binding, Option<own::View>)>,
    jp_unhide: Vec<yan_flow::Binding>,
    /// Bindings a join point's body made and its end took out of scope with no outer binding to
    /// restore (`end_jp_body`): a read of one is E200.
    hidden: HashSet<yan_flow::Binding>,
    /// In a closure's body, what its capture list leaves out.
    uncaptured: captures::Uncaptured,
    /// Names bound by projections and `match` patterns, to the owned local part they view.
    views: own::Views,
    /// The locals whose failure the `let` being checked passes into the value it binds (4.6).
    passing: Vec<Name>,
    /// Escaping uses of locals that carry no failure yet: a join point's parameter is given its
    /// value by jumps checked after its body (4.6).
    pending_escapes: Vec<failing_escape::Escape>,
    /// Source and target of each write of a local into another, so a failure a source takes on
    /// later reaches the target (4.6).
    fail_edges: Vec<(Name, Name)>,
    /// Writes of one binding into another, so what a source holds later reaches the target
    /// (`carried`, R1525); and the calls checked against what a binding holds (R1526).
    hold_edges: Vec<carried::HoldEdge>,
    cap_checks: Vec<carried::CapCheck>,
    /// The checks made against what a binding's closures lack (`closure_auto`, R1292).
    auto_checks: Vec<closure_auto::AutoCheck>,
    /// The parameters the `ensures` name, read at each normal return (R1519).
    post_reads: Vec<(yan_flow::Binding, Span)>,
    /// What this body may change and what its clauses call (`changes`, 8.4).
    changes: changes::Body,
    /// The parameter read as owning a `@linear` value while a caller asks whether this body
    /// keeps it to one call (R1530).
    assumed: Option<yan_flow::Binding>,
    /// The type parameter read as `@linear` while a caller asks what this body does with a
    /// value of it (R1535).
    assumed_t: Option<Name>,
    /// The non-copy `inout` parameters of the body being walked, handed back at each of its
    /// exits (RFC 0216 D2).
    handed: Vec<yan_flow::Binding>,
    diags: Vec<Diagnostic>,
}

/// The fields a place goes through before its first index.
fn field_path(p: &Place) -> Vec<Name> {
    p.projs
        .iter()
        .map_while(|pr| match pr {
            Proj::Field(f, _) => Some(f.clone()),
            Proj::Index(_) => None,
        })
        .collect()
}

/// The names `p` binds as a part of a pattern or a `match` arm's (`bindings::Site::Test`): a bare
/// name among `variants` (`own::Ctors::variants`), with fields or without, tests for that variant
/// and binds nothing (R1558).
fn pat_names(p: &Pat, out: &mut Vec<Name>, variants: &HashSet<Name>) {
    match p {
        Pat::Bind(n) if !variants.contains(n) => out.push(n.clone()),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().for_each(|(_, p)| pat_names(p, out, variants)),
        Pat::Tuple(ps) => ps.iter().for_each(|p| pat_names(p, out, variants)),
        Pat::Or(ps) => ps.iter().take(1).for_each(|p| pat_names(p, out, variants)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| pat_names(p, out, variants));
            if let Some(Some(n)) = rest {
                out.push(n.clone());
            }
        }
        _ => {}
    }
}

impl<'g, 'm> Cx<'g, 'm> {
    /// A local of type `t`, when known, is copy (4.2 rule 2).
    fn is_copy(&self, t: Option<&Type>) -> bool {
        t.is_some_and(|t| self.g.ctors.is_copy(t))
    }

    fn new(
        g: &'g Globals<'m>,
        file: &'g str,
        src: &'g str,
        item: String,
        def: &'g FnDef,
        is_gen: bool,
    ) -> Self {
        let mut cx = Cx {
            g,
            file,
            src,
            item,
            def,
            outer: &[],
            is_gen,
            ret: def.ret.clone(),
            fail: def.fail.clone(),
            env: HashMap::new(),
            order: Vec::new(),
            uses: HashMap::new(),
            loop_uses: Vec::new(),
            out_of_scope: HashSet::new(),
            retired: Vec::new(),
            flow: flow::Flow::new(),
            reported: HashSet::new(),
            next_par: 0,
            par_uses: Vec::new(),
            par_spans: Vec::new(),
            par_frozen: Vec::new(),
            par_by_type: Vec::new(),
            with_depth: 0,
            main_thread: HashSet::new(),
            main_thread_depth: 0,
            main_thread_pars: HashSet::new(),
            actor_taken: HashSet::new(),
            callees: HashSet::new(),
            unserved: Default::default(),
            key: def.path.join("."),
            task_depth: 0,
            unsafe_depth: 0,
            binds_alone: false,
            task_calls: HashSet::new(),
            once_pending: Vec::new(),
            closure_once: Vec::new(),
            edge: Edge::Call,
            asked: Vec::new(),
            bound_calls: HashSet::new(),
            generic_calls: Vec::new(),
            handlers: Vec::new(),
            dispatches: Vec::new(),
            has_invariant: false,
            jps: HashMap::new(),
            jp_exports: HashMap::new(),
            jp_stash: Vec::new(),
            jp_unhide: Vec::new(),
            hidden: HashSet::new(),
            uncaptured: captures::Uncaptured::default(),
            views: own::Views::new(),
            passing: Vec::new(),
            pending_escapes: Vec::new(),
            fail_edges: Vec::new(),
            hold_edges: Vec::new(),
            cap_checks: Vec::new(),
            auto_checks: Vec::new(),
            post_reads: Vec::new(),
            changes: Default::default(),
            assumed: None,
            assumed_t: None,
            handed: Vec::new(),
            diags: Vec::new(),
        };
        for p in &def.params {
            cx.bind_param(p, def.name_span);
        }
        cx.given_params();
        cx.handed = cx.handed_params(&def.params);
        cx
    }

    fn bind_param(&mut self, p: &Param, span: Span) {
        let (name, ty, kind) = match p {
            Param::Value { conv, name, ty, .. } => (name, ty.clone(), Kind::Param(*conv)),
            Param::Cap { name, ty } => (name, Type::Named(ty.clone()), Kind::Cap),
        };
        let b = self.bind(name, Some(ty), kind, span, false);
        b.param = true;
        b.comptime = matches!(p, Param::Value { comptime: true, .. });
    }

    /// A join point's parameters own what the jumps pass them.
    fn bind_jp_param(&mut self, p: &Param, span: Span) {
        let (name, ty, kind) = match p {
            Param::Value { conv, name, ty, .. } => (name, ty.clone(), Kind::Param(*conv)),
            Param::Cap { name, ty } => (name, Type::Named(ty.clone()), Kind::Cap),
        };
        self.bind_as(name, Some(ty), kind, span, false, true);
    }

    fn bind(
        &mut self,
        name: &Name,
        ty: Option<Type>,
        kind: Kind,
        span: Span,
        local: bool,
    ) -> &mut Binding {
        self.bind_as(name, ty, kind, span, local, local)
    }

    /// `owns`: a `@linear` value bound here must be consumed before the body exits.
    fn bind_as(
        &mut self,
        name: &Name,
        ty: Option<Type>,
        kind: Kind,
        span: Span,
        local: bool,
        owns: bool,
    ) -> &mut Binding {
        self.order.push(name.clone());
        self.out_of_scope.remove(name);
        let lent = matches!(kind, Kind::Param(Conv::Inout));
        let linear = (owns || lent).then(|| self.linear(ty.as_ref())).flatten();
        let b = Binding {
            id: self.flow.bind(name, span, linear, !lent),
            ty,
            kind,
            span,
            tag: self.flow.par.last().copied(),
            local,
            param: false,
            comptime: false,
            try_at: None,
            try_uses: self.uses.get(name).map_or(0, Vec::len),
            uses_from: self.uses.get(name).map_or(0, Vec::len),
            fails: None,
            bad_captures: Vec::new(),
            cap_captures: Vec::new(),
            body_caps: Vec::new(),
            body_calls: Vec::new(),
            body_once: Vec::new(),
            auto_captures: Vec::new(),
            lazy: None,
            lends: Vec::new(),
        };
        self.env.insert(name.clone(), b);
        self.env.get_mut(name).expect("just inserted")
    }

    fn err(&mut self, code: &str, span: Span, message: String) {
        let d = error(self.file, self.src, &self.item, code, span, message);
        self.diags.push(d);
    }

    fn finish(&mut self) {
        for (n, pid, span, code, message) in mem::take(&mut self.par_by_type) {
            let branches: HashSet<usize> = self
                .par_uses
                .iter()
                .filter(|(m, p, _, _)| *m == n && *p == pid)
                .map(|&(_, _, x, _)| x)
                .collect();
            if branches.len() <= 1 && self.reported.insert(format!("par:{n}")) {
                self.err(code, span, message);
            }
        }
        let order = mem::take(&mut self.order);
        let mut seen = HashSet::new();
        let live: Vec<(Name, Binding, Vec<How>)> = (order.iter())
            .filter(|n| seen.insert(n.as_str()))
            .filter_map(|n| {
                let b = self.env.get(n).cloned()?;
                Some((n.clone(), b, self.uses.get(n).cloned().unwrap_or_default()))
            })
            .collect();
        let retired = mem::take(&mut self.retired);
        let live = live.into_iter().map(|(n, b, u)| (n, b, u, 0));
        let retired = retired.into_iter().map(|(n, b, u)| {
            let before = b.uses_from;
            (n, b, u, before)
        });
        for (n, b, uses, before) in live.chain(retired) {
            let n = &n;
            // `uses` of a retired binding start at its own; `before` counts the earlier ones.
            if let Some(at) = b.try_at
                && before + uses.len() <= b.try_uses
            {
                self.err(
                    "E311",
                    at,
                    yan_diag::message("E311.try_result_never", &[("n", &n.to_string())]),
                );
            }
            // A parameter handed back to the caller lets out what it holds, as a return does
            // (R1433, R1525, R1528); a borrow stored there is E414 in `loans`, not E406.
            let escapes = uses.iter().any(|h| h.escapes());
            let handed = self.handed_back(&b);
            if escapes || handed {
                let bad =
                    (b.bad_captures.into_iter()).filter(|(code, _)| escapes || *code == "E306");
                for (code, at) in bad {
                    // A capture is reported once, however many values that hold its closure
                    // escape (R1525).
                    let key = format!("escape:{code}:{}:{}", at.line, at.col);
                    if !self.reported.insert(key) {
                        continue;
                    }
                    let what = if code == "E306" {
                        &yan_diag::message("check.capability", &[])
                    } else {
                        &yan_diag::message("check.borrow", &[])
                    };
                    // A closure the elaborator named (`_t2`) has no name in the source, and a
                    // value that holds one (R1525) is not one.
                    let named = !n.starts_with('_') && matches!(b.ty, None | Some(Type::Fn(_)));
                    let closure = if !named {
                        yan_diag::message("check.this_closure", &[])
                    } else {
                        yan_diag::message("check.closure_named", &[("n", &n.to_string())])
                    };
                    self.err(
                        code,
                        at,
                        yan_diag::message(
                            "check.escapes_but_captures",
                            &[
                                ("closure", &closure.to_string()),
                                ("what", &what.to_string()),
                            ],
                        ),
                    );
                }
            }
        }
    }

    /// How the source writes the local `n` bound at `bound` (#4134, 18.2): its name, or for an
    /// elaborator temporary (`_t4`), the text it was bound from, a call with its arguments, when
    /// that is one line.
    fn written(&self, n: &Name, bound: Span) -> Option<String> {
        if !loans::is_temporary(n) {
            return Some(n.clone());
        }
        let callee = yan_diag::span_text(self.src, bound)?.trim();
        let line = self.src.lines().nth(bound.line as usize - 1)?;
        let rest = line.get(bound.end_col as usize - 1..)?;
        let args = rest.starts_with('(').then(|| {
            let mut depth = 0;
            let end = rest.char_indices().find_map(|(k, c)| {
                depth += match c {
                    '(' | '[' | '{' => 1,
                    ')' | ']' | '}' => -1,
                    _ => 0,
                };
                (depth == 0).then_some(k + 1)
            });
            end.map_or("", |e| &rest[..e])
        });
        let text = format!("{callee}{}", args.unwrap_or(""));
        (!callee.is_empty()).then_some(text)
    }

    /// How the source writes the part at `path` of the owned local `root` that a statement
    /// moves: the longest view of it a name the source wrote holds, and the fields past that
    /// view (a tuple's `_0` as `[0]`). `None` when no such name views it.
    fn written_part(&self, root: &Name, path: &[Name]) -> Option<String> {
        let (n, v) = (self.views.iter())
            .filter(|(n, v)| {
                !loans::is_temporary(n) && v.root == *root && path.starts_with(&v.path)
            })
            .max_by_key(|(n, v)| (v.path.len(), std::cmp::Reverse((*n).clone())))?;
        let mut out = n.clone();
        for f in &path[v.path.len()..] {
            let index = f.strip_prefix('_');
            match index.filter(|k| !k.is_empty() && k.bytes().all(|c| c.is_ascii_digit())) {
                Some(k) => out.push_str(&format!("[{k}]")),
                None => out.push_str(&format!(".{f}")),
            }
        }
        Some(out)
    }

    fn flow_findings(&mut self) {
        let flow = mem::replace(&mut self.flow, flow::Flow::new());
        for f in flow.finish() {
            match f {
                flow::Finding::UseAfterMove {
                    name,
                    bound,
                    at,
                    moved,
                } => {
                    let message = match self.written(&name, bound) {
                        Some(name) => yan_diag::message("E401.used_after_was", &[("name", &name)]),
                        None => yan_diag::message("E401.value_used_after", &[]),
                    };
                    let d = error(self.file, self.src, &self.item, "E401", at, message);
                    self.diags.push(d.with_label(moved, "moved"));
                }
                flow::Finding::UseAfterPartMove {
                    name,
                    bound,
                    path,
                    part,
                    at,
                    moved,
                } => {
                    let message = match (self.written(&name, bound), part) {
                        // A user's own local and field path, as the source writes them.
                        (Some(written), _) if written == name => yan_diag::message(
                            "E401.used_after_was_2",
                            &[("name", &name), ("path", &path)],
                        ),
                        (Some(name), Some(part)) => yan_diag::message(
                            "E401.used_after_part",
                            &[("name", &name), ("part", &part)],
                        ),
                        (Some(name), None) => {
                            yan_diag::message("E401.used_after_some_part", &[("name", &name)])
                        }
                        (None, _) => yan_diag::message("E401.value_used_after_part", &[]),
                    };
                    let d = error(self.file, self.src, &self.item, "E401", at, message);
                    self.diags.push(d.with_label(moved, "moved"));
                }
                flow::Finding::HandedBack { name, at, moved } => {
                    let message = yan_diag::message("E401.handed_back", &[("name", &name)]);
                    let d = error(self.file, self.src, &self.item, "E401", at, message);
                    self.diags.push(d.with_label(moved, "moved"));
                }
                flow::Finding::NotConsumed { name, at, missing } => {
                    let message = if missing.is_empty() {
                        yan_diag::message("E412.linear_value_never", &[("name", &name.to_string())])
                    } else {
                        let fs: Vec<String> = missing.iter().map(|f| format!("`{f}`")).collect();
                        yan_diag::message(
                            "E412.linear_value_never_2",
                            &[
                                ("name", &name.to_string()),
                                ("fs", &fs.join(", ").to_string()),
                            ],
                        )
                    };
                    self.err("E412", at, message);
                }
                flow::Finding::Overwritten { place, at, parts } => {
                    let message = if parts.is_empty() {
                        yan_diag::message("E412.overwritten", &[("place", &place)])
                    } else {
                        let fs: Vec<String> = parts.iter().map(|f| format!("`{f}`")).collect();
                        let fs = fs.join(", ");
                        yan_diag::message(
                            "E412.overwritten_parts",
                            &[("place", &place), ("fs", &fs)],
                        )
                    };
                    self.err("E412", at, message);
                }
            }
        }
    }

    /// The write at `at` of the place `p`, a binding or a field of one, drops what it holds.
    fn overwrites_linear(&mut self, p: &Place, fields: bool, at: Span) {
        let Some(id) = self.env.get(&p.root).map(|b| b.id).filter(|_| fields) else {
            return;
        };
        let t = self.place_ty(p);
        let closure = p.projs.is_empty() && self.flow.holds_linear(id);
        if let Some(parts) = self.linear(t.as_ref()).or(closure.then(Vec::new)) {
            self.flow.overwrite(id, &field_path(p), parts, at);
        }
    }

    /// For a `@linear` type, its linear fields (empty when it is not a record).
    fn linear(&self, t: Option<&Type>) -> Option<Vec<Name>> {
        t.filter(|t| self.is_linear(t))
            .map(|t| self.linear_fields(Some(t)))
    }

    /// A value that owns a `@linear` one (R816): a closure literal that takes a `@linear` value,
    /// or a `let` closure that owns one, by `sink`, or such a `let` closure moved. A `var` may
    /// have been given a plain closure since, so only a `let` is read here.
    fn holds_linear(&self, rhs: &Rhs) -> bool {
        match rhs {
            Rhs::Closure(c) => {
                (c.captures.iter()).any(|(cv, n, _)| *cv == Conv::Sink && self.owns_linear(n))
            }
            Rhs::Move(p) => p.projs.is_empty() && self.owns_linear(&p.root),
            // `let k = g` moves `g` as `Rhs::Move` does (R1532).
            Rhs::Atom(Atom::Name(n, _)) => self.owns_linear(n),
            _ => false,
        }
    }

    /// `n` is a `@linear` value or a `let` closure that owns one (R816), or the parameter a
    /// caller's question reads as one (R1530).
    fn owns_linear(&self, n: &Name) -> bool {
        self.env.get(n).is_some_and(|b| {
            self.linear(b.ty.as_ref()).is_some()
                || (b.kind == Kind::Let && self.flow.holds_linear(b.id))
                || self.assumed == Some(b.id)
        })
    }

    /// A copy of `n` would copy a `@linear` value: [`Self::carries_linear`], or a value whose
    /// type holds one where a copy reaches, a container's elements among them (R1534).
    fn copies_linear(&self, n: &Name) -> bool {
        self.carries_linear(n)
            || (self.env.get(n))
                .is_some_and(|b| b.ty.as_ref().is_some_and(|t| self.copy_holds_linear(t)))
    }

    /// `n` owns a `@linear` value by its flow fact: [`Self::owns_linear`], or a `var` that has
    /// held a closure owning one. The `var` is read as still holding it, since which closure it
    /// holds at the copy is a flow fact the walk does not have; a `var` given a plain closure
    /// after its linear one was consumed is refused too.
    fn carries_linear(&self, n: &Name) -> bool {
        self.owns_linear(n)
            || self
                .env
                .get(n)
                .is_some_and(|b| b.kind == Kind::Var && self.flow.holds_linear(b.id))
    }

    /// E428 (R1483): a copy of a `@linear` value, of a place whose type is one (a field, a list
    /// item, a tuple part), of a value whose type holds one (R1534), or of a closure that owns
    /// one, would be consumed twice.
    fn linear_copy(&mut self, p: &Place, at: Span) {
        let whole = p.projs.is_empty() && self.copies_linear(&p.root);
        let ty = (self.root_ty(&p.root))
            .and_then(|t| yan_core::lent::place_ty(self.g.ast, &t, &p.projs));
        if whole || ty.as_ref().is_some_and(|t| self.copy_op_holds_linear(t)) {
            let n = p.projs.iter().fold(p.root.to_string(), |n, pr| match pr {
                Proj::Field(f, _) => format!("{n}.{f}"),
                Proj::Index(Atom::Name(i, _)) => format!("{n}[{i}]"),
                Proj::Index(Atom::Lit(..)) => format!("{n}[..]"),
            });
            // A view's copy is a list of copies of what it shows (R1534).
            let key = match ty.and_then(|t| self.g.ctors.owned_copy(&t)) {
                Some(_) => "E428.copy_view",
                None => "E428.copy",
            };
            self.err("E428", at, yan_diag::message(key, &[("n", &n)]));
        }
    }

    /// `n` is an owned, non-copy local: storing it or passing it to a jump moves it, as
    /// `own::consumed` has it. A borrowed parameter or a view already left by `copy` (R769). An
    /// `inout` parameter moves as an owned local does and is handed back (RFC 0216 D1).
    fn owns(&self, n: &Name) -> bool {
        self.env.get(n).is_some_and(|b| {
            !self.is_copy(b.ty.as_ref())
                && matches!(
                    b.kind,
                    Kind::Let | Kind::Var | Kind::Param(Conv::Sink | Conv::Inout)
                )
        })
    }

    /// What a statement consumes, as `own::consumption` has it: an owned local is moved (a later
    /// read is E401), anything else is released. A field moved out of a local is the place's
    /// own business (`Cx::place`).
    fn consume(&mut self, k: &StmtKind, at: Span) {
        self.moved_elements(k, at);
        let consumption = own::consumption(k, &self.views);
        for (root, path) in &consumption.partial {
            if self.inout_part(root, path, at) {
                continue;
            }
            self.check_part(root, path, at);
            if self.owns(root)
                && let Some(id) = self.env.get(root).map(|b| b.id)
            {
                let part = self.written_part(root, path);
                self.flow.read(id, path, at);
                self.flow.move_path(id, path, at, part);
            }
        }
        if own::part_move(k).is_some() {
            return;
        }
        for root in &consumption.whole {
            if consumption.partial.iter().any(|(part, _)| part == root)
                && self.owns(root)
                && let Some(id) = self.env.get(root).map(|b| b.id)
            {
                self.flow.read(id, &[], at);
            }
        }
        for n in own::consumed(k) {
            let Some(id) = self.env.get(n).map(|b| b.id) else {
                continue;
            };
            if self.owns(n) {
                self.flow.moved(id, at);
            } else {
                self.flow.release(id);
            }
        }
        self.reads_after_moves(k);
    }

    /// E413 (4.2 rule 3): `k` moves an element of a list, which the list still owns. The
    /// elaborator reports what the source wrote; this holds for every Yan Core. A field that
    /// leaves an element is a part of the list that is gone: E401 at the next read (R1086).
    fn moved_elements(&mut self, k: &StmtKind, at: Span) {
        let element = |n: &&Name| {
            (self.views.get(*n)).is_some_and(|v| v.elem && v.path.is_empty())
                && !self.is_copy(self.env.get(*n).and_then(|b| b.ty.as_ref()))
        };
        let part = own::part_move(k).is_some_and(|p| {
            own::field_path(p).is_none() && !self.is_copy(self.value_ty(p).as_ref())
        });
        if part || own::consumed(k).iter().any(element) && !self.unpacks_copies(k) {
            self.err(
                "E413",
                at,
                yan_diag::message("E413.element_list_moved", &[]),
            );
        }
        let payload = own::consumption(k, &self.views)
            .partial
            .iter()
            .any(|(r, path)| {
                let root = self.env.get(r).and_then(|b| b.ty.clone());
                root.is_some_and(|t| {
                    self.in_payload(&t, path) && !self.is_copy(self.field_ty(&t, path).as_ref())
                })
            });
        if payload {
            self.err("E413", at, yan_diag::message("E413.payload_moved", &[]));
        }
    }

    /// Whether `path` below `ty` goes through the `value` of an `Option`, a place that no match
    /// has shown to be there: what is left of the option would be neither `Some` nor `None`.
    fn in_payload(&self, ty: &Type, path: &[Name]) -> bool {
        (0..path.len()).any(|k| {
            path[k] == "value"
                && matches!(self.field_ty(ty, &path[..k]), Some(Type::Named(n))
                    if yan_core::lent::payload_ty(&n).is_some())
        })
    }

    /// `k` takes a record of copy fields apart by a pattern: it copies what it binds, and what it
    /// leaves needs no drop.
    fn unpacks_copies(&self, k: &StmtKind) -> bool {
        let StmtKind::Let {
            pat: Pat::Ctor { .. },
            rhs: Rhs::Atom(Atom::Name(n, _)),
            ..
        } = k
        else {
            return false;
        };
        let Some(Type::Named(t)) = self.env.get(n).and_then(|b| b.ty.as_ref()) else {
            return false;
        };
        let fields = self.g.decl(&t.path.join(".")).map(|d| d.at(&t.args));
        !self.g.obs.is_drop(&Type::Named(t.clone()))
            && matches!(fields, Some(yan_core::facts::Body::Record(fs))
                if fs.iter().all(|(_, t)| self.g.ctors.is_copy(t)))
    }

    /// 4.2 partial moves: a field leaves a local whose own type has a custom `Drop` or is an
    /// extern handle. Fields leave a `@linear` record freely.
    fn check_part(&mut self, root: &Name, path: &[Name], at: Span) {
        let Some(ty) = self.env.get(root).and_then(|b| b.ty.clone()) else {
            return;
        };
        if path.is_empty() || !self.g.obs.is_drop(&ty) {
            return;
        }
        // A `@linear` record is consumed by taking its fields out (5.4), and what is left of it
        // is dropped field by field: only a custom `Drop` would run on a partial value.
        if self.is_linear(&ty) && !self.g.obs.is_custom_drop(&ty) {
            return;
        }
        let field = self.field_ty(&ty, path);
        let hint = if field.as_ref().is_some_and(|t| self.g.ctors.is_copy(t)) {
            ""
        } else {
            &yan_diag::message("E413.use_copy", &[])
        };
        self.err(
            "E413",
            at,
            yan_diag::message(
                "E413.moved_out_custom",
                &[
                    ("root", &root.to_string()),
                    ("path", &path.join(".").to_string()),
                    ("hint", hint),
                ],
            ),
        );
    }

    /// The known type of the value at `p`, through its field and index projections, without
    /// the E203 that [`Self::place_ty`] reports.
    fn value_ty(&self, p: &Place) -> Option<Type> {
        let mut t = self.root_ty(&p.root)?;
        let mut path = Vec::new();
        for proj in &p.projs {
            match proj {
                Proj::Field(f, _) => path.push(f.clone()),
                Proj::Index(_) => t = elem_ty(&self.field_ty(&t, &mem::take(&mut path))?)?,
            }
        }
        self.field_ty(&t, &path)
    }

    /// The type at `path` below `ty`, through records and the variants of sums, each field's at
    /// the type arguments its record or sum has there.
    fn field_ty(&self, ty: &Type, path: &[Name]) -> Option<Type> {
        let mut t = ty.clone();
        let mut path = path.iter().peekable();
        while let Some(f) = path.next() {
            let Type::Named(n) = &t else { return None };
            if f == "value"
                && let Some(v) = yan_core::lent::payload_ty(n)
            {
                t = v.clone();
                continue;
            }
            let key = n.path.join(".");
            if let Some(r) = self.g.records.get(&key) {
                let fd = r.fields.iter().find(|fd| fd.name == *f)?;
                t = subst::apply(&fd.ty, &r.tparams, &n.args);
            } else if self.g.sums.contains_key(&key) {
                let g = path.next()?;
                let ps = (self.g.sum_defs.get(&key)).map_or(&[][..], |d| &d.tparams);
                let fs = self.g.variant_fields.get(&(key, f.clone()))?;
                let fd = fs.iter().find(|fd| fd.name == *g)?;
                t = subst::apply(&fd.ty, ps, &n.args);
            } else {
                return None;
            }
        }
        Some(t)
    }

    /// Whether `n` names a binding whose scope ended (E200).
    fn unbound(&self, n: &Name) -> bool {
        match self.env.get(n) {
            Some(b) => self.hidden.contains(&b.id),
            None => self.out_of_scope.contains(n),
        }
    }

    /// The module item `n` names where no binding in scope shadows it (3.5): the one lookup for
    /// a place root or a value that is no binding. None of them is a `var` binding or an `inout`
    /// parameter, so none is assigned or lent `inout` (E403, 4.1).
    pub(crate) fn module_name(&self, n: &Name) -> Option<ModuleName> {
        if self.env.contains_key(n) {
            return None;
        }
        if let Some(t) = yan_core::lent::const_ty(self.g.ast, n) {
            return Some(ModuleName::Const(t));
        }
        if let Some((_, f)) = self.g.function(n) {
            return Some(ModuleName::Fn(fn_fits::fn_value_ty(f)));
        }
        if let Some(sum) = self.g.variant_of.get(n.as_str()) {
            let key = (sum.clone(), n.clone());
            let unit = !self.g.variant_fields.contains_key(&key);
            let plain = (self.g.sum_defs.get(sum)).is_some_and(|d| d.tparams.is_empty());
            let ty = (unit && plain).then(|| {
                let path = sum.split('.').map(Into::into).collect();
                Type::Named(Named {
                    path,
                    args: Vec::new(),
                })
            });
            return Some(ModuleName::Ctor(ty));
        }
        if self.g.lazy(n).is_some() {
            return Some(ModuleName::Lazy);
        }
        (self.g.statics.contains(n.as_str())).then_some(ModuleName::Static)
    }

    /// The type of the value or place root `n`: its binding's, or the module item's it names.
    pub(crate) fn root_ty(&self, n: &Name) -> Option<Type> {
        match self.env.get(n) {
            Some(b) => b.ty.clone(),
            None => self.module_name(n)?.ty(),
        }
    }

    /// Whether `n` names nothing a place is rooted at: no binding, in scope or ended, and no
    /// module item (E200). `_` is the place that discards what is assigned to it.
    pub(crate) fn names_nothing(&self, n: &Name) -> bool {
        n != "_"
            && !self.env.contains_key(n)
            && !self.out_of_scope.contains(n)
            && self.module_name(n).is_none()
    }

    /// Whether an `inout` argument `n` lends a place that is not mutable (E403, 4.1): a `let`
    /// binding or parameter, or a module item.
    pub(crate) fn lends_immutable(&self, n: &Name) -> bool {
        let kind = self.env.get(n).map(|b| b.kind);
        matches!(kind, Some(Kind::Let | Kind::Param(Conv::Let))) || self.module_name(n).is_some()
    }

    fn use_name(&mut self, n: &Name, span: Span, how: How) {
        self.use_path(n, &[], span, how);
    }

    /// A use of `n`, or of its field `path`.
    fn use_path(&mut self, n: &Name, path: &[Name], span: Span, how: How) {
        // A `drop` of optimized Yan Core ends a value's life, not its name's scope: a `par`
        // branch's join point body owns what it binds to the end of the enclosing block
        // (`bindings::branch_jps`), whatever `jp_exports` makes visible there.
        if how != How::Drop && self.unbound(n) {
            self.cannot_find(n, span);
            return;
        }
        if how != How::Drop && self.left_out(n, span) {
            return;
        }
        match self.env.get(n).map(|b| b.id) {
            Some(id) => {
                self.flow.read(id, path, span);
                self.outer_used(n, how == How::Inout);
            }
            None => {
                if let Some((_, f)) = self.g.function(n) {
                    self.made_of(&f.path.join("."));
                }
                self.unsafe_value(n, path, span);
                if !matches!(how, How::Drop | How::Inout) {
                    self.unnamed_value(n, path, span);
                }
            }
        }
        if let Some(b) = self.env.get(n)
            && let Some((pid, branch)) = b.tag
            && self.flow.par.iter().any(|&(p, x)| p == pid && x != branch)
        {
            let d = error(
                self.file,
                self.src,
                &self.item,
                "E705",
                span,
                yan_diag::message("E705.bound_another_branch", &[("n", &n.to_string())]),
            );
            self.diags.push(d.with_label(b.span, "bound"));
        }
        self.par_conflict(n, span, how);
        if how.escapes() {
            self.failing_escape(n, span, Some(how));
        }
        self.uses.entry(n.clone()).or_default().push(how);
    }

    /// E705: one `par` branch writes a place that another branch reads or writes. An operation of
    /// an exclusive capability, or a call that passes it, is an `inout` access of it, so another
    /// branch's use is E402 (4.3, R342).
    fn par_conflict(&mut self, n: &Name, span: Span, how: How) {
        let Some(b) = self.env.get(n) else {
            return;
        };
        let inner = b.tag;
        let ty = b.ty.clone();
        let g = self.g;
        let exclusive = self.exclusive_cap(n);
        let how = if exclusive { How::Inout } else { how };
        let write = how == How::Inout;
        let traits = |relax: bool| {
            // Under `main_thread` a thread-affine capability is Send and Sync (RFC 0135 D5).
            let d = |n: &str| {
                g.decl(n).map(|mut d| {
                    if relax
                        && let yan_core::facts::Body::Capability { thread_affine } = &mut d.body
                    {
                        *thread_affine = false;
                    }
                    d
                })
            };
            let t = b.ty.as_ref().map(|t| auto_traits(&d, t));
            (t.is_some_and(|t| !t.sync), t.is_none_or(|t| t.send))
        };
        let (strict, relaxed) = (traits(false), traits(true));
        let d = |n: &str| g.decl(n);
        let own = b.ty.as_ref().is_some_and(|t| holds_mutex(&d, t));
        let frozen: Vec<Name> = own.then(|| n.clone()).into_iter().collect();
        for &(pid, branch) in &self.flow.par.clone() {
            if inner.is_some_and(|(p, _)| p == pid) {
                continue;
            }
            let (unsync, send) = if self.main_thread_pars.contains(&pid) {
                relaxed
            } else {
                strict
            };
            // A handle declared outside the `par` may share its allocation with another name (a
            // clone), so a branch needs the trait by type, not by the names it sees (6.4).
            let by_type = match how {
                How::Read if unsync => Some(("E417", "Sync", "borrows")),
                How::Inout | How::Sink if !send => Some(("E415", "Send", "takes")),
                _ => None,
            };
            if let Some((code, tr, verb)) = by_type {
                self.par_by_type.push((
                    n.clone(),
                    pid,
                    span,
                    code,
                    yan_diag::message(
                        "check.branch_par",
                        &[("n", &n.to_string()), ("tr", tr), ("verb", verb)],
                    ),
                ));
            }
            let clash = self
                .par_uses
                .iter()
                .any(|(m, p, x, w)| m == n && *p == pid && *x != branch && (*w || write));
            let other =
                (self.par_uses.iter()).any(|(m, p, x, _)| m == n && *p == pid && *x != branch);
            let shared = unsync && other;
            if shared && !clash && self.reported.insert(format!("par:{n}")) {
                self.err(
                    "E417",
                    span,
                    yan_diag::message("E417.sync_another_branch", &[("n", &n.to_string())]),
                );
            }
            if clash && self.reported.insert(format!("par:{n}")) {
                let (code, key) = if exclusive {
                    ("E402", "E402.exclusive_capability")
                } else {
                    ("E705", "E705.written_one_branch")
                };
                self.err(code, span, yan_diag::message(key, &[("n", &n.to_string())]));
            }
            self.par_uses.push((n.clone(), pid, branch, write));
            self.par_shares(&frozen, pid, branch);
            // What the closures it may hold lack, now and once it gains more (R1292).
            let need = closure_auto::Need::Branch {
                name: n.clone(),
                pid,
                branch,
                how,
                shared: other && !clash,
            };
            self.auto_check(n, span, need);
            if let Some(t) = &ty {
                match how {
                    How::Read => self.asks(inst::Trait::Sync, t),
                    How::Inout | How::Sink => self.asks(inst::Trait::Send, t),
                    _ => {}
                }
                if other && how == How::Read && !self.has_nondet() {
                    self.asks(inst::Trait::Freeze, t);
                }
            }
        }
    }

    /// E709 (R1041): a value that is not Freeze reached from two branches of one `par`, by name or
    /// through a closure a branch calls, without `uses nondet` (6.4).
    fn par_shares(&mut self, frozen: &[Name], pid: usize, branch: usize) {
        if self.env.get("nondet").is_some_and(|b| b.kind == Kind::Cap) {
            return;
        }
        for f in frozen {
            let shared =
                (self.par_frozen.iter()).any(|(m, p, x)| m == f && *p == pid && *x != branch);
            if shared && self.reported.insert(format!("freeze:{pid}:{f}")) {
                let at = self.par_spans[pid];
                self.err(
                    "E709",
                    at,
                    yan_diag::message("E709.freeze_shared_between", &[("n", &f.to_string())]),
                );
            }
            self.par_frozen.push((f.clone(), pid, branch));
        }
    }

    fn atom(&mut self, a: &Atom, how: How) -> Option<String> {
        match a {
            Atom::Name(n, sp) => {
                if matches!(how, How::Ret | How::Store)
                    && self.env.get(n).is_some_and(|b| b.kind == Kind::Cap)
                {
                    self.err(
                        "E306",
                        *sp,
                        yan_diag::message(
                            "E306.capability_returned_stored",
                            &[("n", &n.to_string())],
                        ),
                    );
                }
                self.use_name(n, *sp, how);
                self.root_ty(n).as_ref().map(value_text)
            }
            Atom::Lit(l, _) => Some(self.lit_text(l).into()),
        }
    }

    /// Each block is a branch from here; they join after, with the fall-through edge when
    /// `fallthrough`.
    fn branches<'b>(&mut self, blocks: impl IntoIterator<Item = &'b Block>, fallthrough: bool) {
        self.arms(
            blocks.into_iter().map(|b| (None, b)),
            None,
            None,
            (&carried::Held::default(), &[]),
            fallthrough,
        );
    }

    /// Like [`Cx::branches`], binding each arm's pattern for that arm alone.
    fn arms<'b>(
        &mut self,
        arms: impl IntoIterator<Item = (Option<(&'b Pat, Span)>, &'b Block)>,
        scrutinee: Option<&Type>,
        view: Option<&own::View>,
        scrutinee_holds: (&carried::Held, &[(Name, Span)]),
        fallthrough: bool,
    ) {
        let from = self.flow.cur;
        let join = self.flow.node();
        for (pat, b) in arms {
            self.flow.cur = self.flow.branch(from);
            let outer = self.enter_scope();
            let scope =
                pat.map(|(p, span)| self.enter_arm(p, scrutinee, view, scrutinee_holds, span));
            self.block(b);
            if let Some(scope) = scope {
                self.leave_arm(scope);
            }
            self.leave_scope(outer);
            self.flow.edge(self.flow.cur, join);
        }
        if fallthrough {
            self.flow.edge(from, join);
        }
        self.flow.cur = join;
    }

    fn enter_arm(
        &mut self,
        p: &Pat,
        scrutinee: Option<&Type>,
        view: Option<&own::View>,
        (held, from): (&carried::Held, &[(Name, Span)]),
        span: Span,
    ) -> ArmScope {
        let mut names = Vec::new();
        pat_names(p, &mut names, self.g.ctors.variants());
        let scope = ArmScope {
            order_len: self.order.len(),
            outer: names
                .iter()
                .map(|n| (n.clone(), self.env.get(n).cloned(), self.uses.remove(n)))
                .collect(),
            viewing: Vec::new(),
        };
        let mut scope = scope;
        for (n, v) in view
            .map(|v| own::pat_views(p, &self.g.ctors, scrutinee, v))
            .unwrap_or_default()
        {
            scope.viewing.push(n.clone());
            self.views.insert(n, v);
        }
        self.bind_pat_typed(p, scrutinee, Site::Test, span);
        self.pattern_holds(p, scrutinee, held, from);
        self.arm_consumes(p, scrutinee, view);
        scope
    }

    fn leave_arm(&mut self, scope: ArmScope) {
        self.order.truncate(scope.order_len);
        for n in &scope.viewing {
            self.views.remove(n);
        }
        for (n, env, uses) in scope.outer {
            if let Some(b) = self.env.get(&n).cloned() {
                // The binder keeps its own uses for the end-of-body checks, as a block's
                // bindings do: one that holds a part of the scrutinee may let it out (R1550).
                let own = (self.uses.remove(&n).unwrap_or_default().into_iter())
                    .skip(b.uses_from)
                    .collect();
                self.retired.push((n.clone(), b, own));
                if let Some(u) = &uses {
                    self.uses
                        .entry(n.clone())
                        .or_default()
                        .extend(u.iter().copied());
                }
            }
            match env {
                Some(b) => {
                    self.env.insert(n, b);
                }
                None => {
                    self.env.remove(&n);
                }
            }
        }
    }

    /// What is in scope where a block starts, to restore where it ends.
    fn enter_scope(&self) -> Scope {
        Scope {
            env: self.env.clone(),
            views: self.views.clone(),
        }
    }

    /// End a block: what it bound goes out of scope and an outer binding of the same name is in
    /// scope again, as in the model (`stmtOk`, #3158). Its bindings keep their own uses for the
    /// end-of-body checks.
    fn leave_scope(&mut self, mut outer: Scope) {
        let inner: Vec<Name> = (self.env.iter())
            .filter(|(n, b)| outer.env.get(*n).is_none_or(|o| o.id != b.id))
            .map(|(n, _)| n.clone())
            .collect();
        for n in inner {
            let b = self.env.remove(&n).expect("in scope");
            let uses = match self.uses.get_mut(&n) {
                Some(u) if u.len() > b.uses_from => u.split_off(b.uses_from),
                _ => Vec::new(),
            };
            self.retired.push((n.clone(), b, uses));
            match outer.views.remove(&n) {
                Some(v) => {
                    self.views.insert(n.clone(), v);
                }
                None => {
                    self.views.remove(&n);
                }
            }
            match outer.env.remove(&n) {
                Some(b) => {
                    self.env.insert(n, b);
                }
                None => {
                    self.out_of_scope.insert(n);
                }
            }
        }
    }

    /// Ends a join point's body: what it and its parameters bind goes out of scope (E200 on a
    /// read), and an outer binding of the same name is in scope again. A binding with no outer
    /// one stays in `env`, hidden: the jumps checked after the body still give its parameters
    /// their values and failures (4.6). What a `par` exports from the body
    /// (`bindings::jp_exports`) is in scope again where the `par` ends.
    fn end_jp_body(&mut self, body: &Block, outer: Scope) {
        let exported: HashSet<Name> = (body.stmts.iter())
            .filter_map(|s| self.jp_exports.get(&std::ptr::from_ref(s)))
            .flatten()
            .cloned()
            .collect();
        let inner: Vec<Name> = (self.env.iter())
            .filter(|(n, b)| outer.env.get(*n).is_none_or(|o| o.id != b.id))
            .map(|(n, _)| n.clone())
            .collect();
        for n in inner {
            // A hidden outer binding is no binding: it stays hidden.
            let Some(o) = (outer.env.get(&n)).filter(|o| !self.hidden.contains(&o.id)) else {
                let id = self.env[&n].id;
                self.hidden.insert(id);
                if exported.contains(&n) {
                    self.jp_unhide.push(id);
                }
                continue;
            };
            let b = self.env.insert(n.clone(), o.clone()).expect("in scope");
            let view = match outer.views.get(&n) {
                Some(v) => self.views.insert(n.clone(), v.clone()),
                None => self.views.remove(&n),
            };
            if exported.contains(&n) {
                self.jp_stash.push((n, b, view));
                continue;
            }
            let uses = match self.uses.get_mut(&n) {
                Some(u) if u.len() > b.uses_from => u.split_off(b.uses_from),
                _ => Vec::new(),
            };
            self.retired.push((n, b, uses));
        }
    }

    /// A block nested in another: what it binds ends with it (#3158).
    fn scoped_block(&mut self, b: &Block) {
        let outer = self.enter_scope();
        self.block(b);
        self.leave_scope(outer);
    }

    /// A join point's body is entered only by its jumps and falls through to the statement
    /// after the one of the block that jumped to it (R764).
    fn block<'b>(&mut self, b: &'b Block) {
        let jps: Vec<(&Name, Option<yan_flow::Node>)> = b
            .stmts
            .iter()
            .filter_map(|s| match &s.kind {
                StmtKind::Jp { name, .. } => Some((name, self.flow.declare_jp(name))),
                _ => None,
            })
            .collect();
        let declared: Vec<&str> = jps.iter().map(|(n, _)| n.as_str()).collect();
        let targets = |s: &'b Stmt| {
            let mut ts = yan_core::bindings::jump_targets(s);
            ts.retain(|k| declared.contains(k));
            ts
        };
        let mut falls = flow::Falls::default();
        for s in &b.stmts {
            if let StmtKind::Jp { name, params, body } = &s.kind {
                let names = params
                    .iter()
                    .map(|p| match p {
                        Param::Value { name, .. } | Param::Cap { name, .. } => name.clone(),
                    })
                    .collect();
                self.jps.insert(name.clone(), names);
                let resume = self.flow.cur;
                self.flow.cur = self.flow.jp(name).expect("declared");
                // The body is a block: what it binds ends with it, so it is out of scope before
                // the jump and after it, save what a `par` branch exports (#3406).
                let outer = self.enter_scope();
                for p in params {
                    self.bind_jp_param(p, s.span);
                }
                self.block(body);
                self.end_jp_body(body, outer);
                falls.body(name, self.flow.cur, &targets(s));
                self.flow.cur = resume;
            } else {
                self.stmt(s);
                self.flow.after_jumps(&mut falls, &targets(s));
            }
        }
        self.flow.link_falls(falls);
        for (name, prev) in jps {
            self.flow.restore_jp(name, prev);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let {
                mutable,
                pat,
                pat_span,
                ty,
                rhs,
                rhs_span,
            } => {
                if let (Pat::Bind(n), Rhs::Call(c)) = (pat, rhs)
                    && c.args.is_empty()
                    && c.path.join(".") == "std.sched.main_thread"
                {
                    self.main_thread.insert(n.clone());
                }
                if let Pat::Bind(n) = pat {
                    self.actor_take(n, rhs);
                }
                let held = self.holds(rhs, Some(ty), *rhs_span);
                let body_caps = match rhs {
                    Rhs::Closure(c) => self.body_caps(c),
                    _ => Vec::new(),
                };
                let body_calls = self.body_calls(rhs);
                let lazy = self.lazy_view_of(rhs);
                let lends = self.lent_by(ty, rhs);
                let alias_once = self.once_of(rhs);
                let widened = match rhs {
                    Rhs::Widen { place, .. } => Some(self.place_ty(place)),
                    _ => None,
                };
                // A failing closure carried in an `Option` (`key=`), or held by the iterator a
                // call returns, passes its failure into this local (R1173, R1335).
                let fail_sources = Self::failing_sources(ty, rhs);
                let holds_linear = self.holds_linear(rhs);
                self.passing.clone_from(&fail_sources);
                let got = self.rhs(rhs, Some(ty), *rhs_span);
                self.passing.clear();
                self.rhs_compatible(rhs, ty, got, *rhs_span);
                // A `let` or `var` pattern is of the declared type, as a `match` pattern is of
                // its scrutinee's (RFC 0231 D1, R1558).
                self.pats_fit(std::iter::once(pat), Some(ty), *pat_span);
                // and covers every value of it, as a one-case `match` would (RFC 0232 D1).
                self.let_covers(pat, ty, *mutable, *pat_span);
                if !matches!(rhs, Rhs::Atom(_) | Rhs::Proj(_)) {
                    self.note_drop(ty, *rhs_span);
                }
                if let Rhs::Dyn { place, .. } = rhs {
                    self.dyn_target(ty, *rhs_span);
                    if let (Type::Dyn(to), Some(from)) = (ty, self.place_ty(place)) {
                        self.coerces(&from, to, *rhs_span);
                    }
                }
                if let Some(Some(src)) = widened {
                    self.widen_target(&src, ty, *rhs_span);
                }
                self.consume(&s.kind, s.span);
                match (rhs, pat) {
                    (Rhs::Proj(p), Pat::Bind(n)) if !self.g.ctors.is_copy(ty) => {
                        let v = own::proj_view(&self.views, p);
                        self.views.insert(n.clone(), v);
                    }
                    (_, Pat::Bind(n)) => drop(self.views.remove(n)),
                    _ => {}
                }
                let kind = if *mutable { Kind::Var } else { Kind::Let };
                if let Pat::Bind(n) = pat {
                    let fails = self.failing_of(ty, rhs);
                    let b = self.bind(n, Some(ty.clone()), kind, *pat_span, true);
                    if holds_linear {
                        let id = b.id;
                        self.flow.define_closure(id, true);
                    }
                    let b = self.env.get_mut(n).expect("just bound");
                    b.try_at = matches!(rhs, Rhs::Try(_)).then_some(*rhs_span);
                    b.fails = fails;
                    b.body_caps = body_caps;
                    b.body_calls = body_calls;
                    b.lazy = lazy;
                    b.lends = lends.clone();
                    b.body_once = match rhs {
                        Rhs::Closure(_) => mem::take(&mut self.closure_once),
                        _ => alias_once,
                    };
                    self.gain(n, held);
                    self.bound_uses_none(n, ty, *rhs_span);
                    self.lend_held(n, &lends);
                    let fail_edges = fail_sources.into_iter().map(|f| (f, n.clone()));
                    self.fail_edges.extend(fail_edges);
                    self.failing_write_held(n, false, Some(ty), rhs);
                } else {
                    if holds_linear && matches!(pat, Pat::Wild) {
                        let msg = yan_diag::message("E412.linear_value_never", &[("name", "_")]);
                        self.err("E412", *pat_span, msg);
                    }
                    self.bind_pat_typed(pat, Some(ty), Site::Let, *pat_span);
                    let from = self.written_from(rhs);
                    self.pattern_holds(pat, Some(ty), &held, &from);
                }
            }
            StmtKind::Assign {
                place,
                moved,
                rhs,
                rhs_span,
            } => {
                if !moved.is_empty() {
                    let msg = yan_diag::message("I001.except_appears_optimized", &[]);
                    self.err("I001", s.span, msg);
                }
                if self.unbound(&place.root) || self.names_nothing(&place.root) {
                    self.cannot_find(&place.root, place.root_span);
                }
                self.left_out(&place.root, place.root_span);
                self.outer_used(&place.root, true);
                let ty = (self.root_ty(&place.root))
                    .and_then(|t| yan_core::lent::place_ty(self.g.ast, &t, &place.projs));
                // A closure copied or written into another binding (an `if` or `match` result,
                // a field or element) escapes through it, so what it captures travels with it.
                let held = self.holds(rhs, ty.as_ref(), *rhs_span);
                self.hold(&place.root, held);
                if place.projs.is_empty() {
                    self.relend(&place.root, rhs, *rhs_span);
                }
                let holds_linear = self.holds_linear(rhs);
                // So does a failure carried outside the type (4.6); one written into a field
                // is stored.
                if let Rhs::Atom(Atom::Name(n, sp)) = rhs {
                    self.failing_assign(&place.root, !place.projs.is_empty(), n, *sp);
                }
                self.failing_assign_rhs(place, ty.as_ref(), rhs, *rhs_span);
                let got = self.rhs(rhs, ty.as_ref(), *rhs_span);
                if !place.projs.is_empty() {
                    self.note_view_write(&place.root);
                }
                // An element of a `MutView` is written through the view, not the binding (4.5).
                let through_view = matches!(place.projs.first(), Some(Proj::Index(_)))
                    && self.env.get(&place.root).is_some_and(|b| {
                        matches!(&b.ty, Some(Type::Named(n)) if n.path.len() == 1 && n.path[0] == "MutView")
                    });
                // A module item is no binding (3.5), whole and in every part: a constant is
                // read-only data (10.4, R346).
                let kind = self.env.get(&place.root).map(|b| b.kind);
                if (matches!(
                    kind,
                    Some(Kind::Let | Kind::Cap | Kind::Param(Conv::Let | Conv::Sink))
                ) || self.module_name(&place.root).is_some())
                    && !through_view
                {
                    self.err(
                        "E403",
                        s.span,
                        yan_diag::message("E403.mutable", &[("root", &place.root.to_string())]),
                    );
                }
                // A field written whole need not hold a value (RFC 0119); one written into must.
                let id = self.env.get(&place.root).map(|b| b.id);
                let id = id.filter(|_| !place.projs.is_empty());
                let whole = place.projs.iter().all(|p| matches!(p, Proj::Field(..)));
                match id {
                    Some(id) if whole => {
                        self.flow.write(id, &field_path(place), place.root_span);
                    }
                    Some(id) => self.flow.read(id, &field_path(place), place.root_span),
                    None => {}
                }
                for (k, p) in place.projs.iter().enumerate() {
                    if let Proj::Index(a) = p {
                        let got = self.atom(a, How::Read);
                        self.index_is_int(place, k, got);
                    }
                }
                if let Some(t) = self.place_ty(place) {
                    self.rhs_compatible(rhs, &t, got, *rhs_span);
                }
                // E311 (8.1): a `try` result assigned to a variable must be inspected too.
                // A read anywhere in an enclosing loop may come after it by the back edge, so
                // inside a loop the uses since the outermost loop's entry count.
                if place.projs.is_empty()
                    && let Rhs::Try(_) = rhs
                {
                    let now = self.uses.get(&place.root).map_or(0, Vec::len);
                    let entry =
                        (self.loop_uses.first()).map(|m| m.get(&place.root).copied().unwrap_or(0));
                    if let Some(b) = self.env.get_mut(&place.root) {
                        b.try_at = Some(*rhs_span);
                        b.try_uses = entry.map_or(now, |e| e.max(b.uses_from));
                    }
                }
                // What the right side consumes leaves before the write: `x = f(x)` fills `x` again.
                self.consume(&s.kind, s.span);
                self.overwrites_linear(place, whole, s.span);
                if place.projs.is_empty()
                    && let Some(b) = self.env.get(&place.root)
                {
                    let id = b.id;
                    if matches!(b.ty, Some(Type::Fn(..))) {
                        self.flow.define_closure(id, holds_linear);
                    } else {
                        self.flow.redefine(id);
                    }
                }
                if let Some(id) = id.filter(|_| whole) {
                    self.flow.fill(id, &field_path(place));
                }
            }
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                let got = self.atom(cond, How::Read);
                self.cond_is_bool(cond, got);
                self.if_arms(cond, then, els.as_ref());
            }
            StmtKind::Match { scrutinee, arms } => {
                self.atom(scrutinee, How::Read);
                let t = match scrutinee {
                    Atom::Name(n, _) => self.env.get(n).and_then(|b| b.ty.clone()),
                    Atom::Lit(..) => None,
                };
                self.pats_fit(arms.iter().map(|(p, _)| p), t.as_ref(), s.span);
                // A literal scrutinee is a value of the type it has where nothing else gives it
                // one, `3` an `i64`, and its match is checked for coverage at that type, not at
                // its value (RFC 0233 D1).
                let lit = match scrutinee {
                    Atom::Lit(l, _) => Some(Type::Named(Named {
                        path: vec![l.type_text().to_owned()],
                        args: Vec::new(),
                    })),
                    Atom::Name(..) => None,
                };
                self.exhaustive(t.as_ref().or(lit.as_ref()), arms, s.span);
                let view = match scrutinee {
                    Atom::Name(n, _) if self.owns(n) || self.views.contains_key(n) => {
                        Some(own::scrutinee_view(&self.views, n))
                    }
                    _ => None,
                };
                self.actor_arms(scrutinee, arms.iter().map(|(p, _)| p));
                // Each arm's binders are parts of the scrutinee (R1550).
                let held = self.holds(&Rhs::Atom(scrutinee.clone()), None, scrutinee.span());
                let from = self.written_from(&Rhs::Atom(scrutinee.clone()));
                self.arms(
                    arms.iter().map(|(p, b)| (Some((p, s.span)), b)),
                    t.as_ref(),
                    view.as_ref(),
                    (&held, &from),
                    false,
                );
            }
            StmtKind::Loop {
                label,
                invariants,
                decreases,
                body,
            } => {
                self.has_invariant |= !invariants.is_empty();
                let marks = self
                    .uses
                    .iter()
                    .map(|(n, u)| (n.clone(), u.len()))
                    .collect();
                self.loop_uses.push(marks);
                self.flow.enter_loop(label);
                let clauses = (invariants.iter().map(|e| (e, clause_ty::Want::Bool)))
                    .chain(decreases.iter().map(|e| (e, clause_ty::Want::Any)));
                for (e, want) in clauses {
                    self.clause_reads(e);
                    self.clause_changes(e);
                    self.clause_value(e, want);
                }
                self.scoped_block(body);
                self.flow.leave_loop();
                self.loop_uses.pop();
            }
            StmtKind::Break { label, value } => {
                if let Some(v) = value {
                    if let Atom::Name(n, sp) = v {
                        self.linear_escape(n, *sp);
                    }
                    self.atom(v, How::Read);
                    self.atom_taken_out(v, None);
                }
                self.consume(&s.kind, s.span);
                let to = self.flow.loop_target(label, false);
                self.flow.jump(to);
            }
            StmtKind::Continue { label } => {
                let to = self.flow.loop_target(label, true);
                self.flow.jump(to);
            }
            StmtKind::Unreachable => self.flow.jump(None),
            StmtKind::Asm { .. } => {
                self.note_asm();
                self.unsafe_op(s.span, unsafe_ops::Op::Asm);
            }
            // Walked by `block`, which knows where its body falls through to.
            StmtKind::Jp { .. } => {}
            StmtKind::Jump { name, args } => {
                let params = self.jps.get(name).cloned().unwrap_or_default();
                for (a, p) in args.iter().zip(&params) {
                    // The body read the parameter already: what it gains reaches what the body
                    // wrote from it (R764, R1525).
                    let ty = self.env.get(p).and_then(|b| b.ty.clone());
                    // A function value passed to a join point's parameter, as at a binding.
                    if let (Some(want @ Type::Fn(_)), Atom::Name(n, sp)) = (&ty, a)
                        && let Some(got) = self.root_ty(n)
                    {
                        self.fn_value_fits(want, &got, n, *sp, (&[], false));
                    }
                    let held = self.holds(&Rhs::Atom(a.clone()), ty.as_ref(), a.span());
                    self.gain(p, held);
                    self.relend(p, &Rhs::Atom(a.clone()), a.span());
                    if let Atom::Name(n, sp) = a {
                        self.failing_assign(p, false, n, *sp);
                        self.linear_escape(n, *sp);
                    }
                }
                for a in args {
                    self.atom(a, How::Read);
                    self.atom_taken_out(a, Some(name));
                }
                self.consume(&s.kind, s.span);
                let to = self.flow.jp(name);
                self.flow.jump(to);
            }
            StmtKind::Ret(a) => {
                self.post_reads_at_return();
                let got = self.atom(a, How::Ret);
                let ret = self.ret.clone();
                self.taken_out(Some(&ret), None);
                // A function value returned at a function type it does not fit (R815, R1506,
                // RFC 0229 D1).
                if let (Type::Fn(_), Atom::Name(n, sp)) = (&ret, a)
                    && let Some(t) = self.root_ty(n)
                {
                    self.fn_value_fits(&ret, &t, n, *sp, (&[], false));
                }
                self.compatible(&ret, got, a.span());
                self.consume(&s.kind, s.span);
                self.hand_back(s.span);
                self.flow.exit();
            }
            StmtKind::Fail(a) => {
                let raised = self.atom(a, How::Ret);
                if !self.raise_up(raised.as_deref(), s.span, true) {
                    self.fail_operand(a, raised.as_deref());
                }
                self.consume(&s.kind, s.span);
                self.hand_back(s.span);
                self.flow.fail();
            }
            StmtKind::Yield(a) => {
                if !self.is_gen {
                    self.err(
                        "E141",
                        s.span,
                        yan_diag::message("E141.yield_outside_generator", &[]),
                    );
                }
                if let Atom::Name(n, sp) = a {
                    self.failing_escape(n, *sp, None);
                }
                self.atom(a, How::Read);
                self.atom_taken_out(a, None);
                self.consume(&s.kind, s.span);
            }
            StmtKind::Become(c) => {
                self.become_(c, s.span);
                self.taken_out(Some(&self.ret.clone()), None);
                self.consume(&s.kind, s.span);
                self.hand_back(s.span);
                self.flow.exit();
            }
            StmtKind::With {
                name,
                handler,
                body,
                ..
            } => {
                let got = self.atom(handler, How::Read);
                self.consume(&s.kind, s.span);
                let outer = self.env.get(name).cloned();
                let ty = outer
                    .as_ref()
                    .filter(|b| b.kind == Kind::Cap)
                    .and_then(|b| b.ty.clone())
                    .unwrap_or_else(|| {
                        Type::Named(Named {
                            path: vec![yan_core::facts::capability_type(name)],
                            args: vec![],
                        })
                    });
                // Yan Core is also accepted as input. Do not pass a user value to the native
                // built-in handler ABI (an env table index or a proc output map).
                let host = match &ty {
                    // The runtime calls a handler of `alloc` with these (RFC 0249).
                    _ if name == "alloc" => Some(ALLOC_HANDLER),
                    Type::Named(Named { path, args }) if args.is_empty() => match path.as_slice() {
                        [p] if p == "Env" || p == "Proc" => Some(p.as_str()),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(want) = host {
                    if !matches!(got.as_deref(), Some(g) if g == want || g == "Never")
                        || self.g.decls.contains_key(want)
                    {
                        let got = got
                            .as_deref()
                            .map_or("an untyped value".into(), own_name::int_lits_spelled);
                        self.err(
                            "E201",
                            handler.span(),
                            yan_diag::message(
                                "E201.expected_found_2",
                                &[("d", want), ("got", &got)],
                            ),
                        );
                    } else if name == "alloc" {
                        self.unsafe_op(s.span, unsafe_ops::Op::Alloc);
                    }
                } else if let Atom::Name(n, at) = handler
                    && let Some(got) = self
                        .env
                        .get(n)
                        .filter(|b| b.kind == Kind::Cap)
                        .and_then(|b| b.ty.clone())
                {
                    self.cap_type_matches(&ty, &got, *at);
                }
                self.handles(&ty, handler);
                self.bind(name, Some(ty), Kind::Cap, s.span, false);
                let main_thread = name == "sched"
                    && matches!(handler, Atom::Name(h, _) if self.main_thread.contains(h));
                self.with_depth += 1;
                self.main_thread_depth += usize::from(main_thread);
                let covered = usize::from(std::mem::take(&mut self.binds_alone));
                self.unsafe_depth -= covered;
                if name == "alloc" {
                    self.served(|cx| cx.scoped_block(body));
                } else {
                    self.scoped_block(body);
                }
                self.unsafe_depth += covered;
                self.main_thread_depth -= usize::from(main_thread);
                self.with_depth -= 1;
                if let Some(b) = outer {
                    self.env.insert(name.clone(), b);
                } else {
                    self.env.remove(name);
                }
            }
            StmtKind::Deadline { at, body, shield } => {
                if *shield {
                    self.opens_shield(s.span);
                }
                self.atom(at, How::Read);
                self.scoped_block(body);
            }
            StmtKind::Par { blocks, .. } => {
                let id = self.next_par;
                self.next_par += 1;
                self.par_spans.push(s.span);
                if self.main_thread_depth > 0 {
                    self.main_thread_pars.insert(id);
                }
                // A `par` whose branches can jump out of it exports nothing (`stmtOk`, as
                // `views::par_exports` says): what its branches bind ends with it, and an outer
                // binding of the same name is in scope again, as after a `with` (#3148).
                let outer = (!views::par_exports(blocks)).then(|| self.enter_scope());
                let exports = yan_core::bindings::jp_exports(self.g.ast, blocks);
                let mark = self.jp_stash.len();
                let unhide = self.jp_unhide.len();
                self.jp_exports.extend(exports);
                self.task_depth += 1;
                for (i, b) in blocks.iter().enumerate() {
                    self.flow.par.push((id, i));
                    self.block(b);
                    self.flow.par.pop();
                }
                self.task_depth -= 1;
                if let Some(outer) = outer {
                    self.leave_scope(outer);
                }
                // What a branch's join point bodies bind on every path, and nothing else in the
                // `par` binds, is visible after it (9.2, `bindings::jp_exports`).
                for id in self.jp_unhide.split_off(unhide) {
                    self.hidden.remove(&id);
                }
                for (n, b, view) in self.jp_stash.split_off(mark) {
                    match view {
                        Some(v) => {
                            self.views.insert(n.clone(), v);
                        }
                        None => {
                            self.views.remove(&n);
                        }
                    }
                    self.env.insert(n, b);
                }
            }
            StmtKind::ComptimeFor {
                name,
                ty,
                iter,
                body,
            } => {
                self.atom(iter, How::Read);
                let head = self.flow.enter_loop(name);
                self.bind(name, Some(ty.clone()), Kind::Let, s.span, false);
                self.flow.cur = self.flow.branch(head);
                self.scoped_block(body);
                self.flow.leave_loop();
                self.flow.cur = self.flow.branch(head);
            }
            StmtKind::Assert(e) => self.clause_value(e, clause_ty::Want::Bool),
            StmtKind::Unsafe(b) => {
                self.unsafe_depth += 1;
                self.binds_alone = b.binds_alloc();
                self.scoped_block(b);
                self.unsafe_depth -= 1;
            }
            StmtKind::Drop(d) => {
                self.err(
                    "I001",
                    s.span,
                    yan_diag::message("I001.drop_appears_optimized", &[]),
                );
                self.use_name(&d.name, s.span, How::Drop);
            }
            StmtKind::Reuse { name, ctor } => {
                self.err(
                    "I001",
                    s.span,
                    yan_diag::message("I001.reuse_appears_optimized", &[]),
                );
                self.use_name(name, s.span, How::Move);
                self.rhs(&Rhs::Ctor(ctor.clone()), None, s.span);
            }
            StmtKind::Rhs(rhs) => {
                let got = self.rhs(rhs, None, s.span);
                match rhs {
                    Rhs::Try(_) => self.err(
                        "E311",
                        s.span,
                        yan_diag::message("E311.try_result_discarded", &[]),
                    ),
                    Rhs::Call(_) | Rhs::Propagate { .. } => {
                        // The built-in `Unit`, spelled as this module spells it (RFC 0234 D1).
                        let unit = self.built_in("Unit");
                        if let Some(t) = got.filter(|t| *t != unit && t != "Never") {
                            self.err(
                                "E312",
                                s.span,
                                yan_diag::message(
                                    "E312.result_type_discarded",
                                    &[("t", &t.to_string())],
                                ),
                            );
                        }
                    }
                    _ => {}
                }
                self.consume(&s.kind, s.span);
            }
        }
    }

    /// Binds the names of `p`, a pattern at `site` matching a value of type `scrutinee`, giving
    /// each binder of a constructor's field the field's type and each binder of a tuple's
    /// element the element's type, so a `@linear` value taken out of a sum, record or tuple
    /// must still be consumed (E412) and a call on the binder is typed by it (#2793 item 3).
    /// Any other binder has the type [`yan_core::bindings::bind`] gives it, the one the other
    /// passes read: a whole pattern's, an alternative's, a slice element's or rest's, so a
    /// `match` on it is checked for coverage (RFC 0233 D1).
    fn bind_pat_typed(&mut self, p: &Pat, scrutinee: Option<&Type>, site: Site, span: Span) {
        let mut typed = HashMap::new();
        self.field_binders(p, scrutinee, &mut typed);
        if let Some(t) = scrutinee {
            yan_core::bindings::bind(self.g.ast, p, t, site, &mut |n, t| {
                typed.entry(n.clone()).or_insert_with(|| t.clone());
            });
        }
        let mut names = Vec::new();
        pat_names(p, &mut names, self.g.ctors.variants());
        for n in names {
            let t = typed.remove(&n);
            self.bind(&n, t, Kind::Let, span, true);
        }
    }

    /// The fields of the constructor `path`, a record or a variant, with their types at the type
    /// arguments of `scrut`, the type its value has: a generic one's fields only where `scrut`
    /// names its type with all of them, else `None`, rather than typed by its parameters (#3963).
    fn ctor_field_tys(&self, path: &Path, scrut: Option<&Named>) -> Option<Vec<Field>> {
        let name = path.join(".");
        Some(match self.g.records.get(&name) {
            Some(r) if r.tparams.is_empty() => r.fields.clone(),
            // A generic record's fields are typed at the scrutinee's type arguments; with none
            // known, its binders stay untyped rather than typed by its parameters (#3963).
            Some(r) => match scrut {
                Some(n) if n.path.join(".") == name && n.args.len() == r.tparams.len() => r
                    .fields
                    .iter()
                    .map(|f| Field {
                        ty: subst::apply(&f.ty, &r.tparams, &n.args),
                        ..f.clone()
                    })
                    .collect(),
                _ => return None,
            },
            None => {
                let v = path.last().expect("paths are non-empty");
                let sum = scrut
                    .map(|n| n.path.join("."))
                    .filter(|t| self.g.variant_fields.contains_key(&(t.clone(), v.clone())))
                    .or_else(|| self.g.variant_of.get(v).cloned());
                let sum = sum?;
                let fs = self.g.variant_fields.get(&(sum.clone(), v.clone()))?;
                let def = self.g.sum_defs.get(&sum);
                match (def, scrut) {
                    (Some(d), Some(n)) if !d.tparams.is_empty() && n.path.join(".") == sum => fs
                        .iter()
                        .map(|f| Field {
                            ty: subst::apply(&f.ty, &d.tparams, &n.args),
                            ..f.clone()
                        })
                        .collect(),
                    _ => fs.to_vec(),
                }
            }
        })
    }

    /// The types of the binders of pattern `p` over a scrutinee of type `ty`: a constructor's
    /// fields', and a tuple's elements' when `ty` is a tuple of as many elements (#2793 item 3).
    fn field_binders(&self, p: &Pat, ty: Option<&Type>, out: &mut HashMap<Name, Type>) {
        if let (Pat::Tuple(ps), Some(Type::Tuple(ts))) = (p, ty)
            && ps.len() == ts.len()
        {
            for (sub, t) in ps.iter().zip(ts) {
                match sub {
                    Pat::Bind(n) if !self.g.ctors.variants().contains(n) => {
                        out.insert(n.clone(), t.clone());
                    }
                    _ => self.field_binders(sub, Some(t), out),
                }
            }
            return;
        }
        let Pat::Ctor {
            path,
            fields: Some((ps, _)),
        } = p
        else {
            return;
        };
        let scrut = ty.and_then(|t| match t {
            Type::Named(n) => Some(n),
            _ => None,
        });
        let Some(fields) = self.ctor_field_tys(path, scrut) else {
            return;
        };
        for (f, sub) in ps {
            let Some(field) = fields.iter().find(|x| x.name == *f) else {
                continue;
            };
            match sub {
                Pat::Bind(n) if !self.g.ctors.variants().contains(n) => {
                    out.insert(n.clone(), field.ty.clone());
                }
                _ => self.field_binders(sub, Some(&field.ty), out),
            }
        }
    }

    /// E201 when `got` is known and cannot have the declared type.
    /// `dyn move p` boxes into a `dyn Trait` the `let` declares, of an object-safe trait
    /// (R1004, R1005).
    fn dyn_target(&mut self, decl: &Type, at: Span) {
        let Type::Dyn(n) = decl else {
            let d = type_text(decl);
            self.err(
                "E201",
                at,
                yan_diag::message("E201.dyn_boxes_value", &[("d", &d.to_string())]),
            );
            return;
        };
        let traits = &self.g.traits;
        if let Some(t) = traits.get(&n.path.join("."))
            && let Some(why) = yan_core::object_safety::violation(t, &|s| traits.get(s).copied())
        {
            self.err(
                "E333",
                at,
                yan_diag::message(
                    "E333.object_safe",
                    &[
                        ("type_text", &type_text(decl).to_string()),
                        ("why", &why.to_string()),
                    ],
                ),
            );
        }
    }

    /// E201 unless `decl` is `src` with some newtypes replaced by their base types.
    fn widen_target(&mut self, src: &Type, decl: &Type, at: Span) {
        let g = self.g;
        if !widen::widens(src, decl, &|n| g.newtype_base(n)) {
            let (s, d) = (type_text(src).to_string(), type_text(decl).to_string());
            self.err(
                "E201",
                at,
                yan_diag::message("E201.widen_not_newtype", &[("s", &s), ("d", &d)]),
            );
        }
    }

    fn rhs_compatible(&mut self, rhs: &Rhs, decl: &Type, got: Option<String>, at: Span) {
        // A function value bound or assigned where a function type it does not fit is declared
        // (`fn_fits`: R815, R1506, RFC 0229 D1).
        if let Type::Fn(_) = decl
            && let Some(p) = match rhs {
                Rhs::Atom(Atom::Name(n, sp)) => Some(Place {
                    root: n.clone(),
                    root_span: *sp,
                    projs: Vec::new(),
                }),
                Rhs::Copy(p) | Rhs::Move(p) | Rhs::Proj(p) => Some(p.clone()),
                _ => None,
            }
            && let Some(got) = match p.projs.is_empty() {
                true => self.root_ty(&p.root),
                false => self.value_ty(&p),
            }
        {
            let n = (p.projs.iter()).fold(p.root.to_string(), |n, pr| match pr {
                Proj::Field(f, _) => format!("{n}.{f}"),
                Proj::Index(_) => format!("{n}[..]"),
            });
            self.fn_value_fits(decl, &got, &n, at, (&[], false));
        }
        if let (Type::Fn(_), Rhs::Closure(c)) = (decl, rhs) {
            self.fn_literal_fits(decl, c, at);
        }
        // A call's result, of the type `call` reads it at, is a function value too.
        if let (Type::Fn(_), Rhs::Call(c) | Rhs::Propagate { call: c, .. }) = (decl, rhs)
            && let Some(Ok(t @ Type::Fn(_))) = got.as_deref().map(yan_core::parse_type)
        {
            let n = format!("{}(..)", c.path.join("."));
            self.fn_value_fits(decl, &t, &n, at, (&[], false));
        }
        // A tuple at a tuple type of its arity is compared part by part, and not again whole.
        if let Rhs::Ctor(c) = rhs
            && self.ctor_parts(decl, c)
        {
            return;
        }
        if matches!(rhs, Rhs::Call(c) if arena_id(c).is_some()) {
            if let Some(got) = got {
                self.expect_type(decl, &got, at);
            }
        } else {
            self.compatible(decl, got, at);
        }
    }

    fn expect_type(&mut self, decl: &Type, got: &str, at: Span) {
        let d = value_text(decl);
        if d != got {
            let got = own_name::int_lits_spelled(got);
            self.err(
                "E201",
                at,
                yan_diag::message("E201.expected_found_2", &[("d", &d), ("got", &got)]),
            );
        }
    }

    fn arena_call(&mut self, id: yan_std::registry::Id, c: &Call) -> Option<String> {
        let Some((params, ret)) = yan_core::arena::signature(id, &c.targs) else {
            self.err(
                "E201",
                c.span,
                yan_diag::message(
                    "E201.expected_found_2",
                    &[
                        ("d", "the arena intrinsic's type arguments"),
                        ("got", "invalid type arguments"),
                    ],
                ),
            );
            return None;
        };
        self.arity(c, params.len());
        for (arg, (conv, ty)) in c.args.iter().zip(params) {
            let Arg::Value(actual, atom, _) = arg else {
                self.expect_type(&ty, "a capability argument", c.span);
                continue;
            };
            if *actual != conv {
                self.expect_type(&ty, "an argument with the wrong convention", atom.span());
            }
            match atom {
                Atom::Name(n, _) => {
                    if let Some(t) = self.env.get(n).and_then(|b| b.ty.as_ref()) {
                        self.expect_type(&ty, &value_text(t), atom.span());
                    }
                }
                Atom::Lit(l, _) => {
                    let d = value_text(&ty);
                    let valid = match l {
                        // Of a value its type holds (R656).
                        Literal::Int(s) => {
                            (intrinsics::is_int(&d)
                                || matches!(d.as_str(), "bigint" | "f64" | "f32" | "dec128"))
                                && yan_core::lit_fit::int_lit_fits(s, &d) != Some(false)
                        }
                        Literal::Float(..) => matches!(d.as_str(), "f64" | "f32" | "dec128"),
                        Literal::Bool(..) => d == "bool",
                        Literal::Unit => d == self.built_in("Unit"),
                        // As `compatible` says: one string literal, a `CStr` where one is declared.
                        Literal::Str(..) => self.str_lit_fits(&d),
                        Literal::Char(..) => d == "char",
                    };
                    if !valid {
                        self.expect_type(&ty, "a literal of a different type", atom.span());
                    }
                }
            }
        }
        Some(value_text(&ret))
    }

    fn compatible(&mut self, decl: &Type, got: Option<String>, at: Span) {
        let Some(got) = got else { return };
        if !self.fits(decl, &got) {
            self.incompatible(decl, &got, at);
        }
    }

    /// Whether a value whose type `compatible` reads as `got` can have the declared type.
    fn fits(&self, decl: &Type, got: &str) -> bool {
        let d = type_text(decl);
        let lit = own_name::int_lit(got);
        let scalar = match lit.is_some() || got == "{float}" {
            true => self.scalar_name(decl),
            false => None,
        };
        let name = scalar.as_deref().unwrap_or("");
        match (got, decl) {
            // An integer literal's value is in its integer type's range, or exact at its binary
            // float type (R656). R656 does not cover `dec128` (11.7), which takes any as before.
            _ if let Some(text) = lit => {
                yan_core::lit_fit::int_lit_fits(text, name).unwrap_or(name == "dec128")
            }
            ("{float}", _) => {
                intrinsics::FLOATS.contains(&name)
                    || matches!(name, "f16" | "bf16" | "f128" | "dec128")
            }
            ("Never", _) => true,
            // A refinement erases at the top (R1264): a value enters it at its base, and its
            // predicate is checked by R340.
            (g, Type::Refined { ty, .. }) => g == d || self.fits(ty, g),
            (g, Type::Tuple(ws)) => self.tuple_fits(ws, g),
            // A `Str` the module declares is its own type (R1274, #4438), and the built-in is
            // then spelled by its full path (RFC 0234 D1).
            ("{str}", Type::Named(_)) => self.str_lit_fits(&d),
            (g, Type::Named(_)) => g == d || storage_fits(decl, g),
            // A `dyn Trait` is nominal, and a value enters it only by the explicit coercion
            // `dyn copy` or `dyn move` (R1004), so only a `dyn` value of the trait fits.
            (g, Type::Dyn(_)) => g == d,
            _ => true,
        }
    }

    /// The scalar type `decl` names, as a literal meets it: `Self` taken from the impl and each
    /// refinement erased (R1264); `None` for a type that is not one bare name.
    fn scalar_name(&self, decl: &Type) -> Option<String> {
        let mut scalar = decl.clone();
        subst::ty(
            &mut scalar,
            &self.g.methods.self_env(&self.key),
            &mut |_| {},
        );
        while let Type::Refined { ty, .. } = scalar {
            scalar = *ty;
        }
        match scalar {
            Type::Named(n) if n.args.is_empty() && n.path.len() == 1 => Some(n.path[0].to_string()),
            _ => None,
        }
    }

    /// Whether a value whose type `compatible` reads as `got` can be a tuple of the types `ws`:
    /// a tuple is structural (3.5), so one of as many elements, each fitting its own. `got` is
    /// a tuple's text, whose elements are type texts as `compatible` reads them (a tuple
    /// constructor's literal is `{int}`, an element of unknown type `_`), or another type's.
    /// An element of unknown type, and a type that does not read back, fit (R901).
    fn tuple_fits(&self, ws: &[Type], got: &str) -> bool {
        match tuple_parts(got) {
            Some(gs) => {
                gs.len() == ws.len()
                    && ws
                        .iter()
                        .zip(&gs)
                        .all(|(w, g)| *g == "_" || type_text(w) == *g || self.fits(w, g))
            }
            None if got == "{str}" => false,
            None => yan_core::parse_type(got).is_err(),
        }
    }

    fn incompatible(&mut self, decl: &Type, got: &str, at: Span) {
        // A literal at the module's own type of its built-in type's name (R1274, #4438,
        // #4447).
        if let Some(d) = self.hidden_built_in(decl) {
            let lit = match got {
                "{str}" if matches!(d, "Str" | "CStr") => Some("string"),
                g if d == "Unit" && g == self.built_in("Unit") => Some("unit"),
                _ => None,
            };
            if let Some(lit) = lit {
                let msg = yan_diag::message("E201.own_type_literal", &[("d", d), ("lit", lit)]);
                self.err("E201", at, msg);
                return;
            }
        }
        // An integer literal at an integer or binary float type it does not fit (R656), with
        // the surfaces' message (`yan-elab`'s `int_lit_ty`).
        if let Some(text) = own_name::int_lit(got)
            && let Some(t) = self.scalar_name(decl)
            && yan_core::lit_fit::int_lit_fits(text, &t).is_some()
        {
            let hint = if t == "i64" { "; use `bigint`" } else { "" };
            let msg = yan_diag::message(
                "E201.does_fit",
                &[("text", text), ("t", &t), ("hint", hint)],
            );
            self.err("E201", at, msg);
            return;
        }
        let got =
            own_name::int_lits_spelled(&got.replace("{str}", "Str")).replace("{float}", "float");
        self.err(
            "E201",
            at,
            yan_diag::message(
                "E201.expected_found_2",
                &[("d", &type_text(decl).to_string()), ("got", &got)],
            ),
        );
    }

    fn place_ty(&mut self, p: &Place) -> Option<Type> {
        let mut t = self.root_ty(&p.root)?;
        for proj in &p.projs {
            let (f, at) = match proj {
                Proj::Field(f, at) => (f, at),
                // An element read through an index has its container's element type (#4406).
                Proj::Index(_) => {
                    t = elem_ty(&t)?;
                    continue;
                }
            };
            let Type::Named(n) = &t else { return None };
            if f == "value"
                && let Some(v) = yan_core::lent::payload_ty(n)
            {
                t = v.clone();
                continue;
            }
            let r = *self.g.records.get(&n.path.join("."))?;
            match r.fields.iter().find(|fd| fd.name == *f) {
                Some(fd) => t = subst::apply(&fd.ty, &r.tparams, &n.args),
                None => {
                    self.err(
                        "E203",
                        *at,
                        yan_diag::message(
                            "E203.field_2",
                            &[
                                ("path", &n.path.join(".").to_string()),
                                ("f", &f.to_string()),
                            ],
                        ),
                    );
                    return None;
                }
            }
        }
        Some(t)
    }

    fn place(&mut self, p: &Place, how: How) -> Option<Type> {
        let path = field_path(p);
        self.use_path(&p.root, &path, p.root_span, how);
        if let Some(Proj::Field(f, at)) = p.projs.first()
            && let Some(b) = self.env.get(&p.root)
        {
            self.flow.take(b.id, f, *at);
        }
        for (k, proj) in p.projs.iter().enumerate() {
            if let Proj::Index(a) = proj {
                let got = self.atom(a, How::Read);
                self.index_is_int(p, k, got);
            }
        }
        self.place_ty(p)
    }

    /// E201 for a writable view of `p` where a refined value is on the way (R340): a write through
    /// it would not be checked.
    fn lends_refined(&mut self, p: &Place, at: Span) {
        let Some(root) = self.root_ty(&p.root) else {
            return;
        };
        let refined = (0..=p.projs.len()).find_map(|k| {
            yan_core::lent::place_ty(self.g.ast, &root, &p.projs[..k])
                .filter(|t| matches!(t, Type::Refined { .. }))
        });
        if let Some(t) = refined {
            let msg = yan_diag::message("E201.view_of_refined", &[("ty", &type_text(&t))]);
            self.err("E201", at, msg);
        }
    }

    /// The type text of `rhs`, bound at `ty` when known, when it is known.
    fn rhs(&mut self, rhs: &Rhs, ty: Option<&Type>, at: Span) -> Option<String> {
        self.box_unserved(rhs, at);
        match rhs {
            Rhs::Atom(a) => self.atom(a, How::Read),
            Rhs::Call(c) => {
                let got = self.call(c).0;
                self.std_result(c, got, ty)
            }
            Rhs::Propagate { call, via, drops } => {
                if !drops.is_empty() {
                    self.err("I001", at, yan_diag::message("I001.drop_list_appears", &[]));
                }
                let (ret, callee) = self.call(call);
                self.may_fail_handing(at);
                // A local at a function type with `fail` fails with its type's failure (R1339).
                let local_fail = match &call.path[..] {
                    [n] => match self.env.get(n).and_then(|b| b.ty.as_ref()) {
                        Some(Type::Fn(ft)) => ft.fail.as_deref().cloned(),
                        _ => None,
                    },
                    _ => None,
                };
                let callee_fail = (callee.as_deref().and_then(|f| f.fail.clone())).or(local_fail);
                // A local fail-transparent closure fails with the failure it carries (R1200).
                let carried = match &call.path[..] {
                    [n] => self.env.get(n).and_then(|b| b.fails.clone()),
                    _ => None,
                };
                let raised = callee_fail.as_ref().or(carried.as_ref()).map(type_text);
                if self.raise_up(raised.as_deref(), call.span, false) {
                    return ret;
                }
                if let (None, Some(cft), Some(own)) =
                    (via, callee_fail.as_ref(), self.fail.as_ref())
                {
                    let cf = type_text(cft);
                    if !self.admits(cft) {
                        let own = type_text(own);
                        self.err(
                            "E310",
                            call.span,
                            yan_diag::message(
                                "E310.from_conversion_from",
                                &[("cf", &cf.to_string()), ("own", &own.to_string())],
                            ),
                        );
                    }
                }
                ret
            }
            Rhs::Try(c) => {
                let (ret, callee) = self.call(c);
                // A generic callee's failure is its declared one at the call's type arguments.
                let fail = callee.as_deref().and_then(|f| {
                    let t = f.fail.as_ref()?;
                    Some(
                        if !f.tparams.is_empty() && c.targs.len() == f.tparams.len() {
                            subst::apply(t, &f.tparams, &c.targs)
                        } else {
                            t.clone()
                        },
                    )
                });
                // A failing closure's failure is the call's too (4.6).
                let passed = c.args.iter().find_map(|a| match a {
                    Arg::Value(_, Atom::Name(n, _), _) => self.env.get(n)?.fails.as_ref(),
                    _ => None,
                });
                let fail = match passed {
                    Some(e) => {
                        callee.as_ref()?;
                        call_fail_type(fail.as_ref(), e)
                    }
                    None => fail.filter(|t| !matches!(t, Type::Union(_)))?,
                };
                Some(format!("Result[{}, {}]", ret?, type_text(&fail)))
            }
            // A tuple is structural (3.5): its type is that of its elements, a literal's as
            // `compatible` reads it and an element of unknown type `_` (R901).
            Rhs::Ctor(Ctor::Tuple(xs)) => {
                xs.iter().for_each(|a| {
                    self.atom(a, How::Store);
                });
                let parts: Vec<String> = (xs.iter())
                    .map(|a| self.atom_text(a).unwrap_or_else(|| "_".into()))
                    .collect();
                Some(format!("Tuple({})", parts.join(", ")))
            }
            Rhs::Ctor(Ctor::Named {
                path,
                targs,
                fields,
            }) => {
                for (_, a) in fields {
                    self.atom(a, How::Store);
                }
                self.ctor_ty(path, targs, ty)
            }
            Rhs::Proj(p) => self.place(p, How::Read).as_ref().map(value_text),
            Rhs::Copy(p) => {
                self.linear_copy(p, at);
                let t = self.place(p, How::Read)?;
                // A copy of a `lazy` item's view is an owned value (`top_level`).
                if p.projs.is_empty()
                    && let Some(v) = self.lazy_view(&p.root)
                {
                    return Some(value_text(v));
                }
                if let Some(b) = base(&t).filter(|b| SHARE.contains(b)) {
                    self.err(
                        "E416",
                        at,
                        yan_diag::message("E416.copy_use_share", &[("b", b)]),
                    );
                }
                // `copy v` of a view is the owned value it shows (4.2).
                let owned = self.g.ctors.copy_ty(&t);
                self.copy_unserved(&owned, at);
                Some(value_text(&owned))
            }
            Rhs::Move(p) => {
                let t = self.place(p, How::Move);
                t.as_ref().map(value_text)
            }
            // The `let` declares the `dyn` type (R1004); `dyn_target` checks it.
            Rhs::Dyn { copy, place } => {
                if *copy {
                    self.linear_copy(place, at);
                }
                self.place(place, if *copy { How::Read } else { How::Move });
                None
            }
            // The `let` declares the widened type; `widen_target` checks it.
            Rhs::Widen { copy, place } => {
                if *copy {
                    self.linear_copy(place, at);
                }
                let t = self.place(place, if *copy { How::Read } else { How::Move });
                if let Some(t) = t.filter(|_| *copy) {
                    self.copy_unserved(&t, at);
                }
                None
            }
            Rhs::Closure(c) => {
                for (cv, n, sp) in &c.captures {
                    // A `let` capture is a copy (R816).
                    if *cv == Conv::Let && self.copies_linear(n) {
                        let msg = yan_diag::message("E428.let_capture", &[("n", &n.to_string())]);
                        self.err("E428", *sp, msg);
                    }
                    self.use_name(
                        n,
                        *sp,
                        if *cv == Conv::Inout {
                            How::Inout
                        } else {
                            How::Read
                        },
                    );
                }
                // A capability the body passes on is used where the closure is made, so a `par`
                // branch that makes one needs it Sync (RFC 0135 D4).
                for (n, _) in self.body_caps(c) {
                    if self.env.get(&n).is_some_and(|b| b.kind == Kind::Cap) {
                        self.use_name(&n, at, How::Read);
                    }
                }
                let saved = (
                    self.env.clone(),
                    self.is_gen,
                    mem::replace(&mut self.ret, c.ret.clone()),
                );
                // The failure the body raises into (R1544): `None` makes a raise in it E310.
                let inner = yan_core::failing::body_fail(ty, c, self.fail.as_ref());
                let outer_fail = mem::replace(&mut self.fail, inner);
                let mut captured: Vec<(yan_flow::Binding, &Name)> = (c.captures.iter())
                    .filter_map(|(_, n, _)| self.env.get(n).map(|b| (b.id, n)))
                    .collect();
                // `saved` restores the enclosing kinds.
                let uncaptured = self.enter_captures(c, at);
                let mark = self.flow.move_mark();
                let body = self.flow.enter_body();
                let entry = self.flow.cur;
                let hidden = self.bind_hidden_captures(c);
                captured.extend(hidden.iter().map(|(id, n)| (*id, n)));
                let failing = self.failing_enter_body();
                let holding = self.held_enter_body();
                for p in &c.params {
                    self.bind_param(p, at);
                }
                let handed = self.handed_params(&c.params);
                let handed = mem::replace(&mut self.handed, handed);
                self.is_gen = false;
                let held = self.once_pending.len();
                self.makes(|cx| cx.block(&c.body));
                self.body_end(entry, &c.body, at, false);
                self.closure_once = self.once_pending[held..].iter().map(|p| p.span).collect();
                self.failing_leave_body(failing);
                self.held_leave_body(holding);
                self.flow.leave_body(body);
                self.uncaptured = uncaptured;
                self.handed = handed;
                (self.env, self.is_gen, self.ret) = saved;
                self.fail = outer_fail;
                // E327 (R816): a body that consumes a capture on some path runs at most once, and
                // a literal says so with `once`; it is never inferred.
                let consumed = (self.flow.moved_since(mark, entry).iter()).find_map(|(b, sp)| {
                    captured
                        .iter()
                        .find(|(id, _)| id == b)
                        .map(|(_, n)| (n, *sp))
                });
                if !c.once
                    && let Some((n, sp)) = consumed
                {
                    let msg = yan_diag::message("E327.consumes_capture", &[("n", &n.to_string())]);
                    let d = error(self.file, self.src, &self.item, "E327", at, msg)
                        .with_label(sp, "consumed here");
                    self.diags.push(with_once_fix(d, self.src, at));
                }
                None
            }
        }
    }

    /// The capabilities a closure body passes to calls, with their types: those of the enclosing
    /// scope ([`Cx::body_cap_uses`]), and its markers (`nondet`, `shield`).
    fn body_caps(&self, c: &Closure) -> Vec<(Name, String)> {
        let mut out: Vec<(Name, String)> = (self.body_cap_uses(c).into_iter())
            .map(|(n, t, _)| (n, t.path.last().cloned().unwrap_or_default()))
            .collect();
        out.extend(markers(c).into_iter().filter_map(|(n, t)| match t {
            Type::Named(t) => Some((n, t.path.concat())),
            _ => None,
        }));
        out
    }

    /// The capabilities of the enclosing scope that a closure body passes to calls, with their
    /// types and the place of the first pass (`body_caps::passed`, 7.2).
    fn body_cap_uses(&self, c: &Closure) -> Vec<(Name, Named, Span)> {
        let outer = |n: &Name| self.env.get(n).and_then(|b| b.ty.clone());
        let binders = |p: &Pat, t: &Type| {
            let mut out = HashMap::new();
            self.field_binders(p, Some(t), &mut out);
            out
        };
        (body_caps::passed(c, &outer, &binders).into_iter())
            .filter_map(
                |(n, sp)| match self.env.get(&n).and_then(|b| b.ty.as_ref()) {
                    Some(Type::Named(t)) => Some((n, t.clone(), sp)),
                    _ => None,
                },
            )
            .collect()
    }

    /// An inout argument is written back (4.1), so it must be a mutable place (E403); a `sink`
    /// parameter is owned and may be changed in place. Names starting with `_` are elaborator
    /// temporaries, which the surface reports. A name that names nothing is E200.
    fn inout_mutable(&mut self, n: &Name, sp: Span) {
        if n.starts_with('_') {
            return;
        }
        if self.lends_immutable(n) {
            self.not_mutable(n, sp);
        } else if self.names_nothing(n) {
            self.cannot_find(n, sp);
        }
    }

    /// E200 at `sp`: `n` names neither a binding in scope nor a module item.
    pub(crate) fn cannot_find(&mut self, n: &Name, sp: Span) {
        self.err(
            "E200",
            sp,
            yan_diag::message("E200.find_2", &[("n", &n.to_string())]),
        );
    }

    fn not_mutable(&mut self, n: &Name, sp: Span) {
        self.err(
            "E403",
            sp,
            yan_diag::message("E403.mutable_2", &[("n", &n.to_string())]),
        );
    }

    /// Check a call and its arguments. Returns the result type, when known, and the callee
    /// when it is a function or a method of this module (a method's signature typed as
    /// `Methods::signature` gives it, #2757).
    fn call(&mut self, c: &Call) -> (Option<String>, Option<Cow<'m, FnDef>>) {
        self.task_dependent(c);
        self.pass_to_var_args(c);
        self.linear_args(c);
        for a in &c.args {
            match a {
                Arg::Value(conv, Atom::Name(n, sp), _) => {
                    let how = match conv {
                        Conv::Let => How::Read,
                        Conv::Inout => How::Inout,
                        Conv::Sink => How::Sink,
                    };
                    if *conv == Conv::Inout {
                        self.inout_mutable(n, *sp);
                    }
                    self.use_name(n, *sp, how);
                }
                Arg::Value(_, Atom::Lit(..), _) => {}
                // Only a call the value-result pass leaves (E017) keeps a place (RFC 0191).
                Arg::Place(p, at) => {
                    self.use_name(&p.root, p.root_span, How::Inout);
                    self.lends_refined(p, *at);
                }
                Arg::Cap(n, sp) => self.cap_in_scope(n, *sp),
            }
        }
        self.overlap(&c.args);
        self.sink_of_lent(c);
        for a in &c.args {
            if let Arg::Value(Conv::Sink, Atom::Name(n, at), _) = a
                && let Some(b) = self.env.get(n)
                && !self.is_copy(b.ty.as_ref())
            {
                self.flow.moved(b.id, *at);
            }
        }

        let name = c.path.join(".");
        self.note_change(c, &name, self.g.function(&name).is_some());
        if let Some(t) = self.lazy_call(c, &name) {
            return (Some(t), None);
        }
        let local = c.path.len() == 1 && self.env.contains_key(&name);
        // A local or a module function of the same name is checked against its own signature.
        let own = local || self.g.function(&name).is_some();
        if !own {
            self.lock_free(c, &name);
        }
        if !own && (yan_std::registry::dereferences_ptr(&name) || self.on_atomic_ptr(c)) {
            self.unsafe_op(c.span, unsafe_ops::Op::Deref(&name));
        }
        if !own && yan_std::registry::reads_uninit(&name) {
            self.unsafe_op(c.span, unsafe_ops::Op::Uninit(&name));
        }
        if let Some(id) = yan_std::registry::id(&name).filter(|_| !own) {
            let params = self.std_params(c, id);
            self.conventions(c, params);
        }
        if let Some(entry) = yan_std::registry::id(&name).map(yan_std::registry::entry)
            && let Some(capability) = entry.capability
        {
            // The registry includes the receiver. Core passes it as a leading `cap`
            // argument, with the rest of the signature supplied as value arguments.
            let supplied =
                c.args.len() + usize::from(!matches!(c.args.first(), Some(Arg::Cap(..))));
            if !(entry.min_args..=entry.max_args).contains(&supplied) {
                let expected = supplied.clamp(entry.min_args, entry.max_args);
                self.arity_given(c, expected);
            }
            self.cap_arg(
                c.args.first(),
                &Named {
                    path: vec![capability.to_owned()],
                    args: vec![],
                },
                c.span,
            );
        }
        if matches!(
            name.as_str(),
            "std.chan.sender.send" | "std.chan.sender.try_send"
        ) {
            // The payload's type is the call's type argument (`send[T](inout Sender[T], sink T)`),
            // reported at the value sent (6.4, R1040).
            let at = c.args.get(1).map_or(c.span, |a| match a {
                Arg::Value(_, a, _) => a.span(),
                Arg::Place(_, s) | Arg::Cap(_, s) => *s,
            });
            for t in &c.targs {
                if let TArg::Type(t) = t {
                    self.sends(t, at);
                }
            }
            // The value sent, not the sender, which holds it after the call (`carried`).
            for a in c.args.iter().skip(1) {
                if let Arg::Value(_, Atom::Name(n, sp), _) = a {
                    self.auto_check(n, *sp, closure_auto::Need::sent());
                }
            }
        }
        if !local
            && yan_core::std_call::par_for_body(&name)
            && let Some(TArg::Type(t)) = c.targs.first()
        {
            self.shares_items(t, c.span);
        }
        self.actor_message(c, &name);
        self.once_initializer(c, &name);
        if local {
            if self.task_depth > 0 {
                self.closure_in_task(&name);
            }
            self.use_name(&name, c.span, How::Read);
            // A call of a `once` value consumes it, as if it were passed `sink` (R815).
            if let Some(b) = self.env.get(&name)
                && matches!(b.ty.as_ref(), Some(Type::Fn(f)) if f.once)
            {
                self.flow.moved(b.id, c.span);
            }
            return match self.env.get(&name).and_then(|b| b.ty.clone()) {
                Some(Type::Fn(ft)) => {
                    // A call of a function value passes the capabilities its type names, as a
                    // direct call passes its callee's as `cap` arguments (7.2, #4392).
                    for n in body_caps::called(&ft) {
                        self.cap_in_scope(n, c.span);
                    }
                    self.value_closure_caps(c, &name, &ft);
                    if c.args.len() == ft.params.len() {
                        let params = (ft.params.iter().enumerate())
                            .map(|(k, (cv, _))| Some((format!("parameter {}", k + 1), *cv)))
                            .collect();
                        self.conventions(c, params);
                    }
                    self.arity(c, ft.params.len());
                    self.fn_value_args(c, ft.params.iter().map(|(_, t)| t), &[]);
                    self.local_value_args(c, &ft);
                    self.par_args(c, ft.params.iter().map(|(_, t)| t));
                    (Some(value_text(&ft.ret)), None)
                }
                _ => (None, None),
            };
        }
        if let Some((key, f)) = self.g.function(&name) {
            if f.is_unsafe {
                self.unsafe_op(c.span, unsafe_ops::Op::Fn(&name));
            }
            self.callees.insert((key.to_owned(), self.edge));
            if self.g.gens.contains(key) {
                self.made_of(key);
            }
            self.handler_unserved(c, key);
            if self.task_depth > 0 {
                self.task_calls.insert(key.to_owned());
            }
            // A generic application lists its type arguments (3): E202 otherwise, and the
            // arguments and result are not checked at an instance it does not name (#4600).
            let counted = self.targ_count(c, f.tparams.len());
            if !f.tparams.is_empty() && counted {
                let targs: Vec<_> = c.targs.iter().cloned().map(Some).collect();
                self.linear_targs(key, &targs, c.span);
                self.generic_calls.push((key.to_owned(), targs, c.span));
            }
            self.callee_args(c, &f.path.join("."), f, (&[], counted));
            if counted {
                self.value_args(c, f);
            }
            let ret = if self.g.gens.contains(key) || !counted {
                None
            } else if f.tparams.is_empty() {
                Some(value_text(&f.ret))
            } else if c.targs.len() == f.tparams.len() {
                Some(value_text(&subst::apply(&f.ret, &f.tparams, &c.targs)))
            } else {
                None
            };
            return (ret, Some(Cow::Borrowed(f)));
        }
        if let Some(x) = self.g.foreign.get(&name).cloned() {
            if !x.safe {
                self.unsafe_op(c.span, unsafe_ops::Op::Extern(&name));
            }
            if let Some(ty) = x.cap.as_ref() {
                self.cap_arg(c.args.first(), ty, c.span);
            }
            if let Some(Arg::Cap(n, at)) = c
                .args
                .iter()
                .skip(usize::from(x.cap.is_some()))
                .find(|a| matches!(a, Arg::Cap(..)))
            {
                self.err(
                    "E301",
                    *at,
                    yan_diag::message("E301.capability_scope", &[("n", n)]),
                );
            }
            // Its arguments and result are its item's (12.1, #4577).
            self.foreign_args(c, &x);
            return (Some(value_text(x.ret)), None);
        }
        if let Some(id) = arena_id(c) {
            // An arena intrinsic is a std function with no body too: its signature says what it
            // does with a `@linear` type argument (R1535, #4534).
            let ret = self.arena_call(id, c);
            self.std_call_unserved(c, &name, None);
            self.linear_std_targs(c, id);
            return (ret, None);
        }
        if let Some(s) = intrinsics::lookup(&name) {
            self.arity(c, s.arity());
            self.intrinsic_args(c, &s.params);
            return (Some(s.ret), None);
        }
        if name.starts_with("std.") {
            // A std intrinsic's arguments and result are its declaration's at the call's type
            // arguments (R561, #3823, #3963); a type Core cannot spell from it stays unknown.
            // A std path that names neither an intrinsic nor a body the module carries (#3968)
            // names no std function (#4017).
            let Some(id) = yan_std::registry::id(&name) else {
                if yan_core::std_call::BUILTIN.contains(&name.as_str()) {
                    return (None, None);
                }
                let msg = yan_diag::message("E200.find_function_3", &[("name", &name)]);
                self.err("E200", c.span, msg);
                return (None, None);
            };
            // A generic application lists its type arguments (3): E202 otherwise, and the
            // arguments and result are not checked at an instance it does not name (#4600).
            let entry = yan_std::registry::entry(id);
            if let Some(takes) = yan_std::registry::type_params(entry).map(|t| t.len())
                && !self.targ_count(c, takes)
            {
                return (None, None);
            }
            self.std_args(c, id);
            self.linear_std_targs(c, id);
            // The declaration is written in std: a built-in it names beside a module's own
            // type of that name is spelled by its full path (R1498, #4189).
            let ret = yan_core::std_call::result_in(id, &c.targs, &|n| self.g.declares_type(n));
            self.std_call_unserved(c, &name, ret.as_ref());
            return (ret.as_ref().map(value_text), None);
        }
        // A method's arguments are checked against its signature as a function's are (#2748),
        // and its result and failure are typed by it (#2757).
        let (targets, sig) = self.method_call(c);
        // A call whose argument convention is reported against the signature names that
        // function: a receiver passed `cap` resolves through no bound, and the mismatch is its
        // one diagnostic (R291).
        let mut misplaced = false;
        let typed = sig.map(|m| {
            if m.body.is_unsafe {
                self.unsafe_op(c.span, unsafe_ops::Op::Method(&m.name));
            }
            // Its signature is over the type parameters of its impl or trait and `Self` too,
            // which the call's type arguments do not give.
            let mut outer: Vec<Name> = (self.g.methods.outer(&m.name).iter())
                .map(|p| p.name.clone())
                .collect();
            outer.push("Self".into());
            if let Some((tr, _)) = m.name.rsplit_once('.')
                && let Some(t) = self.g.traits.get(tr)
            {
                outer.extend(t.tparams.iter().map(|p| p.name.clone()));
            }
            misplaced = self.callee_args(c, &m.name, m.body, (&outer, true));
            (m.ret, m.callee.map(Cow::Owned))
        });
        if let Some(fact) = self.std_bound_call(c) {
            if let Some((p, m, tr)) = fact {
                self.bound_calls.insert((p, (m, tr)));
            }
        } else if let Some((_, _, tr)) =
            self.through_bound(c, &|tr| self.g.is_undeclared_std_trait(tr))
            // A bare call names a function of the trait only when nothing else answers it.
            && (c.path.len() > 1 || targets.is_empty() && !self.g.other_fns.contains(&name))
        {
            let msg = yan_diag::message(
                "E200.std_trait_undeclared",
                &[("call", &name.to_string()), ("tr", &tr)],
            );
            self.err("E200", c.span, msg);
        } else if targets.is_empty() && !self.g.other_fns.contains(&name) && !misplaced {
            self.err(
                "E200",
                c.span,
                yan_diag::message("E200.find_function_3", &[("name", &name.to_string())]),
            );
        }
        typed.unwrap_or_default()
    }

    /// A call of a function of a std trait through a bound on the type of its receiver,
    /// `Sched.width(let x)` with `x: T` and `T: Type is Sched` (or `width(let x)`, as
    /// hand-written Yan Core may spell it): the trait is declared in the std sources, and the
    /// module declares it, marked `@std` (R1351, R1352), so its functions are no functions of
    /// the module and the call is checked against that declaration (R1246, #2668). The
    /// parameter is the function's own or its impl's (#2691 item 5). Gives the parameter, the
    /// function and the trait, which the body's callers instantiate (`generic_bound_calls`), an
    /// impl's parameter at the type of the call's receiver (#2758); nothing for a call on a
    /// `dyn` value.
    fn std_bound_call(&self, c: &Call) -> Option<Option<(Name, String, String)>> {
        let (p, m, tr) = self.through_bound(c, &|tr| self.g.is_std_trait(tr))?;
        Some(p.map(|p| (p, m, tr)))
    }

    /// A call through a bound on, or on a `dyn` value of, a trait `keep` accepts (R1343): the
    /// type parameter of the receiver's type (none on a `dyn` value), the function and the
    /// trait. A qualified call names the trait, `Sched.width(let x)`; a bare one,
    /// `width(let x)`, is through the first bound on the parameter `keep` accepts.
    fn through_bound(
        &self,
        c: &Call,
        keep: &dyn Fn(&str) -> bool,
    ) -> Option<(Option<Name>, String, String)> {
        let Some(Arg::Value(_, Atom::Name(n, _), _)) = yan_core::trait_call::receiver(&c.args)
        else {
            return None;
        };
        let t = match self.env.get(n).and_then(|b| b.ty.as_ref()) {
            Some(Type::Named(t)) => t,
            // On a `dyn` value of a std trait the call names that trait, `Sched.width(let x)`
            // with `x: dyn Sched`, and dispatches on the value (R1343, #2691 item 6).
            Some(Type::Dyn(d)) => {
                let tr = d.path.join(".");
                return match c.path.as_slice() {
                    [q, m] if *q == tr && keep(&tr) => Some((None, m.clone(), tr)),
                    _ => None,
                };
            }
            _ => return None,
        };
        let ([p], true) = (t.path.as_slice(), t.args.is_empty()) else {
            return None;
        };
        let q = tparams(self.def, self.outer).find(|q| q.name == *p)?;
        let (m, tr) = match c.path.as_slice() {
            [tr, m] if keep(tr) => (m.clone(), tr.clone()),
            [m] => {
                let tr = q
                    .bounds
                    .iter()
                    .map(|b| b.path.join("."))
                    .find(|tr| keep(tr))?;
                (m.clone(), tr)
            }
            _ => return None,
        };
        Some((Some(p.clone()), m, tr))
    }

    /// A capability a call passes from the caller's scope (7.2): a `cap` argument, or one the
    /// type of a function value it calls names in `uses` (#4392). E301 where the scope holds no
    /// capability of that name.
    pub(crate) fn cap_in_scope(&mut self, n: &Name, at: Span) {
        if self.env.get(n).is_some_and(|b| b.kind == Kind::Cap) {
            self.use_name(n, at, How::Read);
        } else {
            let msg = yan_diag::message("E301.capability_scope", &[("n", &n.to_string())]);
            self.err("E301", at, msg);
        }
    }

    /// A capability argument must be in scope and have the callee's declared trait.
    fn cap_arg(&mut self, arg: Option<&Arg>, ty: &Named, at: Span) {
        let Some(Arg::Cap(name, span)) = arg else {
            self.err(
                "E301",
                at,
                yan_diag::message("E301.capability_scope", &[("n", &ty.path.join("."))]),
            );
            return;
        };
        if let Some(got) = self
            .env
            .get(name)
            .filter(|b| b.kind == Kind::Cap)
            .and_then(|b| b.ty.clone())
        {
            self.cap_type_matches(&Type::Named(ty.clone()), &got, *span);
        }
    }

    fn cap_type_matches(&mut self, expected: &Type, got: &Type, at: Span) {
        if got != expected {
            self.err(
                "E201",
                at,
                yan_diag::message(
                    "E201.expected_found_2",
                    &[("d", &type_text(expected)), ("got", &type_text(got))],
                ),
            );
        }
    }

    /// The checks of a call's arguments against the signature of the body it calls, a function
    /// of the module or a method (#2748): E301 for a closure's captured capability, R436 for a
    /// closure passed to a `par` parameter, E306 for a capability passed as a value, and arity.
    /// `outer` are the type parameters of a method's impl or trait, and `Self`, which a function
    /// value argument's type is compared with as with any type (`fn_value_args`). Whether an
    /// argument's convention is not its parameter's (`conventions`). `counted` is false where the
    /// call gives another number of type arguments than the callee takes (E202, `targ_count`),
    /// and then no function value argument is compared with its parameter.
    fn callee_args(
        &mut self,
        c: &Call,
        path: &str,
        f: &FnDef,
        (outer, counted): (&[Name], bool),
    ) -> bool {
        self.closure_caps(c, path, f);
        self.gives_args(c, path, f);
        let mut misplaced = false;
        if c.args.len() == f.params.len() {
            for (arg, param) in c.args.iter().zip(&f.params) {
                match param {
                    Param::Cap { ty, .. } => self.cap_arg(Some(arg), ty, c.span),
                    Param::Value {
                        comptime, ty, name, ..
                    } => {
                        if *comptime && !matches!(ty, Type::Fn(_)) {
                            self.stage0_arg(arg, name, path);
                        }
                    }
                }
            }
            let params = (f.params.iter())
                .map(|p| match p {
                    Param::Value { conv, name, .. } => Some((format!("parameter `{name}`"), *conv)),
                    Param::Cap { .. } => None,
                })
                .collect();
            misplaced = self.conventions(c, params);
        }
        let value_tys = || {
            f.params.iter().filter_map(|p| match p {
                Param::Value { ty, .. } => Some(ty),
                Param::Cap { .. } => None,
            })
        };
        // A generic callee's parameters are its declaration's at the call's type arguments; a
        // call that leaves them to inference compares its type parameters with any type.
        let typed = !f.tparams.is_empty() && c.targs.len() == f.tparams.len();
        let at_targs: Vec<Type> = value_tys()
            .map(|t| match typed {
                true => subst::apply(t, &f.tparams, &c.targs),
                false => t.clone(),
            })
            .collect();
        let own = f.tparams.iter().map(|p| p.name.clone());
        let free: Vec<Name> = match typed {
            true => outer.to_vec(),
            false => own.chain(outer.iter().cloned()).collect(),
        };
        if counted {
            self.fn_value_args(c, at_targs.iter(), &free);
        }
        self.par_args(c, value_tys());
        // 7.2: a capability reaches a callee only through `uses`; as an ordinary argument it
        // becomes data the callee can return, store or rebind.
        // The receiver of an operation is the one that is not: the handler runs it.
        for a in &c.args[usize::from(self.operation(c))..] {
            if let Arg::Value(_, Atom::Name(n, sp), _) = a
                && self.env.get(n).is_some_and(|b| b.kind == Kind::Cap)
            {
                self.err(
                    "E306",
                    *sp,
                    yan_diag::message("E306.capability_passed_value", &[("n", &n.to_string())]),
                );
            }
        }
        self.arity(c, f.params.len());
        misplaced
    }

    /// E347 where the argument for the `comptime` parameter `p` of `callee` is a value that only a
    /// run has (R1710): a local that is no `comptime` parameter itself. A function has its own rule
    /// (E263).
    fn stage0_arg(&mut self, arg: &Arg, p: &Name, callee: &str) {
        let Arg::Value(_, Atom::Name(n, sp), _) = arg else {
            return;
        };
        if self.env.get(n).is_some_and(|b| !b.comptime) {
            self.err(
                "E347",
                *sp,
                yan_diag::message("E347", &[("n", n), ("p", p), ("callee", callee)]),
            );
        }
    }

    /// Whether `c` is an operation of a user capability: a function that its trait declares, called
    /// on the capability (7.1, #4658).
    fn operation(&self, c: &Call) -> bool {
        let Some(Arg::Value(_, Atom::Name(n, _), _)) = c.args.first() else {
            return false;
        };
        let of = self.env.get(n).filter(|b| b.kind == Kind::Cap);
        let (Some(Type::Named(cap)), Some(op)) = (of.and_then(|b| b.ty.as_ref()), c.path.last())
        else {
            return false;
        };
        yan_core::sharing::declared_by(&cap.path, self.g.traits.keys()).is_some_and(|t| {
            self.g.traits[t]
                .sigs
                .iter()
                .any(|f| f.path.last() == Some(op))
        })
    }

    /// E201 where a value argument's known type cannot be its parameter's, as for a `let` of
    /// that type (#3941). A generic callee's parameters take the call's type arguments; a call
    /// that leaves them to inference, or whose arity is wrong, is not checked here.
    fn value_args(&mut self, c: &Call, f: &FnDef) {
        if c.args.len() != f.params.len() || c.targs.len() != f.tparams.len() {
            return;
        }
        for (arg, param) in c.args.iter().zip(&f.params) {
            let (Arg::Value(_, atom, _), Param::Value { ty, .. }) = (arg, param) else {
                continue;
            };
            let mut ty = subst::apply(ty, &f.tparams, &c.targs);
            default_policy(&mut ty);
            let got = self.atom_text(atom);
            self.compatible(&ty, got, atom.span());
        }
    }

    /// E201 where a value argument's known type cannot be its parameter's in a call of a
    /// function value of type `ft`, as `value_args` checks a declared function's; a function
    /// value argument is compared by `fn_value_args`.
    fn local_value_args(&mut self, c: &Call, ft: &FnType) {
        if c.args.len() != ft.params.len() {
            return;
        }
        for (arg, (_, ty)) in c.args.iter().zip(&ft.params) {
            let Arg::Value(_, atom, _) = arg else {
                continue;
            };
            let mut ty = ty.clone();
            default_policy(&mut ty);
            let got = self.atom_text(atom);
            self.compatible(&ty, got, atom.span());
        }
    }

    /// E201 where a value argument's known type cannot be its std parameter's, as `value_args`
    /// checks a declared function's (#3963). A parameter whose type Core cannot spell from the
    /// declaration, such as a capability's `Self`, is not checked; a `Ptr[T]` or `Addr` one is
    /// (#4585), `Addr` met either way Core spells it (`addr_word`). E328 where a `once` value
    /// meets a plain function parameter (R815), E201 where a function value's `uses` names a
    /// capability its parameter's does not (RFC 0229 D1).
    fn std_args(&mut self, c: &Call, id: yan_std::registry::Id) {
        // Written in std, as the result is (R1498, #4189).
        let params = yan_core::std_call::params_in(id, &c.targs, &|n| self.g.declares_type(n));
        let callable = yan_core::std_call::callable_params(id);
        let env = self.g.methods.self_env(&self.key);
        for (k, (arg, ty)) in c.args.iter().zip(params).enumerate() {
            let (Arg::Value(_, atom, _), Some(mut ty)) = (arg, ty) else {
                continue;
            };
            // `send[Self](..)` in an impl: `Self` is the impl's type.
            subst::ty(&mut ty, &env, &mut |_| {});
            default_policy(&mut ty);
            if k == 0 && self.on_atomic_ptr(c) {
                ty = Type::Named(Named {
                    path: vec!["Ptr".to_owned()],
                    args: vec![TArg::Type(ty)],
                });
            }
            // `Addr` either way it is spelled (`addr_word`, #4585).
            let word = self.addr_as_word(&ty);
            // A function value meets a function parameter as at a binding (`fn_fits`).
            if let (Type::Fn(_), Atom::Name(n, sp)) = (&ty, atom)
                && let Some(got) = self.root_ty(n)
            {
                let std = callable.get(k).copied().unwrap_or(true);
                let got = self.addr_as_word(&got);
                self.fn_value_fits(&word, &got, n, *sp, (&[], std));
            }
            let Some(got) = self.atom_text(atom) else {
                continue;
            };
            // No value has type `Never`: a call at it is unreachable, as is the elaborator's
            // recovery from an error it reported, which spells the failed type `Never`.
            if !self.fits(&word, &self.addr_text_as_word(&got)) && type_text(&ty) != "Never" {
                self.incompatible(&ty, &got, atom.span());
            }
        }
    }

    /// The known type of a value argument, as [`Self::compatible`] reads it.
    fn atom_text(&self, atom: &Atom) -> Option<String> {
        match atom {
            // A `lazy` item's view is read as its value (`top_level`).
            Atom::Name(n, _) if let Some(t) = self.lazy_view(n) => Some(value_text(t)),
            Atom::Name(n, _) => self.root_ty(n).map(|mut t| {
                default_policy(&mut t);
                value_text(&t)
            }),
            Atom::Lit(l, _) => Some(self.lit_text(l).into()),
        }
    }

    /// E404, E405 (R1478) and E427 (R1479): a Core argument's convention is its
    /// parameter's (4.1): E404 and E405 when one of them is `inout`, E427 when one is `let` and
    /// the other `sink`. A `cap` argument is written at a capability parameter only (3.5, 7.2):
    /// at an `inout` parameter it is not `inout` (E404), at a `let` or `sink` one it is neither
    /// (E427), for every callee whose parameters line up (#4578). `params` lines up with the
    /// call's arguments; `None` is a capability parameter, whose argument [`Self::cap_arg`]
    /// checks, and a parameter past the last argument is one the call leaves to its default.
    /// Whether it reported one.
    pub(crate) fn conventions(&mut self, c: &Call, params: Vec<Option<(String, Conv)>>) -> bool {
        let mut reported = false;
        for (arg, param) in c.args.iter().zip(params) {
            let Some((param, want)) = param else {
                continue;
            };
            let inout = want == Conv::Inout;
            let (conv, at) = match arg {
                Arg::Value(conv, _, at) => (Some(*conv), *at),
                Arg::Place(_, at) => (Some(Conv::Inout), *at),
                Arg::Cap(_, at) => (None, *at),
            };
            let given = conv == Some(Conv::Inout);
            if given != inout {
                let (code, key) = if inout {
                    ("E404", "E404.core")
                } else {
                    ("E405", "E405.core")
                };
                let conv = conv_text(want);
                let args = [("param", param.as_str()), ("conv", conv)];
                self.err(code, at, yan_diag::message(key, &args));
                reported = true;
            } else if conv != Some(want) {
                let key = match want {
                    Conv::Sink => "E427.core_sink",
                    _ => "E427.core_let",
                };
                self.err("E427", at, yan_diag::message(key, &[("param", &param)]));
                reported = true;
            }
        }
        reported
    }

    /// A function value passed where a function type is expected, compared as at a binding
    /// (`fn_fits`): E201 where its parameters, result or failure do not fit (R815, R1506), E328
    /// where a `once` value meets a plain function type, which could call it twice (R815), E201
    /// where its type names a capability the parameter's does not (RFC 0229 D1). `free` are
    /// the callee's type parameters the call leaves to inference. A std intrinsic's parameters
    /// are checked in [`Self::std_args`].
    fn fn_value_args<'t>(
        &mut self,
        c: &Call,
        params: impl Iterator<Item = &'t Type>,
        free: &[Name],
    ) {
        let values = c.args.iter().filter_map(|a| match a {
            Arg::Value(_, atom, _) => Some(Some(atom)),
            Arg::Place(..) => Some(None),
            Arg::Cap(..) => None,
        });
        for (atom, ty) in values.zip(params) {
            let (Some(Atom::Name(n, sp)), Type::Fn(_)) = (atom, ty) else {
                continue;
            };
            if let Some(got) = self.root_ty(n) {
                self.fn_value_fits(ty, &got, n, *sp, (free, false));
            }
        }
    }

    /// E417 (R436): a closure passed to a `par` parameter may run in several tasks at once, so it
    /// must be Sync by its captures (6.4), and so must what a binding passed there may hold, now
    /// and once it gains more (R1292, `closure_auto`).
    fn par_args<'t>(&mut self, c: &Call, params: impl Iterator<Item = &'t Type>) {
        let values = c.args.iter().filter_map(|a| match a {
            Arg::Value(_, atom, _) => Some(Some(atom)),
            Arg::Place(..) => Some(None),
            Arg::Cap(..) => None,
        });
        for (atom, ty) in values.zip(params) {
            let (Some(Atom::Name(n, sp)), Type::Fn(ft)) = (atom, ty) else {
                continue;
            };
            if !ft.par || !self.env.contains_key(n) {
                continue;
            }
            // The closure may run in several tasks at once (R436).
            self.closure_in_task(n);
            let nondet = self.has_nondet();
            let body = yan_core::std_call::par_for_body(&c.path.join("."));
            let main_thread = body && self.main_thread_depth > 0;
            let need = closure_auto::Need::par(nondet, body, main_thread);
            self.auto_check(n, *sp, need);
        }
    }

    fn arity(&mut self, c: &Call, expected: usize) {
        if c.args.len() != expected {
            self.arity_given(c, expected);
        }
    }

    fn arity_given(&mut self, c: &Call, expected: usize) {
        let name = c.path.join(".");
        self.err(
            "E202",
            c.span,
            yan_diag::message(
                "E202.takes_arguments_given",
                &[
                    ("name", &name.to_string()),
                    ("expected", &expected.to_string()),
                    ("args", &c.args.len().to_string()),
                ],
            ),
        );
    }

    /// E402: a place passed `inout` may not be passed again in the same call.
    fn overlap(&mut self, args: &[Arg]) {
        let named = |a: &Arg| match a {
            Arg::Value(cv, Atom::Name(n, _), sp) => Some((*cv, n.clone(), *sp)),
            _ => None,
        };
        let args: Vec<_> = args.iter().filter_map(named).collect();
        for (j, (cj, nj, sj)) in args.iter().enumerate() {
            if args[..j]
                .iter()
                .any(|(ci, ni, _)| ni == nj && (*ci == Conv::Inout || *cj == Conv::Inout))
            {
                self.err(
                    "E402",
                    *sj,
                    yan_diag::message("E402.passed_mutation_accessed", &[("nj", &nj.to_string())]),
                );
                return;
            }
        }
    }

    /// R260: `become` rules (E273, E271, E420).
    fn become_(&mut self, c: &Call, at: Span) {
        if !self.flow.par.is_empty() || self.with_depth > 0 || self.is_gen {
            self.err("E273", at, yan_diag::message("E273.become_inside_par", &[]));
            return;
        }
        let name = c.path.join(".");
        if c.path.len() == 1 && self.env.get(&name).is_some_and(|b| b.local) {
            self.err(
                "E273",
                c.span,
                yan_diag::message("E273.become_through_closure", &[]),
            );
            return;
        }
        if self.dyn_call(c) {
            self.err(
                "E273",
                c.span,
                yan_diag::message("E273.become_through_dyn", &[("name", &name.to_string())]),
            );
            return;
        }
        self.edge = Edge::Become;
        let (_, callee) = self.call(c);
        self.edge = Edge::Call;
        if let Some(f) = callee.as_deref()
            && f.params.len() == c.args.len()
            && f.tparams.is_empty()
            && self.def.tparams.is_empty()
            && signature(f) != signature(self.def)
        {
            self.err(
                "E271",
                c.span,
                yan_diag::message(
                    "E271.become_target_different",
                    &[("name", &name.to_string())],
                ),
            );
        }
        for a in &c.args {
            if let Arg::Value(Conv::Let | Conv::Inout, Atom::Name(n, _), sp) = a
                && let Some(b) = self.env.get(n)
                && b.local
                && !self.is_copy(b.ty.as_ref())
            {
                self.err(
                    "E420",
                    *sp,
                    yan_diag::message("E420.become_argument_borrows", &[("n", &n.to_string())]),
                );
            }
        }
    }
}

fn arena_id(c: &Call) -> Option<yan_std::registry::Id> {
    let id = yan_std::registry::id(&c.path.join("."))?;
    yan_core::arena::IDS.contains(&id).then_some(id)
}

/// The text of a value's type for assignment checks. A refinement erases to its base type
/// (RFC 0134); only the outermost one, since type arguments are invariant.
/// `t` with each `Actor[S]` and `SendOnly[S]` in it written `Actor[S, Block]`, the type it
/// means (R974), so the two spellings compare equal.
fn default_policy(t: &mut Type) {
    match t {
        Type::Named(n) | Type::Dyn(n) => {
            for a in &mut n.args {
                if let TArg::Type(t) = a {
                    default_policy(t);
                }
            }
            if n.args.len() == 1
                && matches!(
                    n.path.last().map(String::as_str),
                    Some("Actor" | "SendOnly")
                )
            {
                n.args.push(TArg::Type(Type::Named(Named {
                    path: vec!["Block".into()],
                    args: vec![],
                })));
            }
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter_mut().for_each(default_policy),
        Type::Fn(f) => {
            f.params.iter_mut().for_each(|(_, t)| default_policy(t));
            default_policy(&mut f.ret);
        }
        Type::Refined { ty, .. } => default_policy(ty),
    }
}

/// The storage rule of 11.2 (RFC 0206 D2): a literal-sized `Array[d.., T]` where its storage
/// `List[T]` is declared, or the reverse. `got` is the text a value's type prints as; it is read
/// back only where `decl` is one side of the rule.
fn storage_fits(decl: &Type, got: &str) -> bool {
    let Type::Named(n) = decl else {
        return false;
    };
    let side = yan_core::array::literal(n).is_some() || n.path == ["List"];
    side && yan_core::parse_type(got).is_ok_and(|g| yan_core::array::storage_fits(decl, &g))
}

/// The element texts of `got` where it is a tuple's text, `Tuple(a, b)`: split at the commas
/// outside brackets, parentheses and braces.
fn tuple_parts(got: &str) -> Option<Vec<&str>> {
    let inner = got.strip_prefix("Tuple(")?.strip_suffix(')')?;
    let (mut parts, mut depth, mut from) = (Vec::new(), 0usize, 0);
    for (i, c) in inner.char_indices() {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.checked_sub(1)?,
            ',' if depth == 0 => {
                parts.push(inner[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
    }
    (depth == 0).then_some(())?;
    parts.push(inner[from..].trim());
    Some(parts)
}

/// The type of an element of a value of type `t` read through an index (`lent::elem_ty`), a
/// refinement erased at the top (R1264).
fn elem_ty(t: &Type) -> Option<Type> {
    match t {
        Type::Refined { ty, .. } => elem_ty(ty),
        Type::Named(n) => yan_core::lent::elem_ty(n),
        _ => None,
    }
}

fn value_text(t: &Type) -> String {
    match t {
        Type::Refined { ty, .. } => value_text(ty),
        t => type_text(t),
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn arena_dependencies_follow_a_copied_reference() {
        let body = "fn from_parameter(let a: Arena) -> Ref[i64] from a {
            let r: Ref[i64] = std.arena.alloc[i64](let a, sink 1)
            let alias: Ref[i64] = r
            ret alias
        }
        fn from_local(let a: Arena) -> Ref[i64] from a {
            let local: Arena = std.arena.Arena()
            let r: Ref[i64] = std.arena.alloc[i64](let local, sink 1)
            let alias: Ref[i64] = r
            ret alias
        }";
        let got = codes(body);
        assert_eq!(
            got.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
            ["E414"]
        );
    }

    #[test]
    fn an_arena_reference_cannot_leave_its_source_block() {
        let got = codes(
            "fn f(let a: Arena, let take_local: bool) -> i64 {
            var r: Ref[i64] = std.arena.alloc[i64](let a, sink 1)
            if take_local {
                let local: Arena = std.arena.Arena()
                r = std.arena.alloc[i64](let local, sink 2)
            }
            let n: i64 = std.arena.ref.get[i64](let r)
            ret n
        }",
        );
        assert_eq!(
            got.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
            ["E414"]
        );
    }

    #[test]
    fn a_reference_stored_through_ref_set_cannot_outlive_its_arena() {
        let src = "fn f(let a: Arena) -> i64 {
            let z: Ref[i64] = std.arena.alloc[i64](let a, sink 0)
            let cell: Ref[Ref[i64]] = std.arena.alloc[Ref[i64]](let a, sink z)
            let c: bool = true
            if c {
                let b: Arena = std.arena.Arena()
                let r: Ref[i64] = std.arena.alloc[i64](let ARENA, sink 1)
                std.arena.ref.set[Ref[i64]](let cell, sink r)
            }
            let x: Ref[i64] = std.arena.ref.get[Ref[i64]](let cell)
            let n: i64 = std.arena.ref.get[i64](let x)
            ret n
        }";
        let got = codes(&src.replace("ARENA", "b"));
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E414", 8)]
        );
        // A reference into the destination's own arena may be stored.
        assert!(codes(&src.replace("ARENA", "a")).is_empty());
    }

    #[test]
    fn a_value_argument_has_its_parameters_type() {
        let got = codes(
            "fn g(let o: i64) -> i64 {
            ret o
        }
        fn h(let o: Option[i64]) -> i64 {
            ret 0
        }
        fn id[T: Type](let x: T) -> T {
            ret x
        }
        fn f() -> Unit {
            let s: Str = \"s\"
            let a: i64 = g(let s)
            let b: i64 = h(let 2)
            let c: i64 = id[i64](let s)
            let d: i64 = g(let 7)
            let e: i64 = id[i64](let 8)
            ret ()
        }",
        );
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E201", 13), ("E201", 14), ("E201", 15)]
        );
    }

    #[test]
    fn an_arena_call_takes_a_string_literal_at_cstr() {
        let got = codes(
            "fn f(let a: Arena) -> Unit {
            let r: Ref[CStr] = std.arena.alloc[CStr](let a, sink \"abc\")
            let s: CStr = \"abc\"
            let q: Ref[CStr] = std.arena.alloc[CStr](let a, sink s)
            let n: Ref[i64] = std.arena.alloc[i64](let a, sink \"abc\")
            ret ()
        }",
        );
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E201", 6)]
        );
    }

    #[test]
    fn arena_calls_require_canonical_argument_and_result_types() {
        let got = codes(
            "fn f(let a: Arena, let r: Ref[i64]) -> Unit {
            let x: Ref[i64] = std.arena.alloc[i64](let a, sink 1)
            let n: i64 = std.arena.ref.get[i64](let x)
            std.arena.ref.set[i64](let r, sink n)
            let wrong_result: bool = std.arena.ref.get[i64](let r)
            std.arena.ref.set[i64](let r, sink true)
            ret ()
        }",
        );
        assert_eq!(
            got.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
            ["E201", "E201"]
        );
    }

    #[test]
    fn a_match_covers_a_variant_only_when_its_payload_patterns_do() {
        // R606, #3947: `A { x: 1 }` leaves `A { x: 2 }` unmatched.
        let m = |arms: &str| {
            let got = codes(&format!(
                "sum S {{ A {{ x: i64 }}, B }}
                fn f(let s: S) -> i64 {{
                    jp k(let a: i64) {{ ret a }}
                    match s {{
                        {arms}
                    }}
                }}"
            ));
            got.into_iter().map(|d| d.0).collect::<Vec<_>>()
        };
        assert_eq!(
            m("A { x: 1 } => { jump k(0) }\n B => { jump k(1) }"),
            ["E503"]
        );
        assert!(m("A { x: n } => { jump k(n) }\n B => { jump k(1) }").is_empty());
        assert!(
            m("A { x: 1 } => { jump k(0) }\n A { x: n } => { jump k(n) }\n B => { jump k(1) }")
                .is_empty()
        );
        assert!(m("A { x: 1 } => { jump k(0) }\n _ => { jump k(1) }").is_empty());
        let t = |arms: &str| {
            let got = codes(&format!(
                "sum P {{ Yes {{ v: i64 }}, No }}
                sum T {{ C {{ p: P }}, D }}
                fn f(let t: T) -> i64 {{
                    jp k(let a: i64) {{ ret a }}
                    match t {{
                        {arms}
                    }}
                }}"
            ));
            got.into_iter().map(|d| d.0).collect::<Vec<_>>()
        };
        // Two arms that split a nested sum cover it together.
        assert!(t("C { p: Yes { v: v } } => { jump k(v) }\n C { p: No } => { jump k(0) }\n D => { jump k(1) }").is_empty());
        assert_eq!(
            t("C { p: No } => { jump k(0) }\n D => { jump k(1) }"),
            ["E503"]
        );
    }

    fn codes(body: &str) -> Vec<(String, u32, u32)> {
        let src = format!("module t\n{body}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        check("t.yir", &src, &m.unwrap())
            .into_iter()
            .map(|d| (d.code, d.span.line, d.span.col))
            .collect()
    }

    #[test]
    fn a_local_fn_named_like_an_intrinsic_keeps_its_own_conventions() {
        let got = codes(
            "fn f(let add_checked_i64: Fn(sink i64, sink i64) -> i64) -> i64 {
    let r: i64 = add_checked_i64(sink 1, sink 2)
    ret r
}",
        );
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_module_fn_named_like_an_intrinsic_keeps_its_own_conventions() {
        let got = codes(
            "fn add_checked_i64(sink a: i64, sink b: i64) -> i64 {
    ret a
}

fn f() -> i64 {
    let r: i64 = add_checked_i64(sink 1, sink 2)
    ret r
}",
        );
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn closure_aliases_keep_restricted_captures() {
        for op in ["copy", "move"] {
            let src = format!(
                "fn f(cap fs: Fs) -> Fn() -> Unit {{
    let read: Fn() -> Unit = fn [let fs]() -> Unit {{
        ret ()
    }}
    let alias: Fn() -> Unit = {op} read
    ret alias
}}
"
            );
            assert!(
                codes(&src)
                    .iter()
                    .any(|(code, line, _)| code == "E306" && *line == 3)
            );
        }
    }

    #[test]
    fn leaving_a_handler_restores_the_capability_binding() {
        let src = "fn f(cap io: Io) -> Unit {
    with io = io {
        std.io.print(cap io, let \"inside\")
    }
    std.io.print(cap io, let \"after\")
    ret ()
}
";
        assert!(codes(src).is_empty(), "{:?}", codes(src));
    }

    #[test]
    fn filesystem_calls_require_the_receiver_and_value_arguments() {
        let src = "fn f(cap fs: Fs) -> Unit {
    std.fs.read(let \"fixture\")
    std.fs.read(cap fs)
    ret ()
}
";
        let got = codes(src);
        assert!(
            got.iter().any(|(c, l, _)| c == "E301" && *l == 3),
            "{got:?}"
        );
        assert!(
            got.iter().any(|(c, l, _)| c == "E202" && *l == 4),
            "{got:?}"
        );
    }

    #[test]
    fn foreign_calls_require_the_declared_library_capability() {
        let src = "unsafe extern \"C\" lib fixture link \"fixture\" {
    unsafe fn f(x: i32) -> i32
}
fn caller(cap lib: Fixture, cap other: Io) -> Unit {
    f(cap lib, let 1)
    f(cap other, let 1)
    f(let 1)
    ret ()
}
";
        let got = codes(src);
        assert!(
            got.iter().any(|(c, l, _)| c == "E201" && *l == 7),
            "{got:?}"
        );
        assert!(
            got.iter().any(|(c, l, _)| c == "E301" && *l == 8),
            "{got:?}"
        );
        assert!(
            !got.iter().any(|(c, l, _)| c == "E201" && *l == 6),
            "{got:?}"
        );
    }

    #[test]
    fn capability_calls_check_the_declared_trait() {
        let src = r#"fn display(cap output: Io) -> Unit {
    std.io.print(cap output, let "ok")
    ret ()
}
fn caller(cap io: Rand) -> Unit {
    display(cap io)
    std.io.print(cap io, let "ok")
    ret ()
}
"#;
        let got: Vec<_> = codes(src)
            .into_iter()
            .map(|(code, line, _)| (code, line))
            .collect();
        assert_eq!(got, [("E201".into(), 7), ("E201".into(), 8)]);
        assert!(codes(&src.replace("cap io: Rand", "cap io: Io")).is_empty());
    }

    #[test]
    fn dyn_needs_a_dyn_target_and_an_object_safe_trait() {
        let src = "record P { x: i64 }
                   trait Mk {
    fn mk(let self: Self) -> Self
}
                   fn f(sink p: P, sink q: P) -> Unit {
    let d: dyn Mk = dyn move p
                       let n: P = dyn move q
    ret ()
}
";
        let got: Vec<_> = codes(src).into_iter().map(|(c, l, _)| (c, l)).collect();
        assert_eq!(got, [("E333".into(), 7), ("E201".into(), 8)]);
    }

    #[test]
    fn an_example_panic_kind_outside_the_list_is_e620() {
        // RFC 0128 D1, D5 in Yan Core (#2681 item 5): the kind is checked against 8.3.
        let src = "fn f(let x: i64) -> i64\n    example f(let 0) panics contract\n    example f(let 1) panics nope \"x\"\n{\n    ret x\n}\n";
        assert_eq!(codes(src), [("E620".into(), 4, 29)]);
    }

    #[test]
    fn a_lazy_item_is_checked_and_its_reads_resolve() {
        // RFC 0139 D3: the item is checked (`top_level`), and a read is a view of its value.
        let src = "fn table() -> i64 {\n    ret 1\n}\n\
                   lazy t.TABLE: i64 = t.table\n\
                   fn f() -> i64 {\n    let v: View[i64] = t.TABLE()\n    ret 0\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_string_literal_binds_at_str_or_cstr_only() {
        // `c"..."` lowers to Yan Core's one string literal, bound at `CStr` (12.1, #2823).
        let src = "fn f() -> Unit {\n    let s: CStr = \"abc\"\n    let t: Str = \"abc\"\n    let n: i64 = \"abc\"\n    ret ()\n}\n";
        assert_eq!(codes(src), [("E201".into(), 5, 18)]);
    }

    #[test]
    fn a_map_key_or_set_element_that_holds_a_float_is_e221() {
        // Floats are not `Hash` (7.7, R344), nor is a type holding one (#2894 item 1).
        let src = "record K { x: f64 }\n\
                   record J { n: i64 }\n\
                   newtype W = f32\n\
                   fn f(let m: Map[W, i64]) -> Unit {\n\
                   \x20   let d: Map[f64, i64] = std.dict.new[f64, i64]()\n\
                   \x20   let s: Set[Tuple(i64, f32)] = std.set.new[Tuple(i64, f32)]()\n\
                   \x20   let k: Map[K, List[Set[Option[f16]]]] = std.dict.new[K, List[Set[Option[f16]]]]()\n\
                   \x20   let ok: Map[J, f64] = std.dict.new[J, f64]()\n\
                   \x20   let o: SortedMap[f64, i64] = std.sorted_dict.new[f64, i64]()\n\
                   \x20   ret ()\n}\n";
        let got: Vec<_> = codes(src).into_iter().filter(|c| c.0 == "E221").collect();
        let at = |l: u32, c: u32| ("E221".to_string(), l, c);
        assert_eq!(got, [at(5, 4), at(6, 5), at(7, 5), at(8, 5), at(8, 5)]);
    }

    #[test]
    fn ret_is_checked_against_the_innermost_result_type() {
        let src = "fn f(let b: bool) -> i64 {\n    ret b\n}\n\
                   fn g(let x: i64) -> Unit {\n    let h: Fn(let i64) -> i64 = fn [] (let y: i64) -> i64 {\n        ret y\n    }\n    ret ()\n}\n";
        assert_eq!(codes(src), [("E201".into(), 3, 9)]);
    }

    #[test]
    fn a_call_of_a_once_value_consumes_it() {
        // R815: calling a `once` value moves it, so a second call is E401; one call is fine.
        let once = "fn twice(let f: once Fn(let i64) -> i64) -> i64 {\n    let a: i64 = f(let 1)\n\
                    \x20   let b: i64 = f(let 2)\n    ret b\n}\n";
        assert_eq!(codes(once), [("E401".into(), 4, 18)]);
        let plain = once.replace("once Fn", "Fn");
        assert_eq!(codes(&plain), []);
    }

    #[test]
    fn a_closure_that_consumes_a_capture_is_marked_once() {
        // R816: a literal whose body consumes a capture is E327 unless marked `once`, with a fix
        // that marks it; a `once` literal is called once, and a second call is E401.
        let plain = "fn give(sink s: Str) -> Str {\n    let f: Fn() -> Str = fn [sink s]() -> Str {\n\
                     \x20       ret s\n    }\n    let a: Str = f()\n    ret a\n}\n";
        assert_eq!(codes(plain), [("E327".into(), 3, 26)]);
        let src = format!("module t\n{plain}");
        let d = check("t.yir", &src, &yan_core::parse("t.yir", &src).0.unwrap());
        assert_eq!(d[0].labels[0].span.line, 4, "{d:?}");
        let edits = &d[0].fixes[0]["edits"];
        assert_eq!(edits[0]["text"], "once fn", "{d:?}");
        assert_eq!(
            (edits[1]["span"]["col"].as_u64(), &edits[1]["text"]),
            (Some(12), &"once Fn".into())
        );
        let once = plain.replace(
            "let f: Fn() -> Str = fn",
            "let f: once Fn() -> Str = once fn",
        );
        assert_eq!(codes(&once), []);
        let twice = once.replace("    ret a\n", "    let b: Str = f()\n    ret b\n");
        assert_eq!(codes(&twice), [("E401".into(), 7, 18)]);
        // a `let` capture of a `let` parameter is the closure's copy: returning it consumes it
        let copied = plain
            .replace("give(sink s", "give(let s")
            .replace("[sink s]", "[let s]");
        assert_eq!(codes(&copied), [("E327".into(), 3, 26)]);
        // a move the body cannot reach consumes nothing
        let unreached = plain.replace(
            "        ret s\n",
            "        let t: Str = \"t\"\n        ret t\n        ret s\n",
        );
        assert!(
            !codes(&unreached).iter().any(|(c, ..)| c == "E327"),
            "{:?}",
            codes(&unreached)
        );
        // reading a capture consumes nothing
        let reads = "fn keep(let s: Str) -> i64 {\n    let f: Fn() -> i64 = fn [let s]() -> i64 {\n\
                     \x20       let v: StrView = std.text.view(let s)\n\
                     \x20       let n: i64 = std.str_slices.char_count(let v)\n        ret n\n    }\n\
                     \x20   let a: i64 = f()\n    ret a\n}\n";
        assert_eq!(codes(reads), []);
    }

    #[test]
    fn a_copy_of_a_linear_place_or_var_closure_is_e428() {
        // R1483: a list item, a tuple part, `widen copy` and a `var` closure that owns one.
        let head =
            "@linear\nrecord Handle { fd: i64 }\nfn close(sink h: Handle) -> i64 {\n    ret 0\n}\n";
        let item = format!(
            "{head}fn f(let xs: List[Handle]) -> i64 {{\n    let k: Handle = copy xs[0]\n\
             \x20   let a: i64 = close(sink k)\n    ret a\n}}\n"
        );
        assert_eq!(codes(&item), [("E428".into(), 8, 21)]);
        let part = format!(
            "{head}fn f(let t: Tuple(Handle, i64)) -> i64 {{\n    let k: Handle = copy t._0\n\
             \x20   let a: i64 = close(sink k)\n    ret a\n}}\n"
        );
        assert_eq!(codes(&part), [("E428".into(), 8, 21)]);
        let widened = format!(
            "{head}fn f() -> i64 {{\n    let h: Handle = Handle {{ fd: 3 }}\n\
             \x20   let k: Handle = widen copy h\n    let a: i64 = close(sink h)\n\
             \x20   let b: i64 = close(sink k)\n    ret 0\n}}\n"
        );
        assert_eq!(codes(&widened), [("E428".into(), 9, 21)]);
        let var = format!(
            "{head}fn f() -> i64 {{\n    let h: Handle = Handle {{ fd: 3 }}\n\
             \x20   var g: once Fn() -> i64 = once fn [sink h]() -> i64 {{\n\
             \x20       let n: i64 = close(sink h)\n        ret n\n    }}\n\
             \x20   let k: once Fn() -> i64 = copy g\n    let a: i64 = g()\n\
             \x20   let b: i64 = k()\n    ret 0\n}}\n"
        );
        assert_eq!(codes(&var), [("E428".into(), 13, 31)]);
        let plain = format!(
            "{head}fn f(let xs: List[i64]) -> i64 {{\n    let k: i64 = copy xs[0]\n    ret k\n}}\n"
        );
        assert_eq!(codes(&plain), []);
    }

    #[test]
    fn a_closure_holding_a_linear_capture_is_called_exactly_once() {
        // R816: a closure that takes a `@linear` value by `sink` is `@linear` and `once`.
        let head = "@linear\nrecord Handle { fd: i64 }\nfn close(sink h: Handle) -> i64 {\n    ret 0\n}\n\
                    fn f() -> i64 {\n    let h: Handle = Handle { fd: 3 }\n\
                    \x20   let g: once Fn() -> i64 = once fn [sink h]() -> i64 {\n\
                    \x20       let n: i64 = close(sink h)\n        ret n\n    }\n";
        let once = format!("{head}    let n: i64 = g()\n    ret n\n}}\n");
        assert_eq!(codes(&once), []);
        let never = format!("{head}    ret 0\n}}\n");
        assert_eq!(codes(&never), [("E412".into(), 9, 9)]);
        let twice = format!("{head}    let n: i64 = g()\n    let m: i64 = g()\n    ret m\n}}\n");
        assert_eq!(codes(&twice), [("E401".into(), 14, 18)]);
        // a `let` capture copies the value (4.6), which a `@linear` value refuses (R1483)
        let reads = "@linear\nrecord Handle { fd: i64 }\nfn close(sink h: Handle) -> i64 {\n    ret 0\n}\n\
                     fn f() -> i64 {\n    let h: Handle = Handle { fd: 3 }\n\
                     \x20   let g: Fn() -> i64 = fn [let h]() -> i64 {\n        ret 1\n    }\n\
                     \x20   let n: i64 = close(sink h)\n    ret n\n}\n";
        assert_eq!(codes(reads), [("E428".into(), 9, 30)]);
        // a `var` given a plain closure after the call holds nothing linear
        let replaced = format!(
            "{}    let n: i64 = g()\n    g = once fn []() -> i64 {{\n        ret 0\n    }}\n    ret n\n}}\n",
            head.replace("let g:", "var g:")
        );
        assert_eq!(codes(&replaced), []);
        // the obligation is the value's: a `var`, a move, a nested capture, an assignment and
        // a discard each carry it (#3926)
        let var_never = format!("{}    ret 0\n}}\n", head.replace("let g:", "var g:"));
        assert_eq!(codes(&var_never), [("E412".into(), 9, 9)]);
        let moved =
            |tail: &str| format!("{head}    let alias: once Fn() -> i64 = move g\n{tail}}}\n");
        assert_eq!(codes(&moved("    ret 0\n")), [("E412".into(), 13, 9)]);
        assert_eq!(codes(&moved("    let n: i64 = alias()\n    ret n\n")), []);
        let nested = format!(
            "{head}    let o: once Fn() -> i64 = once fn [sink g]() -> i64 {{\n\
             \x20       let n: i64 = g()\n        ret n\n    }}\n    ret 0\n}}\n"
        );
        assert_eq!(codes(&nested), [("E412".into(), 13, 9)]);
        let assigned = "@linear\nrecord Handle { fd: i64 }\nfn close(sink h: Handle) -> i64 {\n    ret 0\n}\n\
                        fn f() -> i64 {\n    let h: Handle = Handle { fd: 3 }\n\
                        \x20   var g: once Fn() -> i64 = once fn []() -> i64 {\n        ret 0\n    }\n\
                        \x20   g = once fn [sink h]() -> i64 {\n\
                        \x20       let n: i64 = close(sink h)\n        ret n\n    }\n    ret 0\n}\n";
        assert_eq!(codes(assigned), [("E412".into(), 9, 9)]);
        let discarded = format!("{}    ret 0\n}}\n", head.replace("let g:", "let _:"));
        assert_eq!(codes(&discarded), [("E412".into(), 9, 9)]);
    }

    #[test]
    fn a_once_literal_where_a_plain_one_is_expected_is_e328() {
        let src = "fn give(sink s: Str) -> Str {\n    let f: Fn() -> Str = once fn [sink s]() -> Str {\n\
                   \x20       ret s\n    }\n    let a: Str = f()\n    ret a\n}\n";
        assert_eq!(codes(src), [("E328".into(), 3, 26)]);
    }

    #[test]
    fn a_once_value_where_a_plain_one_is_expected_is_e328() {
        // R815: `par` below plain below `once`, so a plain closure passes as `once` and not back.
        let src = "fn plain(let g: Fn(let i64) -> i64) -> i64 {\n    let r: i64 = g(let 1)\n    ret r\n}\n\
                   fn pass(let f: once Fn(let i64) -> i64) -> i64 {\n    let r: i64 = plain(let f)\n    ret r\n}\n";
        assert_eq!(codes(src), [("E328".into(), 7, 28)]);
        let up = src
            .replace("plain(let g: Fn", "plain(let g: once Fn")
            .replace("pass(let f: once Fn", "pass(let f: Fn");
        assert_eq!(codes(&up), []);
        let bound = "fn bind(let f: once Fn(let i64) -> i64) -> i64 {\n    let g: Fn(let i64) -> i64 = f\n    ret 0\n}\n";
        assert_eq!(codes(bound), [("E328".into(), 3, 33)]);
    }

    #[test]
    fn a_once_kind_is_checked_through_parameters_and_results() {
        // R815: a function type's parameters are contravariant and its result covariant, so a
        // function taking a plain function cannot stand where one taking a `once` is expected.
        let src = "fn twice(let g: Fn() -> i64) -> i64 {\n    let a: i64 = g()\n    ret a\n}\n\
                   fn apply(let h: Fn(let once Fn() -> i64) -> i64) -> i64 {\n    ret 0\n}\n\
                   fn main() -> i64 {\n    let t: Fn(let Fn() -> i64) -> i64 = twice\n\
                   \x20   let r: i64 = apply(let t)\n    ret r\n}\n";
        assert_eq!(codes(src), [("E328".into(), 11, 28)]);
        let wider = src
            .replace("twice(let g: Fn", "twice(let g: once Fn")
            .replace(
                "let t: Fn(let Fn() -> i64)",
                "let t: Fn(let once Fn() -> i64)",
            );
        assert_eq!(codes(&wider), []);
        // A result: a function returning a `once` function where one returning a plain one is
        // expected, and not the other way.
        let ret = "fn use_it(let m: Fn() -> Fn() -> i64) -> i64 {\n    ret 0\n}\n\
                   fn pass(let m: Fn() -> once Fn() -> i64) -> i64 {\n\
                   \x20   let r: i64 = use_it(let m)\n    ret r\n}\n";
        assert_eq!(codes(ret), [("E328".into(), 6, 29)]);
        let up = ret
            .replace("use_it(let m: Fn() -> Fn", "use_it(let m: Fn() -> once Fn")
            .replace("pass(let m: Fn() -> once Fn", "pass(let m: Fn() -> Fn");
        assert_eq!(codes(&up), []);
    }

    #[test]
    fn a_once_kind_is_checked_for_closure_literals_and_record_fields() {
        // R815 at a binding: a closure literal's declared type, and a field's type, by kind.
        let lit = "fn main() -> i64 {\n    let t: Fn(let once Fn() -> i64) -> i64 = fn [](let g: Fn() -> i64) -> i64 {\n\
                   \x20       let a: i64 = g()\n        ret a\n    }\n    ret 0\n}\n";
        assert_eq!(codes(lit).len(), 1);
        assert_eq!(codes(lit)[0].0, "E328");
        let fine = lit.replace("(let g: Fn() -> i64)", "(let g: once Fn() -> i64)");
        assert_eq!(codes(&fine), []);
        let field = "record R {\n    f: once Fn() -> i64\n}\n\
                     fn take(sink r: R) -> i64 {\n    let g: Fn() -> i64 = r.f\n    ret 0\n}\n";
        assert_eq!(codes(field).len(), 1);
        assert_eq!(codes(field)[0].0, "E328");
        let plain = field.replace("f: once Fn", "f: Fn");
        assert_eq!(codes(&plain), []);
    }

    #[test]
    fn a_once_value_meets_a_std_parameter_by_its_kind() {
        // R815, R816: std's at-most-once parameters are `once`; its other function parameters
        // are plain, so a `once` value passed to one is E328.
        let src = "fn init(let o: Once[i64], let f: once Fn() -> i64) -> i64 {\n\
                   \x20   let r: i64 = std.sync.once.get_or_init[i64](let o, let f)\n    ret r\n}\n";
        assert_eq!(codes(src), []);
        let lazy = "fn make(let f: once Fn() -> i64) -> Lazy[i64] {\n\
                    \x20   let l: Lazy[i64] = std.sync.lazy.Lazy[i64](sink f)\n    ret l\n}\n";
        assert_eq!(codes(lazy), []);
        let plain = "fn any(let it: Iter[i64], let p: once Fn(let i64) -> bool) -> bool {\n\
                     \x20   let r: bool = std.iter.ops.any[i64](let it, let p)\n    ret r\n}\n";
        assert_eq!(codes(plain), [("E328".into(), 3, 53)]);
        // A literal is no function value, whether the parameter is a `Callable` or a type
        // parameter at a function type.
        let literal = "fn add(inout xs: List[Fn() -> i64]) -> Unit {\n\
                       \x20   std.list.append[Fn() -> i64](inout xs, sink 1)\n    ret ()\n}\n";
        assert_eq!(codes(literal).first().map(|c| c.0.as_str()), Some("E201"));
    }

    #[test]
    fn a_move_in_a_diverging_branch_does_not_leak() {
        let src = "fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(let c: bool, sink xs: List[i64]) -> i64 {\n    if c {\n        let n: i64 = keep(sink xs)\n        ret n\n    }\n\
                   \x20   let m: i64 = keep(sink xs)\n    ret m\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_move_in_one_branch_is_seen_after_the_if() {
        let src = "fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(let c: bool, sink xs: List[i64]) -> i64 {\n    if c {\n        let n: i64 = keep(sink xs)\n    }\n\
                   \x20   let m: i64 = keep(sink xs)\n    ret m\n}\n";
        assert_eq!(codes(src), [("E401".into(), 9, 28)]);
    }

    #[test]
    fn a_discarded_place_is_read_not_moved() {
        // #2694 (4.2): `let _ = xs` and the statement `xs` read `xs` and move nothing, so a later
        // `sink` of it is no E401; reading it after a move still is.
        let src = "fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(sink xs: List[i64]) -> i64 {\n    let _: List[i64] = xs\n    xs\n\
                   \x20   let a: i64 = keep(sink xs)\n    let _: List[i64] = xs\n    ret a\n}\n";
        assert_eq!(codes(src), [("E401".into(), 9, 24)]);
    }

    #[test]
    fn numeric_literals_require_numeric_destinations() {
        for (ty, literal) in [
            ("List[i64]", "1"),
            ("Option[f64]", "1.0"),
            ("Tuple(i64, i64)", "1"),
        ] {
            let src = format!("fn f() -> Unit {{\n    let x: {ty} = {literal}\n    ret ()\n}}\n");
            let got = codes(&src);
            assert_eq!(
                got.iter()
                    .map(|(code, ..)| code.as_str())
                    .collect::<Vec<_>>(),
                ["E201"]
            );
        }
        assert!(codes("fn f() -> f64 {\n    let x: u7 = 1\n    ret 2\n}\n").is_empty());
    }

    #[test]
    fn consuming_aliases_are_checked_per_occurrence() {
        let src = "record Pair { a: Str, b: Str }\n\
            fn f(sink x: Pair) -> Pair {\n    let a: Str = x.a\n    let b: Str = x.SELECT\n\
            \x20   let y: Pair = Pair { a: a, b: b }\n    ret y\n}\n";
        assert!(codes(&src.replace("SELECT", "b")).is_empty());
        let got = codes(&src.replace("SELECT", "a"));
        assert_eq!(
            got.iter()
                .map(|(code, ..)| code.as_str())
                .collect::<Vec<_>>(),
            ["E401"]
        );
    }

    #[test]
    fn a_copy_bound_from_a_tuple_is_no_partial_move() {
        // A `bool` bound out of an owned tuple is a value: using it twice moves nothing. A
        // `Str` bound the same way is a part of the tuple, so moving it twice is E401.
        let src = "fn f(sink p: Tuple(Str, bool)) -> Tuple(bool, bool) {\n    match p {\n\
                   \x20       (s, n) => {\n            let q: Tuple(bool, bool) = (n, n)\n\
                   \x20           ret q\n        }\n    }\n}\n";
        assert_eq!(codes(src), []);
        let moved = "fn f(sink p: Tuple(Str, bool)) -> Tuple(Str, Str) {\n    match p {\n\
                   \x20       (s, n) => {\n            let q: Tuple(Str, Str) = (s, s)\n\
                   \x20           ret q\n        }\n    }\n}\n";
        assert_eq!(
            codes(moved)
                .iter()
                .map(|d| d.0.as_str())
                .collect::<Vec<_>>(),
            ["E401"]
        );
    }

    #[test]
    fn a_view_of_a_part_moved_since_it_was_taken_is_e401() {
        // #1758: `B(a: h.xs, b: A(xs: h.xs))` takes both views before either moves.
        let src = "record A { xs: List[i64] }\nrecord B { a: List[i64], b: A }\n\
                   fn f(sink h: A) -> B {\n    let t1: List[i64] = h.xs\n    let t2: List[i64] = h.xs\n\
                   \x20   let t3: A = A { xs: t2 }\n    let r: B = B { a: t1, b: t3 }\n    ret r\n}\n";
        assert_eq!(codes(src), [("E401".into(), 8, 5)]);
    }

    #[test]
    fn use_after_move_labels_the_move() {
        let src = "module t\nfn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(sink xs: List[i64]) -> i64 {\n    let a: i64 = keep(sink xs)\n    let b: i64 = keep(sink xs)\n    ret b\n}\n";
        let (m, _) = yan_core::parse("t.yir", src);
        let d = check("t.yir", src, &m.unwrap());
        assert_eq!(d[0].code, "E401");
        assert_eq!(
            (d[0].labels[0].text.as_str(), d[0].labels[0].span.line),
            ("moved", 6)
        );
    }

    #[test]
    fn a_move_in_one_par_branch_reaches_a_read_in_any_sibling() {
        // #4239: branches run in any order or at once (9.2), so a later branch's move reaches an
        // earlier branch's read; a branch's own read before its own move, and reads in two
        // branches, are not use after move.
        let head = "record A { xs: List[i64], n: i64 }\n\
                    fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                    fn look(let xs: List[i64]) -> i64 {\n    ret 0\n}\n";
        let f = |par: &str, body: &str| {
            codes(&format!(
                "{head}fn f(sink xs: List[i64], sink ys: List[i64], sink h: A) -> Unit {{\n    {par} {{\n{body}    }}\n    ret ()\n}}\n"
            ))
        };
        let read = "        { let a: i64 = look(let xs) }\n";
        let take = "        { let b: i64 = keep(sink xs) }\n";
        assert_eq!(
            f("par concurrent", &format!("{read}{take}")),
            [("E401".into(), 11, 33)]
        );
        assert_eq!(
            f("par", &format!("{read}{take}")),
            [("E401".into(), 11, 33)]
        );
        assert_eq!(
            f("par", &format!("{take}{read}")),
            [("E401".into(), 12, 33)]
        );
        // A part moved in one branch and the whole read in another.
        let part = "        { let t: List[i64] = h.xs\n          let b: i64 = keep(sink t) }\n";
        let whole = "        { let n: i64 = h.n\n          let u: List[i64] = h.xs }\n";
        let got = f("par", &format!("{whole}{part}"));
        assert_eq!(
            got.iter().map(|d| d.0.as_str()).collect::<Vec<_>>(),
            ["E401"]
        );
        let alone = "        { let a: i64 = look(let xs)\n          let b: i64 = keep(sink xs) }\n\
                     \x20       { let c: i64 = look(let ys) }\n        { let d: i64 = look(let ys) }\n";
        assert!(f("par", alone).is_empty(), "{:?}", f("par", alone));
    }

    #[test]
    fn match_arms_binding_one_name_are_checked_separately() {
        let src = "@linear\nrecord Handle { fd: i64 }\n\
                   sum Found { Hit { next: Handle }, Miss { next: Handle } }\n\
                   fn close(sink h: Handle) -> i64 {\n    ret 0\n}\n\
                   fn f(sink s: Found) -> i64 {\n    match s {\n\
                   \x20       Hit { next: ep } => { let n: i64 = close(sink ep)\n            ret n }\n\
                   \x20       Miss { next: ep } => { ret 0 }\n    }\n}\n";
        assert_eq!(codes(src), [("E412".into(), 9, 5)]);
    }

    const GENERIC: &str = "@linear\nrecord Handle { fd: i64 }\n\
                   sum Slot[T: Type] { Full { v: T }, Empty }\n\
                   fn close(sink h: Handle) -> i64 {\n    ret 0\n}\n";

    #[test]
    fn a_generic_sum_instance_is_linear_when_its_field_is() {
        let src = format!(
            "{GENERIC}fn f(sink s: Slot[Handle]) -> i64 {{\n    match s {{\n\
             \x20       Full {{ v: h }} => {{ ret 0 }}\n\
             \x20       Empty => {{ ret 0 }}\n    }}\n}}\n"
        );
        assert_eq!(codes(&src), [("E412".into(), 9, 5)]);
    }

    #[test]
    fn a_generic_sum_instance_of_a_copy_type_is_not_linear() {
        let src = format!(
            "{GENERIC}fn f(sink s: Slot[i64]) -> i64 {{\n    match s {{\n\
             \x20       Full {{ v: n }} => {{ ret n }}\n\
             \x20       Empty => {{ ret 0 }}\n    }}\n}}\n"
        );
        assert_eq!(codes(&src), []);
    }

    /// A sum whose field grows its own argument (`G[T]` holding `G[List[T]]`) meets a new
    /// instance at every level; the walk ends, and an instance is linear where its field is
    /// (#4267).
    #[test]
    fn a_sum_that_grows_its_argument_ends_the_linear_walk() {
        let g = "sum G[T: Type] { Leaf { v: T }, Node { g: G[List[T]] } }\n";
        let at = |arg: &str| {
            format!(
                "{GENERIC}{g}fn f(sink s: G[{arg}]) -> i64 {{\n    match s {{\n\
                 \x20       Leaf {{ v: h }} => {{ ret 0 }}\n\
                 \x20       Node {{ g: n }} => {{ ret 0 }}\n    }}\n}}\n"
            )
        };
        assert_eq!(codes(&at("i64")), []);
        assert_eq!(codes(&at("Handle")), [("E412".into(), 10, 5)]);
    }

    const HANDLE: &str =
        "@linear\nrecord H { fd: i64 }\nfn close(sink h: H) -> i64 {\n    ret 0\n}\n";

    #[test]
    fn a_linear_value_consumed_on_one_path_only_is_e412() {
        let src = format!(
            "{HANDLE}fn f(let c: bool) -> i64 {{\n    let h: H = H {{ fd: 1 }}\n    if c {{\n\
             \x20       let n: i64 = close(sink h)\n        ret n\n    }}\n    ret 0\n}}\n"
        );
        assert_eq!(codes(&src), [("E412".into(), 8, 9)]);
    }

    #[test]
    fn a_failing_path_does_not_leak_a_linear_value() {
        let src = format!(
            "{HANDLE}fn may(let x: i64) -> i64 fail i64 {{\n    ret x\n}}\n\
             fn f() -> i64 fail i64 {{\n    let h: H = H {{ fd: 1 }}\n    let a: i64 = may(let 1)?\n\
             \x20   let n: i64 = close(sink h)\n    ret n\n}}\n"
        );
        assert_eq!(codes(&src), []);
        let src = format!(
            "{HANDLE}fn f(let c: bool) -> i64 fail i64 {{\n    let h: H = H {{ fd: 1 }}\n\
             \x20   if c {{\n        fail 1\n    }}\n    let n: i64 = close(sink h)\n    ret n\n}}\n"
        );
        assert_eq!(codes(&src), []);
    }

    #[test]
    fn a_move_in_a_loop_is_seen_by_the_next_iteration() {
        let src = "fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(sink xs: List[i64]) -> i64 {\n    loop 'l {\n        let n: i64 = keep(sink xs)\n    }\n    ret 0\n}\n";
        assert_eq!(codes(src), [("E401".into(), 7, 32)]);
        let src = "fn keep(sink xs: List[i64]) -> i64 {\n    ret 0\n}\n\
                   fn f(sink xs: List[i64]) -> i64 {\n    loop 'l {\n        let n: i64 = keep(sink xs)\n        break 'l\n    }\n    ret 0\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_record_is_consumed_when_every_linear_field_is_taken_out() {
        let pair = format!(
            "{HANDLE}@linear\nrecord P {{ a: H, b: H }}\n\
             fn f(sink x: H, sink y: H) -> i64 {{\n    let p: P = P {{ a: x, b: y }}\n\
             \x20   let a: H = move p.a\n    let n: i64 = close(sink a)\n"
        );
        let both = format!(
            "{pair}    let b: H = move p.b\n    let m: i64 = close(sink b)\n    ret m\n}}\n"
        );
        assert_eq!(codes(&both), []);
        let one = format!("{pair}    ret n\n}}\n");
        let src = format!("module t\n{one}");
        let (m, _) = yan_core::parse("t.yir", &src);
        let d = check("t.yir", &src, &m.unwrap());
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].code, "E412");
        assert!(
            d[0].message.ends_with("`b` not taken out of it"),
            "{}",
            d[0].message
        );
    }

    #[test]
    fn scalars_are_copied_not_moved() {
        let src = "fn eat(sink x: i64) -> i64 {\n    ret x\n}\n\
                   fn f(sink x: i64) -> i64 {\n    let a: i64 = eat(sink x)\n    let b: i64 = eat(sink x)\n    ret b\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn recursion_without_contracts_needs_no_decreases() {
        let src = "fn a(let n: i64) -> i64 {\n    let r: i64 = a(let n)\n    ret r\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_contract_passes_nothing_inout() {
        // A clause changes nothing, an `inout` parameter included (#3608).
        let src = "fn bump(inout n: i64) -> bool {\n    ret true\n}\n\
                   fn f(let x: i64, inout y: i64) -> i64\n    requires bump(inout x)\n    ensures bump(inout y)\n{\n    ret x\n}\n";
        assert_eq!(codes(src), [("E621".into(), 6, 19), ("E621".into(), 7, 18)]);
    }

    #[test]
    fn a_contract_passes_neither_an_underscore_parameter_nor_the_result_inout() {
        // A parameter named `_x` is no temporary, and `out` is not mutable (#3843).
        let src = "fn bump(inout n: i64) -> bool {\n    ret true\n}\n\
                   fn f(let _x: i64) -> i64\n    requires bump(inout _x)\n    ensures bump(inout out)\n{\n    ret _x\n}\n";
        assert_eq!(codes(src), [("E621".into(), 6, 19), ("E621".into(), 7, 18)]);
    }

    #[test]
    fn mutual_recursion_needs_decreases() {
        let src = "fn a(let n: i64) -> i64\n    requires true\n{\n    let r: i64 = b(let n)\n    ret r\n}\n\
                   fn b(let n: i64) -> i64 {\n    let r: i64 = a(let n)\n    ret r\n}\n";
        let mut got = codes(src);
        got.sort();
        assert_eq!(got, [("E602".into(), 2, 4), ("E602".into(), 8, 4)]);
    }

    #[test]
    fn literal_kinds() {
        let src = "fn f() -> Unit {\n    let a: f64 = 1\n    let b: i64 = 1.5\n    let c: bool = 0\n    ret ()\n}\n";
        assert_eq!(codes(src), [("E201".into(), 4, 18), ("E201".into(), 5, 19)]);
    }

    #[test]
    fn storing_an_owned_local_in_a_tuple_moves_it() {
        let src = "fn f(sink d: Str) -> Str {\n    let p: Tuple(Str, i64) = (d, 1)\n    ret d\n}\n";
        assert_eq!(
            codes(src).iter().map(|c| c.0.as_str()).collect::<Vec<_>>(),
            ["E401"]
        );
    }

    #[test]
    fn a_jump_argument_that_is_an_owned_local_moves_it() {
        let src = "fn f(let c: bool, sink d: Str) -> Str {\n    jp k(sink v: Str) {\n        ret d\n    }\n\
                   \x20   if c {\n        jump k(\"a\")\n    }\n    jump k(d)\n}\n";
        assert_eq!(
            codes(src).iter().map(|c| c.0.as_str()).collect::<Vec<_>>(),
            ["E401"]
        );
    }

    #[test]
    fn a_par_whose_branches_jump_out_exports_nothing() {
        // #3148: what the branch binds ends with the `par`, so the read after it is E200; an
        // outer binding of the same name is in scope again, and a `par` that does not jump
        // out exports its branches' bindings.
        let head = "fn f(let y: Str) -> Unit {\n    jp k() {\n        ret ()\n    }\n    let c: bool = true\n";
        let jumps = "    par {\n        { let v: Str = y\n          if c { jump k() } }\n    }\n";
        let only = |src: &str, code: &str| {
            (codes(src).into_iter())
                .filter(|c| c.0 == code)
                .map(|c| c.1)
                .collect::<Vec<_>>()
        };
        assert_eq!(
            only(
                &format!(
                    "{head}{jumps}    let n: i64 = std.text.byte_len(let v)\n    ret ()\n}}\n"
                ),
                "E200"
            ),
            [11]
        );
        assert!(
            only(&format!("{head}    let v: Str = \"a\"\n{jumps}    let n: i64 = std.text.byte_len(let v)\n    ret ()\n}}\n"), "E200")
                .is_empty()
        );
        assert!(
            only(&format!("{head}    par {{\n        {{ let v: Str = y }}\n    }}\n    let n: i64 = std.text.byte_len(let v)\n    ret ()\n}}\n"), "E200")
                .is_empty()
        );
        assert!(
            only(&format!("{head}{jumps}    let v: Str = \"b\"\n    let n: i64 = std.text.byte_len(let v)\n    ret ()\n}}\n"), "E200")
                .is_empty()
        );
    }

    #[test]
    fn storing_a_borrowed_parameter_or_a_copy_value_moves_nothing() {
        let src = "fn f(let d: Str, let n: i64) -> i64 {\n    let p: Tuple(Str, i64) = (d, n)\n    let q: Tuple(Str, i64) = (d, n)\n    ret n\n}\n";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_returned_iterator_names_the_views_it_holds() {
        // `filter` keeps its iterator and its closure (R1335), and both hold `xs`.
        let src = "fn f(let xs: View[i64]) -> Iter[i64]FROM {
            let it: Iter[i64] = std.slices.iter[i64](let xs)
            let p: Fn(let i64) -> bool = fn [let xs](let i: i64) -> bool {
                let a: i64 = xs[0]
                let b: bool = lt_i64(let a, let i)
                ret b
            }
            let out: Iter[i64] = std.iter.ops.filter[i64](sink it, let p)
            ret out
        }";
        let got = codes(&src.replace("FROM", ""));
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E414", 10)]
        );
        assert_eq!(codes(&src.replace("FROM", " from xs")), []);
    }

    #[test]
    fn a_lazy_iterator_keeps_the_views_its_closure_captured() {
        let src = "fn f(let ys: List[i64]) -> i64 {
            var xs: List[i64] = std.list.new[i64]()
            std.list.append[i64](inout xs, sink 1)
            let v: View[i64] = std.list.view[i64](let xs)
            let it: Iter[i64] = std.list.iter[i64](let ys)
            let p: Fn(let i64) -> bool = fn [let v](let i: i64) -> bool {
                let a: i64 = v[0]
                let b: bool = lt_i64(let a, let i)
                ret b
            }
            let kept: Iter[i64] = std.iter.ops.filter[i64](sink it, let p)
            std.list.append[i64](inout xs, sink 2)
            let n: i64 = std.iter.ops.count[i64](let kept)
            ret n
        }";
        let got = codes(src);
        assert_eq!(
            got.iter().map(|d| (d.0.as_str(), d.1)).collect::<Vec<_>>(),
            [("E402", 13)]
        );
    }

    #[test]
    fn reinitializing_a_consumed_iterator_frees_nothing_its_adapter_holds() {
        let src = "fn f(let xs: View[i64]) -> i64 {
            var it: Iter[i64] = std.slices.iter[i64](let xs)
            let next: Iter[i64] = std.iter.ops.take[i64](sink it, let 1)
            it = std.slices.iter[i64](let xs)
            let a: i64 = std.iter.ops.count[i64](let next)
            let b: i64 = std.iter.ops.count[i64](let it)
            let c: i64 = add_checked_i64(let a, let b)
            ret c
        }";
        assert_eq!(codes(src), []);
    }

    /// #3823: a std call's result is its declaration's at the call's type arguments, checked
    /// against the binding as a function call's is.
    #[test]
    fn a_std_result_is_checked_against_its_binding() {
        let src = "fn main(cap io: Io) -> Unit {
    let t: Str = \"hello\"
    let u: i64 = std.text.view(let t)
    ret ()
}";
        assert_eq!(codes(src), [("E201".into(), 4, 18)]);
        let src = "fn main(cap io: Io) -> Unit {
    let t: Str = \"hello\"
    var xs: List[StrView] = std.list.new[StrView]()
    let v: StrView = std.text.view(let t)
    std.list.append[StrView](inout xs, sink v)
    let u: StrView = std.list.get[StrView](let xs, let 0)
    let w: i64 = std.list.get[StrView](let xs, let 0)
    ret ()
}";
        assert_eq!(codes(src), [("E201".into(), 7, 22), ("E201".into(), 8, 18)]);
    }

    /// #3824: a generic function's result is its declared result at the call's type
    /// arguments, checked against the binding.
    #[test]
    fn a_generic_result_is_checked_against_its_binding() {
        let src = "fn id[T: Type](let x: T) -> T {
    ret x
}

fn main(cap io: Io) -> Unit {
    let t: Str = \"a\"
    let u: i64 = id[Str](let t)
    ret ()
}";
        assert_eq!(codes(src), [("E201".into(), 8, 18)]);
        let src = "fn id[T: Type](let x: T) -> T {
    ret x
}

fn main(cap io: Io) -> Unit {
    let t: Str = \"a\"
    let u: Str = id[Str](let t)
    ret ()
}";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_well_typed_std_result_is_clean() {
        let src = "fn main(cap io: Io) -> Unit {
    let t: Str = \"hello\"
    var xs: List[StrView] = std.list.new[StrView]()
    let v: StrView = std.text.view(let t)
    std.list.append[StrView](inout xs, sink v)
    let n: i64 = std.list.len[StrView](let xs)
    let o: Option[StrView] = std.list.get[StrView](let xs, let 0)
    let d: Map[Str, i64] = std.dict.new[Str, i64]()
    let k: Option[i64] = std.dict.get[Str, i64](let d, let t)
    ret ()
}";
        assert_eq!(codes(src), []);
    }

    #[test]
    fn a_std_result_core_cannot_spell_is_not_compared() {
        // `get` at its type argument names `Option[i64]`, which is compared; without it the
        // call is E202 (3, #4600) and names no type, so its result stays unknown, as before
        // #3823, and its binding is not compared.
        let src = "fn main(cap io: Io) -> Unit {
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 1)
    let u: Option[i64] = std.list.get[i64](let xs, let 0)
    let v: Str = std.list.get(let xs, let 0)
    ret ()
}";
        assert_eq!(codes(src), [("E202".into(), 6, 18)]);
    }

    #[test]
    fn a_std_result_mismatch_spans_the_whole_call() {
        // The quote grows from the span, so a span of `std` alone quoted part of the line
        // (#3824 item 2).
        let src = "module t
fn main(cap io: Io) -> Unit {
    let t: Str = \"hello\"
    let u: i64 = std.text.view(let t)
    ret ()
}";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let got: Vec<_> = check("t.yir", src, &m.unwrap())
            .into_iter()
            .map(|d| {
                (
                    d.code,
                    d.span.line,
                    d.span.col,
                    d.span.end_line,
                    d.span.end_col,
                )
            })
            .collect();
        assert_eq!(got, [("E201".into(), 4, 18, 4, 38)]);
    }

    #[test]
    fn a_discarded_std_result_is_e312() {
        let src = "fn main(cap io: Io) -> Unit {
    let t: Str = \"hello\"
    std.text.view(let t)
    ret ()
}";
        assert_eq!(codes(src), [("E312".into(), 4, 5)]);
    }

    #[test]
    fn an_assigned_try_result_must_be_inspected() {
        let never = "fn f() -> i64 fail Str {
    ret 1
}
fn main(cap io: Io) -> Unit {
    var r: Result[i64, Str] = Ok { value: 0 }
    r = try f()
    ret ()
}";
        assert_eq!(codes(never), [("E311".into(), 7, 9)]);
        let read = "fn f() -> i64 fail Str {
    ret 1
}
fn main(cap io: Io) -> Unit {
    var r: Result[i64, Str] = Ok { value: 0 }
    r = try f()
    match r {
        Ok { value: v } => {}
        Err { error: e } => { std.io.print(cap io, let e) }
    }
    ret ()
}";
        assert_eq!(codes(read), []);
        let in_loop = "fn f() -> i64 fail Str {
    ret 1
}
fn main(cap io: Io) -> Unit {
    var r: Result[i64, Str] = Ok { value: 0 }
    var i: i64 = 0
    loop 'l {
        let c: bool = lt_i64(let i, let 3)
        if c {
        } else {
            break 'l
        }
        r = try f()
        i = add_checked_i64(let i, let 1)
    }
    match r {
        Ok { value: v } => {}
        Err { error: e } => { std.io.print(cap io, let e) }
    }
    ret ()
}";
        assert_eq!(codes(in_loop), []);
    }
}
