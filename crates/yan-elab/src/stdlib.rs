//! The std modules as the elaborator sees them (R474, R475): method signatures and the
//! non-generic Yan Agent bodies a module calls, read from yan-std's sources.

use std::collections::{HashMap, HashSet};
use std::sync::{LazyLock, OnceLock};

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::{Cx, Globals, R, Ty};

pub(crate) mod built_in;
mod shadow;
pub(crate) use shadow::{ACTOR_ERROR, EXPIRY, FULL, Shadow, TRANSPORT, bare, is_std_path};

pub(crate) struct Decl {
    pub module: &'static str,
    pub intrinsic: bool,
    /// An operation of a capability trait.
    pub cap: bool,
    pub def: j::FuncDef,
    /// `@preview("name")`: using it needs `preview = ["name"]` (20.6, E001).
    pub preview: Option<String>,
    /// `@concurrent` on a `sched` handler constructor: its result implements `Concurrent` (R1003).
    pub concurrent: bool,
}

pub(crate) struct Class {
    module: &'static str,
    class: j::Record,
    span: Span,
    wire: bool,
}

#[derive(Default)]
pub(crate) struct Std {
    /// By path, `std.<module>.<name>`; capability operations by `std.<module>.<op>`.
    fns: HashMap<String, Decl>,
    /// The paths in `fns` outside the prelude, by their last segment: the std methods a call
    /// of that name can reach.
    methods: HashMap<String, Vec<String>>,
    /// By bare name, or by full path `std.<module>.<name>` where another std module's class
    /// holds the bare name ([`std_key`]).
    classes: HashMap<String, Class>,
    pub(crate) caps: HashSet<String>,
    /// The `@output_only` capability traits (7.6, E316).
    pub(crate) output_only: HashSet<String>,
    /// Sum types by bare name, as classes.
    sums: HashMap<String, (&'static str, j::TypeDef)>,
    /// `@non_exhaustive` sums: a match outside std needs a wildcard (20.6).
    open: HashSet<String>,
    /// Union aliases by bare name, as `ActorError`.
    aliases: HashMap<String, Vec<j::Type>>,
    /// Constants by path, `std.<module>.<name>`.
    consts: HashMap<String, j::Expr>,
    /// Each module's file name and source, for diagnostics in std bodies.
    files: HashMap<&'static str, (String, &'static str)>,
    /// Every trait the std sources declare, capability or not, by bare name, with its module
    /// (#2668): the one declaration a bound's calls and a written impl are checked against.
    traits: HashMap<String, (&'static str, j::Trait)>,
}

/// A std module as the driver parsed it: its path below `std.`, its file name and source (for
/// diagnostics in its bodies), and its HIR.
pub type StdModule = (&'static str, String, &'static str, j::Module);

static LOADER: OnceLock<fn() -> Vec<StdModule>> = OnceLock::new();

/// Tell the elaborator how to load the std modules, which it does on first use. The driver
/// parses them (std sources are loaded by `yan-db`, so this crate depends on no surface,
/// R560); the first call wins.
pub fn install_std(load: fn() -> Vec<StdModule>) {
    let _ = LOADER.set(load);
}

pub(crate) static STD: LazyLock<Std> = LazyLock::new(|| {
    let mut out = Std::default();
    // This crate's tests load std as the driver does.
    #[cfg(test)]
    install_std(yan_db::std_modules);
    let load = LOADER
        .get()
        .expect("yan_elab::install_std runs before elaboration");
    for (module, file, src, m) in load() {
        out.files.insert(module, (file, src));
        for it in m.items {
            let has = |d: &str| it.decorators.iter().any(|x| x.path == [d]);
            let preview = it
                .decorators
                .iter()
                .find(|x| x.path == ["preview"])
                .and_then(|x| {
                    x.args.iter().flatten().find_map(|a| match &a.kind {
                        j::ArgKind::Expr(j::Expr {
                            kind: j::ExprKind::Lit(j::Lit::Str { value, .. }),
                            ..
                        }) => Some(value.clone()),
                        _ => None,
                    })
                });
            let decl = |def: j::FuncDef, intrinsic, cap| Decl {
                module,
                intrinsic,
                cap,
                preview: preview.clone(),
                concurrent: has("concurrent"),
                def,
            };
            let wire = crate::decorators::derives(&it, "Wire");
            match it.kind {
                j::ItemKind::Func(def) => {
                    let path = format!("std.{module}.{}", def.name);
                    out.fns.insert(path, decl(def, has("intrinsic"), false));
                }
                j::ItemKind::Trait(t) => {
                    out.traits.insert(t.name.clone(), (module, t.clone()));
                    if !has("capability") {
                        continue;
                    }
                    if has("output_only") {
                        out.output_only.insert(t.name.clone());
                    }
                    out.caps.insert(t.name);
                    for (_, def) in t.sigs {
                        let path = format!("std.{module}.{}", def.name);
                        out.fns.insert(path, decl(def, false, true));
                    }
                }
                j::ItemKind::Type(j::TypeDef {
                    name,
                    rhs: j::TypeRhs::Alias(ts),
                    ..
                }) => {
                    out.aliases.insert(name, ts);
                }
                j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Sum(_)) => {
                    if has("non_exhaustive") {
                        out.open.insert(t.name.clone());
                    }
                    out.sums.insert(t.name.clone(), (module, t));
                }
                j::ItemKind::Const { name, value, .. } => {
                    out.consts.insert(format!("std.{module}.{name}"), value);
                }
                j::ItemKind::Record(class) => {
                    let span = it.span;
                    let name = class.name.clone();
                    let c = Class {
                        module,
                        class,
                        span,
                        wire,
                    };
                    // Two std modules may declare a class of one name: std.actor's `Full`, why a
                    // send failed (R976), and std.chan's `Full[T]` (9.5). The later module's
                    // keeps the bare name and the earlier one is held under its full path
                    // ([`std_key`]), so each stays its own type (#4145).
                    if let Some(prev) = out.classes.insert(name.clone(), c) {
                        let at = yan_core::std_copy::path(prev.module, &name);
                        out.classes.insert(at, prev);
                    }
                }
                _ => {}
            }
        }
    }
    for (path, d) in &out.fns {
        if d.module != "prelude" {
            let name = path.rsplit('.').next().unwrap_or(path);
            out.methods
                .entry(name.to_string())
                .or_default()
                .push(path.clone());
        }
    }
    out
});

/// What raise needs from std (R559): which items elaboration copies in, which module declares a
/// type, and each function's parameters with their defaults.
pub struct StdInfo;

impl yan_hir::raise::Std for StdInfo {
    fn inserted(&self, path: &str) -> bool {
        path.starts_with("std.")
            || path.starts_with("__cost_")
            || STD.classes.contains_key(path)
            || STD.sums.contains_key(path)
            || STD.aliases.contains_key(path)
            || STD.fns.contains_key(&format!("std.prelude.{path}"))
    }

    fn type_module(&self, name: &str) -> Option<String> {
        class_module(name)
            .or_else(|| sum_module(name))
            .or_else(|| {
                let n =
                    yan_names::type_name(name, yan_names::Surface::Yir, yan_names::Surface::Yag)?;
                let (n, _) = crate::ty::collection(n)?;
                Ty::Coll(n, Vec::new()).module()
            })
            .map(str::to_owned)
    }

    fn returns_value(&self, path: &str) -> bool {
        STD.fns.get(path).is_some_and(|d| {
            d.def
                .ret
                .as_ref()
                .and_then(|r| r.ty.as_ref())
                .is_some_and(|t| !matches!(t, j::Type::Named { path, .. } if path == &["Unit"]))
        })
    }

    fn bounds(&self, path: &str) -> Vec<Vec<String>> {
        let tparams = STD
            .fns
            .get(path)
            .map_or(&[][..], |d| d.def.tparams.as_slice());
        tparams
            .iter()
            .map(|p| match p {
                j::TParam::Type { bounds, .. } => bounds
                    .iter()
                    .filter_map(|b| match b {
                        j::Bound::Path { path, .. } => Some(path.join(".")),
                        j::Bound::Nat => None,
                    })
                    .collect(),
                j::TParam::Value { .. } => Vec::new(),
            })
            .collect()
    }

    fn params(&self, path: &str) -> Option<Vec<yan_hir::raise::StdParam>> {
        let d = STD.fns.get(path)?;
        let slash = d
            .def
            .params
            .iter()
            .position(|p| matches!(p, j::Param::Slash));
        Some(
            d.def
                .params
                .iter()
                .enumerate()
                .filter_map(|(i, p)| match p {
                    j::Param::Value {
                        name, default, ty, ..
                    } => Some(yan_hir::raise::StdParam {
                        name: name.clone(),
                        default: default.clone(),
                        positional: slash.is_some_and(|s| i < s),
                        iter: matches!(ty, j::Type::Named { path, .. } if path == &["Iter"]),
                    }),
                    _ => None,
                })
                .collect(),
        )
    }
}

#[cfg(test)]
impl Std {
    /// The paths of the functions written in Yan Agent, which a program that calls one holds.
    pub(crate) fn fns_with_bodies(&self) -> impl Iterator<Item = &str> {
        let bodied = |d: &Decl| !d.intrinsic && d.def.body.is_some();
        (self.fns.iter()).filter_map(move |(p, d)| bodied(d).then_some(p.as_str()))
    }
}

pub(crate) fn decl(path: &str) -> Option<&'static Decl> {
    STD.fns.get(path)
}

/// Whether some std method named `m` takes its receiver `var` (R421).
pub(crate) fn mutates_receiver(m: &str) -> bool {
    static MUTATING: LazyLock<HashSet<String>> = LazyLock::new(|| {
        STD.fns
            .iter()
            .filter(|(_, d)| {
                matches!(
                    d.def.params.first(),
                    Some(j::Param::Value {
                        conv: Some(j::Conv::Var),
                        ..
                    })
                )
            })
            .filter_map(|(path, _)| path.rsplit('.').next().map(str::to_owned))
            .collect()
    });
    MUTATING.contains(m)
}

/// The bare names of the functions std module `module` declares, for near-name fixes (R651).
pub(crate) fn members(module: &str) -> Vec<&'static str> {
    let prefix = format!("std.{module}.");
    STD.fns
        .keys()
        .filter_map(|k| k.strip_prefix(&prefix))
        .filter(|n| !n.contains('.'))
        .collect()
}

/// The bare names of the constants std module `module` declares, for near-name fixes.
pub(crate) fn const_members(module: &str) -> Vec<&'static str> {
    let prefix = format!("std.{module}.");
    STD.consts
        .keys()
        .filter_map(|k| k.strip_prefix(&prefix))
        .filter(|n| !n.contains('.'))
        .collect()
}

/// The value of std constant `path`, an expression with no free names.
pub(crate) fn konst(path: &str) -> Option<&'static j::Expr> {
    STD.consts.get(path)
}

/// The std module that declares sum type `name`, by its bare name or its copy's full path.
pub(crate) fn sum_module(name: &str) -> Option<&'static str> {
    STD.sums.get(bare(name)).map(|(m, _)| *m)
}

/// Whether std sum `name` is `@non_exhaustive`.
pub(crate) fn non_exhaustive(name: &str) -> bool {
    STD.open.contains(bare(name))
}

/// The declaration of std trait `name` and the module that declares it, when a std source
/// declares one (`Sched`, `Concurrent`, `Log`, `Exit`); `Drop`, `Index`, `Send` and `Sync`
/// have none.
pub(crate) fn std_trait(name: &str) -> Option<(&'static str, &'static j::Trait)> {
    STD.traits.get(name).map(|(m, t)| (*m, t))
}

/// The std module that declares class `name`, by its bare name or its copy's full path.
pub(crate) fn class_module(name: &str) -> Option<&'static str> {
    STD.classes.get(bare(name)).map(|c| c.module)
}

/// The name std module `module`'s class or sum `name` has in std: `name`, or its full path
/// `std.<module>.<name>` where another std module's class holds the bare name (`actor.Full`
/// beside `chan`'s `Full[T]`, #4145). A module that declares a type of that name names std's
/// through [`Globals::std_name`] of this.
pub(crate) fn std_key(module: &str, name: &str) -> Option<String> {
    if class_module(name).or_else(|| sum_module(name)) == Some(module) {
        return Some(name.to_owned());
    }
    let at = yan_core::std_copy::path(module, name);
    (STD.classes.get(&at).is_some_and(|c| c.module == module)).then_some(at)
}

/// A method instantiated at its receiver's type.
pub(crate) struct Method {
    /// The receiver is `var`.
    pub inout: bool,
    /// The receiver is `take`: the call consumes it.
    pub take: bool,
    /// The other parameters: `take` and the type.
    pub params: Vec<(bool, Ty)>,
    pub ret: Ty,
    /// The type arguments, in the declaration's order.
    pub targs: Vec<Ty>,
    /// The one failure type, if any.
    pub fail: Option<Ty>,
}

impl Decl {
    fn tparams(&self) -> Vec<&str> {
        self.def
            .tparams
            .iter()
            .filter_map(|p| match p {
                j::TParam::Type { name, .. } => Some(name.as_str()),
                j::TParam::Value { .. } => None,
            })
            .collect()
    }

    /// `None` when the receiver does not match `self` or a type is beyond [`Ty`]. A std type
    /// the module shadows is its copy's (`shadow`, #4110).
    pub fn method(&self, recv: &Ty, shadow: &Shadow) -> Option<Method> {
        let tps = self.tparams();
        let mut ps = self.def.params.iter().filter_map(|p| match p {
            j::Param::Value { conv, ty, .. } => Some((*conv, ty)),
            _ => None,
        });
        let (conv, self_ty) = ps.next()?;
        let mut b = HashMap::new();
        if !unify(self_ty, recv, &tps, &mut b, shadow) {
            return None;
        }
        let params = ps
            .map(|(c, t)| Some((c == Some(j::Conv::Take), subst(t, &b, shadow)?)))
            .collect::<Option<_>>()?;
        let ret = match self.def.ret.as_ref().and_then(|r| r.ty.as_ref()) {
            Some(t) => subst(t, &b, shadow)?,
            None => Ty::Unit,
        };
        let targs = tps
            .iter()
            .map(|n| b.get(*n).cloned())
            .collect::<Option<_>>()?;
        let fail = fail_ty(
            self.def
                .ret
                .as_ref()
                .map(|r| r.fail.as_slice())
                .unwrap_or_default(),
            &b,
            shadow,
        )?;
        Some(Method {
            inout: conv == Some(j::Conv::Var),
            take: conv == Some(j::Conv::Take),
            params,
            ret,
            targs,
            fail,
        })
    }
}

#[cfg(test)]
impl Decl {
    /// The declared result over the declaration's own type parameters; `None` for a type
    /// beyond [`Ty`]. The selftest compares it with `yan_core::std_call` (#3823).
    pub fn result(&self) -> Option<Ty> {
        let b = self
            .tparams()
            .into_iter()
            .map(|n| (n.to_owned(), Ty::Param(n.to_owned())))
            .collect();
        match self.def.ret.as_ref().and_then(|r| r.ty.as_ref()) {
            Some(t) => subst(t, &b, &Shadow::new()),
            None => Some(Ty::Unit),
        }
    }
}

/// A non-generic std function or capability operation at its only instance.
pub(crate) struct Plain {
    /// `take` and the type of each parameter, without an operation's `self`.
    pub params: Vec<(bool, Ty)>,
    /// Each parameter's name and default.
    pub names: Vec<(&'static str, Option<&'static j::Expr>)>,
    /// How many leading parameters are positional-only (before `/`).
    pub positional: usize,
    pub ret: Ty,
    pub fail: Option<Ty>,
}

impl Decl {
    /// A generic intrinsic whose type arguments come from all its arguments, not just the
    /// receiver: std.iter's functions and any that take a function. Calls to it are typed as
    /// calls to a module function.
    pub fn typed_at_call(&self) -> bool {
        self.intrinsic
            && !self.def.tparams.is_empty()
            && (self.module.starts_with("iter")
                || self.def.params.iter().any(|p| match p {
                    j::Param::Value { ty, .. } => match ty {
                        j::Type::Named { path, args } if path == &["Option"] => {
                            matches!(&args[..], [j::TArg::Type(j::Type::Callable { .. })])
                        }
                        j::Type::Named { path, .. } => path == &["Iter"],
                        t => matches!(t, j::Type::Callable { .. }),
                    },
                    _ => false,
                })
                || self.tparam_past_receiver()
                || self.any_value())
    }

    /// A std.test function on a value of any type, as `note[T](value: T)`: there is no
    /// receiver type to dispatch on. (Prelude functions like `abs` resolve by their own path.)
    fn any_value(&self) -> bool {
        let tps = self.tparams();
        self.module == "test"
            && matches!(
                self.def.params.first(),
                Some(j::Param::Value { ty: j::Type::Named { path, args }, .. })
                    if args.is_empty() && matches!(&path[..], [n] if tps.contains(&n.as_str()))
            )
    }

    /// A type parameter that the receiver's type does not fix, as `P` in `join[P: AsPath]`.
    fn tparam_past_receiver(&self) -> bool {
        let mut ps = self.def.params.iter().filter_map(|p| match p {
            j::Param::Value { ty, .. } => Some(ty),
            _ => None,
        });
        let Some(recv) = ps.next() else {
            return false;
        };
        let rest: Vec<_> = ps.collect();
        self.tparams()
            .iter()
            .any(|n| !mentions(recv, n) && rest.iter().any(|t| mentions(t, n)))
    }

    /// `None` for a generic function or a type beyond [`Ty`]. A std type the module shadows is
    /// its copy's (`shadow`, #4110).
    pub fn plain(&'static self, shadow: &Shadow) -> Option<Plain> {
        if !self.def.tparams.is_empty() {
            return None;
        }
        let b = HashMap::new();
        let names = self
            .def
            .params
            .iter()
            .skip(usize::from(self.cap))
            .filter_map(|p| match p {
                j::Param::Value { name, default, .. } => Some((name.as_str(), default.as_ref())),
                _ => None,
            })
            .collect();
        let params = self
            .def
            .params
            .iter()
            .skip(usize::from(self.cap))
            .filter(|p| !matches!(p, j::Param::Slash))
            .map(|p| match p {
                j::Param::Value { conv, ty, .. } => {
                    Some((*conv == Some(j::Conv::Take), subst(ty, &b, shadow)?))
                }
                _ => None,
            })
            .collect::<Option<_>>()?;
        let r = self.def.ret.as_ref();
        let ret = match r.and_then(|r| r.ty.as_ref()) {
            Some(t) => subst(t, &b, shadow)?,
            None => Ty::Unit,
        };
        let fail = fail_ty(r.map(|r| r.fail.as_slice()).unwrap_or_default(), &b, shadow)?;
        let positional = self
            .def
            .params
            .iter()
            .skip(usize::from(self.cap))
            .position(|p| matches!(p, j::Param::Slash))
            .unwrap_or(0);
        Some(Plain {
            params,
            names,
            positional,
            ret,
            fail,
        })
    }
}

/// The words that decide which std types `m` sees: [`raw_words`], and the names each implies.
/// Comments and docstrings are trivia (16.5), so they never decide it (law 4).
fn words(m: &j::Module) -> HashSet<String> {
    let mut w = raw_words(m);
    TYPE_SEEDS.with(|s| w.extend(s.borrow().iter().cloned()));
    w.extend(default_types(&w, &own_names(m)));
    // A built-in type names its declaring module (R475): `bytes` methods fail with
    // `std.encoding` types.
    if w.contains("bytes") || w.contains("bytearray") {
        w.insert("encoding".into());
    }
    // Python's `re` module names `std.regex` (N35).
    if w.contains("re") {
        w.insert("regex".into());
    }
    // Civil values reach `ZonedDateTime`, `Disambiguation` and `TimeError` (R601).
    const TIME: [&str; 8] = [
        "Duration",
        "Instant",
        "MonoInstant",
        "PlainDate",
        "PlainTime",
        "PlainDateTime",
        "Period",
        "TimeZone",
    ];
    if TIME.iter().any(|t| w.contains(*t)) {
        w.insert("time".into());
    }
    // A call through `Remote` fails with `std.cluster` types (R408).
    if w.contains("Remote") || w.contains("RemoteError") || w.contains("Group") {
        w.insert("cluster".into());
    }
    // An extern item that reads an error slot fails with `SysError` (RFC 0135 D3).
    if w.contains("errno") || w.contains("last_error") {
        w.insert("ffi".into());
    }
    // A cancel scope expires with `Timeout`, a shield with `ShieldTimeout` (R472), which an
    // inferred `fail` names where the source does not (15.3, #2699).
    for f in m.items.iter().filter_map(|it| match &it.kind {
        j::ItemKind::Func(f) => Some(f),
        _ => None,
    }) {
        if let Some(b) = &f.body {
            scope_expiries(&b.stmts, &mut w);
        }
    }
    // A `DeclInfo` reaches the reflection records through `Subject` (RFC 0104 D1).
    if w.contains("DeclInfo") || w.contains("ModuleInfo") {
        w.insert("meta".into());
    }
    // A std trait names its module, whose types its signatures name (`Time` reaches `Instant`),
    // and the types its signatures fail with, which may be another module's: `Time` fails with
    // `std.error`'s `Cancelled` and `Timeout`. The module declares the trait with those
    // signatures (R1351, #2782 item 3).
    let own = own_names(m);
    for (name, (module, t)) in &STD.traits {
        if w.contains(name) && !own.contains(name.as_str()) {
            w.insert((*module).to_owned());
            w.extend(failure_types(t));
        }
    }
    // A std alias names its members.
    for (name, ts) in &STD.aliases {
        if w.contains(name) {
            for t in ts {
                if let j::Type::Named { path, .. } = t {
                    w.extend(path.last().cloned());
                }
            }
        }
    }
    w
}

/// The failures the cancel scopes among `stmts` expire with.
fn scope_expiries(stmts: &[j::Stmt], w: &mut HashSet<String>) {
    for s in stmts {
        match &s.kind {
            j::StmtKind::With {
                kind: j::WithKind::Deadline(_) | j::WithKind::Timeout(_),
                ..
            } => {
                w.insert("Timeout".into());
            }
            j::StmtKind::With {
                kind: j::WithKind::Shield(_),
                ..
            } => {
                w.insert("ShieldTimeout".into());
            }
            _ => {}
        }
        for b in crate::lower::sub_blocks(s) {
            scope_expiries(b, w);
        }
    }
}

/// The types of the defaulted parameters of the std functions `w` names by a bare name (the
/// modules a call reaches without an import, as `builtin` resolves them). A call that leaves such
/// a parameter out elaborates its default at the call, so the module sees the default's type:
/// `seeded(1)` passes `ChaCha8()`, an `Algorithm` of `core.rand`, whether or not the module also
/// names `rand` (R377, #3417).
fn default_types(w: &HashSet<String>, own: &HashSet<&str>) -> Vec<String> {
    let mut out = Vec::new();
    for word in w.iter().filter(|n| !own.contains(n.as_str())) {
        for module in ["prelude", "test", "sim", "sched"] {
            let Some(d) = decl(&format!("std.{module}.{word}")) else {
                continue;
            };
            for p in &d.def.params {
                if let j::Param::Value {
                    ty: j::Type::Named { path, .. },
                    default: Some(_),
                    ..
                } = p
                {
                    out.extend(path.last().cloned());
                }
            }
        }
    }
    out
}

/// The quoted strings of Debug text. A literal's `\"` is escaped there and a `char` shows as
/// `'"'`, so a split on every quote would lose the words after either (#1744).
fn quoted(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut open: Option<(char, usize)> = None;
    let mut escaped = false;
    for (i, c) in text.char_indices() {
        match open {
            _ if escaped => escaped = false,
            Some(_) if c == '\\' => escaped = true,
            Some((q, from)) if c == q => {
                if q == '"' {
                    out.push(&text[from..i]);
                }
                open = None;
            }
            Some(_) => {}
            None if c == '"' || c == '\'' => open = Some((c, i + 1)),
            None => {}
        }
    }
    out
}

/// The words that decide which std items `m` sees: the names it refers to ([`crate::refs`]),
/// and the std modules some forms name with no word. Binders, keyword field and argument names
/// and literal text are not references, so two spellings of one tree see the same std items
/// (#2846, #2831).
pub(crate) fn raw_words(m: &j::Module) -> HashSet<String> {
    let refs = crate::refs::of(m);
    let mut w = refs.names;
    // `x ** n` on floats is `std.math.pown`, whose rounding default is a `std.math` sum (R657).
    if refs.pow || w.contains("pow") {
        w.insert("math".into());
    }
    // `%`, `//` and `divmod` on `float` are `std.math` calls in Yan Agent (RFC 0171 D5).
    if refs.floored || w.contains("divmod") {
        w.insert("math".into());
    }
    // N52 reads a bare `sqrt` as `math.sqrt`.
    if crate::lower::MATH_FREE.iter().any(|f| w.contains(*f)) {
        w.insert("math".into());
    }
    // A byte string literal is a `bytes` (R1275), so it names `std.encoding` as the type's name
    // does (R475): `b"\xff".decode_utf8()` fails with an `EncodingError`.
    if refs.bytes {
        w.insert("bytes".into());
    }
    // `chr` fails with a `std.encoding` error (R801).
    if w.contains("chr") {
        w.insert("encoding".into());
    }
    w
}

/// The names of the types the signatures of std trait `t` fail with (HIR's Debug text of a type
/// quotes each name and nothing else).
fn failure_types(t: &j::Trait) -> Vec<String> {
    let mut text = String::new();
    for r in t.sigs.iter().filter_map(|(_, f)| f.ret.as_ref()) {
        text.push_str(&format!("{:?}", r.fail));
    }
    quoted(&text)
        .into_iter()
        .flat_map(|s| s.split(|c: char| !c.is_alphanumeric() && c != '_'))
        .filter(|s| !s.is_empty())
        .map(str::to_owned)
        .collect()
}

/// The names `m` declares, items and sum variants, which shadow std types of the same name.
fn own_names(m: &j::Module) -> HashSet<&str> {
    let mut own: HashSet<&str> = m.items.iter().map(|it| it.kind.name()).collect();
    for it in &m.items {
        if let j::ItemKind::Type(j::TypeDef {
            rhs: j::TypeRhs::Sum(vs),
            ..
        }) = &it.kind
        {
            own.extend(vs.iter().map(|v| v.name.as_str()));
        }
    }
    own
}

/// The std classes `m` may meet, registered in `g`: those whose name or module (a capability
/// such as `fs`) `src` names, unless `m` defines the name itself.
pub(crate) fn classes(g: &mut Globals, m: &j::Module) -> R<Vec<String>> {
    let out = declare_classes(g, m);
    for (name, c) in &out {
        let mut cx = std_cx(c.module);
        let outer = g.scope.borrow().len();
        g.scope
            .borrow_mut()
            .extend(g.type_params.get(name).into_iter().flatten().cloned());
        let mut fs = Vec::new();
        for f in &c.class.fields {
            fs.push(crate::Field {
                attrs: Vec::new(),
                vis: f.vis,
                name: f.name.clone(),
                ty: g.ty(&f.ty, &mut cx, c.span)?,
                ty_span: f.ty_span,
                default: f.default.clone(),
                wire: None,
            });
        }
        g.scope.borrow_mut().truncate(outer);
        g.records.insert(name.clone(), fs);
        if c.wire {
            g.wires.insert(name.clone());
        }
    }
    Ok(out.into_iter().map(|(n, _)| n).collect())
}

/// The std classes `m` may meet, registered in `g` without their fields, so a std sum's
/// variant may name one before [`classes`] resolves them: each under its bare name, or under
/// its full path where `m` shadows it ([`Shadow`]).
fn declare_classes(g: &mut Globals, m: &j::Module) -> Vec<(String, &'static Class)> {
    let own = own_names(m);
    let words = words(m);
    let mut out = Vec::new();
    for (name, c) in &STD.classes {
        let returned = CLASS_RETURNED_BY
            .iter()
            .any(|(k, f)| k == name && words.contains(*f));
        let named = (words.contains(name.as_str()) || words.contains(c.module) || returned)
            && !own.contains(name.as_str());
        let Some(name) = (if named {
            Some(name)
        } else {
            g.std_shadow.get(name)
        }) else {
            continue;
        };
        g.records.entry(name.clone()).or_default();
        g.std_records.insert(name.clone());
        let ps: Vec<String> = c
            .class
            .tparams
            .iter()
            .filter_map(|p| match p {
                j::TParam::Type { name, .. } => Some(name.clone()),
                _ => None,
            })
            .collect();
        if !ps.is_empty() {
            g.type_params.insert(name.clone(), ps);
        }
        out.push((name.clone(), c));
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Std classes named only by the signature of the method whose failure they are.
const CLASS_RETURNED_BY: &[(&str, &str)] = &[
    ("Full", "try_send"),
    // `DirEntry`, which every `fs` program declares, and `fake_fs` name `OsStr` (17.3).
    ("OsStr", "fs"),
    ("OsStr", "fake_fs"),
    // `fake_proc`'s outputs are `Output`s, and its handler is their dict (17.3).
    ("Output", "fake_proc"),
    ("Recorder", "record"),
    ("Trace", "trace"),
    ("TraceEntry", "trace"),
    ("TraceEntry", "Trace"),
    ("TraceHeader", "trace"),
    ("TraceHeader", "Trace"),
];

/// Std sums named only by the signature of the method that returns them.
const RETURNED_BY: &[(&str, &str)] = &[("TryRecv", "try_recv")];

/// The std sum types `m` may meet, registered in `g` as [`classes`] registers classes.
pub(crate) fn sums(g: &mut Globals, m: &j::Module) -> R<Vec<String>> {
    let own = own_names(m);
    let words = words(m);
    let mut out = Vec::new();
    for (name, (module, t)) in &STD.sums {
        if !matches!(t.rhs, j::TypeRhs::Sum(_)) {
            continue;
        }
        // A std class may name a sum of its module in a field.
        let class_named = STD.classes.iter().any(|(c, k)| {
            k.module == *module && words.contains(c.as_str()) && !own.contains(c.as_str())
        });
        // A sum a method returns is named by the method, not by the caller.
        let returned = RETURNED_BY
            .iter()
            .any(|(s, f)| s == name && words.contains(*f));
        if (words.contains(name.as_str()) || words.contains(*module) || class_named || returned)
            && !own.contains(name.as_str())
        {
            declare_sum(g, name, t, &HashSet::new());
            out.push(name.clone());
        }
    }
    for (name, ts) in &STD.aliases {
        if words.contains(name.as_str()) && !own.contains(name.as_str()) {
            g.aliases.insert(name.clone(), ts.clone());
        }
    }
    let classes: Vec<String> = declare_classes(g, m).into_iter().map(|(n, _)| n).collect();
    // The std types the module shadows that these std types or a std signature name, under
    // their full paths, before any field is resolved (#4110).
    let registered: Vec<&str> = out.iter().chain(&classes).map(String::as_str).collect();
    g.std_shadow = shadow::of(m, &registered);
    for (name, q) in &g.std_shadow.clone() {
        if let Some((_, t)) = STD.sums.get(name) {
            declare_sum(g, q, t, &own);
            out.push(q.clone());
        }
    }
    out.sort();
    declare_classes(g, m);
    let span = Span {
        line: 1,
        col: 1,
        end_line: 1,
        end_col: 1,
    };
    for name in &out {
        let (module, t) = &STD.sums[bare(name)];
        let j::TypeRhs::Sum(vs) = &t.rhs else {
            unreachable!("a std sum")
        };
        let mut cx = std_cx(module);
        let outer = g.scope.borrow().len();
        g.scope
            .borrow_mut()
            .extend(g.type_params.get(name).into_iter().flatten().cloned());
        let mut variants = Vec::new();
        for v in vs {
            let mut fs = Vec::new();
            for f in &v.fields {
                fs.push(crate::Field {
                    attrs: Vec::new(),
                    vis: f.vis,
                    name: f.name.clone(),
                    ty: g.ty(&f.ty, &mut cx, span)?,
                    ty_span: f.ty_span,
                    default: f.default.clone(),
                    wire: None,
                });
            }
            variants.push((v.name.clone(), fs));
        }
        g.scope.borrow_mut().truncate(outer);
        g.sums.insert(name.clone(), variants);
    }
    Ok(out)
}

/// Register std sum `t` as `name`, empty: a variant's field may name its own sum. A variant
/// named like one of `kept`, the module's own names, stays the module's.
fn declare_sum(g: &mut Globals, name: &str, t: &j::TypeDef, kept: &HashSet<&str>) {
    let j::TypeRhs::Sum(vs) = &t.rhs else {
        return;
    };
    for v in vs.iter().filter(|v| !kept.contains(v.name.as_str())) {
        g.declare_variant(&v.name, name);
    }
    g.sums.insert(name.to_owned(), Vec::new());
    let ps = t.tparams.iter().filter_map(|p| match p {
        j::TParam::Type { name, .. } => Some(name.clone()),
        _ => None,
    });
    let ps: Vec<String> = ps.collect();
    if !ps.is_empty() {
        g.type_params.insert(name.to_owned(), ps);
    }
    g.std_sums.insert(name.to_owned());
}

fn mentions(t: &j::Type, n: &str) -> bool {
    match t {
        j::Type::Named { path, args } => {
            path.as_slice() == [n]
                || args
                    .iter()
                    .any(|a| matches!(a, j::TArg::Type(t) if mentions(t, n)))
        }
        j::Type::Callable {
            params, ret, fail, ..
        } => params.iter().chain(fail).any(|p| mentions(p, n)) || mentions(ret, n),
        j::Type::Call { .. } | j::Type::Dyn { .. } | j::Type::None => false,
    }
}

fn unify(
    pat: &j::Type,
    t: &Ty,
    tps: &[&str],
    b: &mut HashMap<String, Ty>,
    shadow: &Shadow,
) -> bool {
    match pat {
        j::Type::Named { path, args }
            if args.is_empty() && tps.contains(&path.join(".").as_str()) =>
        {
            match b.get(&path[0]) {
                Some(prev) => prev == t,
                None => {
                    b.insert(path[0].clone(), t.clone());
                    true
                }
            }
        }
        j::Type::None => *t == Ty::Unit,
        j::Type::Callable { .. } | j::Type::Call { .. } | j::Type::Dyn { .. } => false,
        j::Type::Named { path, args } if matches!(t, Ty::Data(_)) => {
            let std = |p: &String| shadow.get(p).unwrap_or(p).clone();
            args.is_empty() && matches!((t, path.as_slice()), (Ty::Data(n), [p]) if std(p) == *n)
        }
        j::Type::Named { path, args } => {
            let Some((name, parts)) = shape(t) else {
                return false;
            };
            path.as_slice() == [name]
                && args.len() == parts.len()
                && args.iter().zip(parts).all(|(p, x)| match p {
                    j::TArg::Type(p) => unify(p, x, tps, b, shadow),
                    _ => false,
                })
        }
    }
}

/// The HIR (Yan) name of `t`'s type constructor and its arguments.
fn shape(t: &Ty) -> Option<(&'static str, Vec<&Ty>)> {
    Some(match t {
        Ty::Int => ("i64", vec![]),
        Ty::Float => ("f64", vec![]),
        Ty::BigInt => ("BigInt", vec![]),
        Ty::Bool => ("bool", vec![]),
        Ty::Str => ("Str", vec![]),
        Ty::Char => ("char", vec![]),
        Ty::List(x) => ("List", vec![x]),
        Ty::View(x) => ("View", vec![x]),
        Ty::MutView(x) => ("MutView", vec![x]),
        Ty::StrView => ("StrView", vec![]),
        Ty::Set(x) => ("Set", vec![x]),
        Ty::Dict(k, v) => ("Map", vec![k, v]),
        Ty::Option(x) => ("Option", vec![x]),
        Ty::Result(x, e) => ("Result", vec![x, e]),
        Ty::Tuple(ts) => ("tuple", ts.iter().collect()),
        Ty::Coll(n, ts) => (
            yan_names::type_name(n, yan_names::Surface::Yag, yan_names::Surface::Yir)?,
            ts.iter().collect(),
        ),
        Ty::Fixed(n) => (n, vec![]),
        Ty::Foreign(n @ ("Ptr" | "Owned" | "RawCell" | "Uninit"), ts) => (n, ts.iter().collect()),
        _ => return None,
    })
}

/// The type `pat` names once its type parameters are bound; `None` beyond [`Ty`]. A std type
/// the module shadows names its copy (#4110).
fn subst(pat: &j::Type, b: &HashMap<String, Ty>, shadow: &Shadow) -> Option<Ty> {
    Some(match pat {
        j::Type::None => Ty::Unit,
        j::Type::Callable { .. } | j::Type::Call { .. } | j::Type::Dyn { .. } => return None,
        j::Type::Named { path, args } => {
            let a = args
                .iter()
                .map(|x| match x {
                    j::TArg::Type(t) => subst(t, b, shadow),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            let n = match path.as_slice() {
                [n] => n,
                [std, _, n] if std == "std" => n,
                _ => return None,
            };
            let std = shadow.get(n).unwrap_or(n);
            match (n.as_str(), a.as_slice()) {
                (n, [])
                    if STD.classes.contains_key(n)
                        || STD.caps.contains(n)
                        || STD.sums.contains_key(n) =>
                {
                    Ty::Data(std.clone())
                }
                (n, []) if b.contains_key(n) => b[n].clone(),
                (n, a) if STD.sums.contains_key(n) => Ty::Inst(std.clone(), a.to_vec()),
                (n, a)
                    if STD
                        .classes
                        .get(n)
                        .is_some_and(|c| !c.class.tparams.is_empty()) =>
                {
                    Ty::Inst(std.clone(), a.to_vec())
                }
                ("Type", []) => Ty::Type,
                ("Ptr", [t]) => Ty::Foreign("Ptr", vec![t.clone()]),
                ("RawCell", [t]) => Ty::Foreign("RawCell", vec![t.clone()]),
                ("Uninit", [t]) => Ty::Foreign("Uninit", vec![t.clone()]),
                ("Owned", [t, f]) => Ty::Foreign("Owned", vec![t.clone(), f.clone()]),
                (n, a) => crate::ty::builtin(n, a)?,
            }
        }
    })
}

/// A std function with a Yan Agent body, lowered into the module that calls it.
pub(crate) struct Body {
    module: &'static str,
    /// The definition, renamed to the call path: the bare name for the prelude,
    /// `std.<module>.<name>` for a method.
    def: j::FuncDef,
    /// Native: only its signature is registered, for calls typed by [`Decl::typed_at_call`].
    intrinsic: bool,
}

thread_local! {
    /// Std paths a hand-written Yan Core module calls, lowered as if `m` called them
    /// ([`crate::std_bodies`]).
    static SEEDS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

thread_local! {
    /// Std type names a hand-written Yan Core module names, declared as if `m` named them
    /// ([`crate::std_types`]).
    static TYPE_SEEDS: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Run `f` with `names` as words of the module it elaborates, so the std types of those names
/// are declared there. The names before are back when `f` returns or unwinds.
pub(crate) fn with_type_seeds<T>(names: Vec<String>, f: impl FnOnce() -> T) -> T {
    struct Restore(Vec<String>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TYPE_SEEDS.with(|s| *s.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(TYPE_SEEDS.with(|s| s.replace(names)));
    f()
}

/// Run `f` with `seeds` as std calls of the module it elaborates. The seeds before are back
/// when `f` returns or unwinds, so a recovered panic leaves none for the next module.
pub(crate) fn with_seeds<T>(seeds: Vec<String>, f: impl FnOnce() -> T) -> T {
    struct Restore(Vec<String>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SEEDS.with(|s| *s.borrow_mut() = std::mem::take(&mut self.0));
        }
    }
    let _restore = Restore(SEEDS.with(|s| s.replace(seeds)));
    f()
}

/// The std functions with Yan Agent bodies that `m` calls, directly or through each other, and does
/// not define itself. Every lowered body counts, a free function's and an impl method's alike, so
/// a std call resolves the same wherever it is written (#2749).
fn bodies(m: &j::Module) -> Vec<Body> {
    let mut out: Vec<Body> = (reached(m).into_iter())
        .filter(|(_, d)| {
            !d.cap
                && if d.intrinsic {
                    d.typed_at_call()
                } else {
                    d.def.body.is_some()
                }
        })
        .map(|(key, d)| {
            let mut def = d.def.clone();
            def.name = key;
            Body {
                module: d.module,
                def,
                intrinsic: d.intrinsic,
            }
        })
        .collect();
    out.sort_by(|a, b| a.def.name.cmp(&b.def.name));
    // A function reached by its full path and by its bare method name is one body.
    out.dedup_by(|a, b| a.def.name == b.def.name);
    out
}

/// Every std function and capability operation that `m` may call, directly or through the
/// bodies of std functions, and does not define itself, each by the path a call names it with.
fn reached(m: &j::Module) -> Vec<(String, &'static Decl)> {
    // A free function of the module, or an extern function it declares, hides the prelude
    // function of its name, the one a bare call would reach (#2361). It hides no std method: a
    // method is keyed by its path, and `x.f()` reaches the std `f` of `x`'s type even where the
    // module defines an `f` (W819).
    let own: HashSet<&str> = m
        .items
        .iter()
        .flat_map(|it| match &it.kind {
            j::ItemKind::Func(f) => vec![f.name.as_str()],
            j::ItemKind::Extern(x) => x
                .items
                .iter()
                .filter_map(|i| match i {
                    j::XItem::Fn { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        })
        .collect();
    let mut seen = HashSet::new();
    let mut names = HashSet::new();
    for f in crate::blocks::funcs(&m.items) {
        if let Some(b) = &f.body {
            crate::calls::body_callees(b, &mut names);
            crate::kernel::array_callees(&b.stmts, &mut names);
            if crate::kernel::takes_origin(f) {
                names.extend(["checked2", "site_line", "site_col"].map(String::from));
            }
        }
    }
    SEEDS.with(|s| names.extend(s.borrow().iter().cloned()));
    let mut out = Vec::new();
    let mut todo: Vec<String> = names.into_iter().collect();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        // A seeded or Yan Core call names its function by its full path.
        let direct = n
            .starts_with("std.")
            .then(|| decl(&n))
            .flatten()
            .map(|d| (n.clone(), d));
        let prelude = decl(&format!("std.prelude.{n}"))
            .filter(|_| !own.contains(n.as_str()))
            .map(|d| (n.clone(), d));
        let methods = STD
            .methods
            .get(&n)
            .into_iter()
            .flatten()
            .map(|p| (p.clone(), &STD.fns[p]));
        for (key, d) in direct.into_iter().chain(prelude).chain(methods) {
            if let (false, false, Some(b)) = (d.cap, d.intrinsic, &d.def.body) {
                let mut called = HashSet::new();
                crate::calls::body_callees(b, &mut called);
                todo.extend(called.into_iter().filter(|c| !seen.contains(c)));
            }
            out.push((key, d));
        }
    }
    out
}

/// Add the signatures of the std bodies `m` calls, so calls to them resolve like the module's
/// own functions.
pub(crate) fn collect(g: &mut Globals, m: &j::Module) -> R<Vec<Body>> {
    // A method of a std class the program never names (regex's `Match.text` for a `Path.text`
    // call) cannot be called, and its types are not registered: under its bare name, or its
    // copy's where the module declares a class of that name too (#4125).
    let unnamed_class = |ty: &j::Type| {
        matches!(ty, j::Type::Named { path, .. }
            if path.len() == 1 && STD.classes.contains_key(&path[0])
                && !g.std_records.contains(g.std_name(&path[0])))
    };
    // The same holds for a function that returns one (`scope.root`).
    let unnamed = |b: &Body| {
        b.def
            .params
            .first()
            .is_some_and(|p| matches!(p, j::Param::Value { ty, .. } if unnamed_class(ty)))
            || b.def
                .ret
                .as_ref()
                .and_then(|r| r.ty.as_ref())
                .is_some_and(unnamed_class)
    };
    let bs: Vec<Body> = bodies(m).into_iter().filter(|b| !unnamed(b)).collect();
    for b in &bs {
        let mut cx = std_cx(b.module);
        let s = crate::sig(g, &b.def, &mut cx)?;
        g.fns.insert(b.def.name.clone(), s);
        g.std_fns.insert(b.def.name.clone());
    }
    Ok(bs)
}

pub(crate) fn lower(g: &Globals, bs: &[Body]) -> R<Vec<y::Item>> {
    bs.iter()
        .filter(|b| !b.intrinsic)
        .map(|b| {
            let mut cx = std_cx(b.module);
            let f = crate::lower::function(g, &b.def, &g.fns[&b.def.name], false, &mut cx)?;
            // Warnings (a kept bounds check) stay inside std; errors would be std bugs.
            debug_assert!(
                cx.diags
                    .iter()
                    .all(|d| d.severity != yan_diag::Severity::Error),
                "std.{}: {:?}",
                b.module,
                cx.diags
            );
            Ok(y::Item {
                attrs: Vec::new(),
                kind: y::ItemKind::Fn(f),
                span: b.def.name_span,
            })
        })
        .collect()
}

pub(crate) fn std_cx(module: &str) -> Cx<'static> {
    let (file, src) = &STD.files[module];
    Cx {
        file,
        src,
        strict: true,
        release: false,
        prove: None,
        pres: Default::default(),
        inherited: Default::default(),
        stated: false,
        yn: false,
        // These name `Ptr`, a `core.ffi` type.
        ffi: ["ptr", "raw_cell", "uninit"]
            .iter()
            .any(|m| module.ends_with(m)),
        library: false,
        untrusted: false,
        unroll: crate::stage0::unroll_budget(),
        unroll_depth: 0,
        cond_tries: std::collections::HashMap::new(),
        cond_replay: false,
        previews: Vec::new(),
        diags: Vec::new(),
        marks: Vec::new(),
        lits: Vec::new(),
        origins: Vec::new(),
        built: Vec::new(),
        links: Default::default(),
        reflected: Default::default(),
        sequences: Default::default(),
        conditions: Default::default(),
        field_sites: Default::default(),
        derive_sites: Default::default(),
        method_ranges: Vec::new(),
        derived_expects: Default::default(),
        site: None,
        std: true,
        inferring: None,
        line_starts: Default::default(),
    }
}

/// A declared fail type: `None` inside when it cannot fail, a union for several members.
fn fail_ty(types: &[j::Type], b: &HashMap<String, Ty>, shadow: &Shadow) -> Option<Option<Ty>> {
    let mut ms = types
        .iter()
        .map(|t| subst(t, b, shadow))
        .collect::<Option<Vec<_>>>()?;
    Some(match ms.len() {
        0 => None,
        1 => ms.pop(),
        _ => Some(Ty::Union(ms)),
    })
}
