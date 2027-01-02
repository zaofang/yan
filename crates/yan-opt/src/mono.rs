//! Monomorphization (R772): each generic `fn` instance a non-generic item reaches becomes an
//! `inst fn` item with the type parameters replaced. Calls keep their text: `id[i64](x)` names
//! `inst fn id[i64]`. Generic `fn` definitions do not appear in the output.
//!
//! An impl with type parameters (10.2, RFC 0114) is instantiated the same way: a method call
//! whose receiver has a type the impl's for-type matches gives one impl of that type. A method
//! with type parameters of its own leaves its impl and becomes an `inst fn` named by the
//! receiver's type, whose arguments come first: `inst fn Pair.join[Tag, Other]`. Its calls are
//! renamed to match.

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;
use yan_core::bindings;
use yan_core::hash::{self, ItemHash};
use yan_diag::{Diagnostic, Span};

use crate::{Error, impls};

/// Nested instances allowed before polymorphic recursion is E275.
pub const DEPTH: usize = yan_core::budget::INSTANCE_DEPTH;

/// The generic item's identity hash and its arguments' canonical text.
type Key = (ItemHash, Vec<String>);

#[derive(Clone)]
pub(crate) struct Found {
    pub(crate) def: usize,
    pub(crate) args: Vec<TArg>,
    /// The generic method of the impl `def`, by index; `args` are then the impl's arguments
    /// followed by the method's.
    pub(crate) method: Option<usize>,
    pub(crate) at: Span,
    /// The literals given for the `comptime` parameters that are no function.
    pub(crate) lits: Vec<Literal>,
}

pub fn monomorphize(file: &str, m: &Module) -> Result<Module, Error> {
    monomorphize_with_origins(file, m, |_, _, _| {})
}

/// Track the source item and optional source method index of each emitted instance.
pub fn monomorphize_with_origins(
    file: &str,
    m: &Module,
    instance: impl FnMut(&ItemKind, Option<usize>, &ItemKind),
) -> Result<Module, Error> {
    mono_with_budget(file, m, crate::budget::Instances::new(), instance)
}

fn mono_with_budget(
    file: &str,
    m: &Module,
    budget: crate::budget::Instances,
    mut instance: impl FnMut(&ItemKind, Option<usize>, &ItemKind),
) -> Result<Module, Error> {
    let hashes = hash::hash_module(m).map_err(|e| Error::Unsupported(e.to_string()))?;
    let generic: HashMap<String, usize> = m
        .items
        .iter()
        .enumerate()
        .filter_map(|(i, it)| match &it.kind {
            ItemKind::Fn(f) if is_generic(f) => Some((f.path.join("."), i)),
            _ => None,
        })
        .collect();
    let comptime_at: HashMap<usize, Vec<usize>> = generic
        .values()
        .map(|&i| {
            let ItemKind::Fn(f) = &m.items[i].kind else {
                unreachable!("`generic` holds fns")
            };
            (i, comptime_params(f))
        })
        .collect();
    let takes_fn: HashMap<String, Vec<usize>> = (m.items.iter())
        .filter_map(|it| {
            let ItemKind::Fn(f) = &it.kind else {
                return None;
            };
            let at = f.params.iter().enumerate().filter(|(_, p)| known_fn(p));
            let at: Vec<usize> = at.map(|(i, _)| i).collect();
            (!at.is_empty()).then(|| (f.path.join("."), at))
        })
        .collect();
    let callees = Callees {
        generic,
        comptime_at,
        takes_fn,
    };
    let impls = impls::Table::new(m);
    let mut mono = Mono {
        file,
        m,
        keys: HashMap::new(),
        insts: Vec::new(),
        budget,
    };
    let mut items = Vec::new();
    let ctors = yan_check::own::ctors(&m.items);
    let none = HashMap::new();
    for it in &m.items {
        if matches!(&it.kind, ItemKind::Fn(f) if is_generic(f))
            || matches!(&it.kind, ItemKind::Impl(i) if !i.tparams.is_empty())
        {
            continue;
        }
        let mut it = it.clone();
        without_generic_methods(&mut it.kind);
        let mut w = Walk::new(file, m, &none, &callees, &impls, &ctors);
        w.item(&mut it.kind);
        w.finish()?;
        mono.add(w.found, 1, &hashes)?;
        items.push(it);
    }
    // Instances are built in the order they are first reached; building one can add more.
    let mut done = 0;
    while done < mono.insts.len() {
        let (
            Found {
                def,
                method,
                args,
                lits,
                ..
            },
            depth,
        ) = mono.insts[done].clone();
        let it = &m.items[def];
        let (env, mut kind) = match (&it.kind, method) {
            (ItemKind::Fn(f), _) => {
                let mut def = FnDef {
                    tparams: Vec::new(),
                    ..f.clone()
                };
                bind_comptime_values(&mut def, &f.tparams, &args, lits, it.span);
                let env = yan_core::subst::env(&f.tparams, &args);
                (env, ItemKind::Inst(Inst { args, def }))
            }
            (ItemKind::Impl(i), None) => {
                let mut one = ItemKind::Impl(Impl {
                    tparams: Vec::new(),
                    ..i.clone()
                });
                without_generic_methods(&mut one);
                (yan_core::subst::env(&i.tparams, &args), one)
            }
            (ItemKind::Impl(i), Some(k)) => {
                let f = &i.fns[k];
                let (of_impl, of_method) = args.split_at(i.tparams.len());
                let mut env = yan_core::subst::env(&i.tparams, of_impl);
                let for_ty = yan_core::subst::apply(&i.for_ty, &i.tparams, of_impl);
                env.extend(yan_core::subst::env(&f.tparams, of_method));
                let m = f.path.join(".");
                let Some((path, of_type)) = impls::instance_name(&for_ty, &m) else {
                    return Err(Error::Unsupported(format!(
                        "a generic method of an impl for `{}`",
                        yan_core::type_text(&for_ty)
                    )));
                };
                let def = FnDef {
                    tparams: Vec::new(),
                    path: impls.generated_path(path, i, &m),
                    ..f.clone()
                };
                let args = of_type
                    .into_iter()
                    .chain(of_method.iter().cloned())
                    .collect();
                (env, ItemKind::Inst(Inst { args, def }))
            }
            _ => unreachable!("only generic fns and impls are instantiated"),
        };
        let mut w = Walk::new(file, m, &env, &callees, &impls, &ctors);
        w.item(&mut kind);
        w.finish()?;
        mono.add(w.found, depth + 1, &hashes)?;
        instance(&it.kind, method, &kind);
        items.push(Item {
            attrs: it.attrs.clone(),
            kind,
            span: it.span,
        });
        done += 1;
    }
    Ok(Module {
        header: m.header.clone(),
        path: m.path.clone(),
        items,
    })
}

/// A method with type parameters is instantiated per call, apart from its impl.
fn without_generic_methods(k: &mut ItemKind) {
    if let ItemKind::Impl(i) = k {
        i.fns.retain(|f| f.tparams.is_empty());
    }
}

fn is_generic(f: &FnDef) -> bool {
    (!f.tparams.is_empty() || !comptime_params(f).is_empty()) && f.body.is_some()
}

/// Indexes of the `comptime` value parameters that an instance has a literal for. A function stays a parameter: it holds
/// what it captured as it was then, and `yan_mir::known` copies the instance for each one it is given.
fn comptime_params(f: &FnDef) -> Vec<usize> {
    f.params
        .iter()
        .enumerate()
        .filter(|(_, p)| matches!(p, Param::Value { comptime: true, ty, .. } if !is_fn(ty)))
        .map(|(i, _)| i)
        .collect()
}

fn is_fn(t: &Type) -> bool {
    matches!(t, Type::Fn(_))
}

fn known_fn(p: &Param) -> bool {
    matches!(p, Param::Value { comptime: true, ty, .. } if is_fn(ty))
}

/// Drops the `comptime` value parameters of an instance and binds each to its argument at the
/// top of the body; the instance is then keyed by the value, so the binding is a constant.
/// A contract is taken in the parameters' scope, before the body binds anything, so the
/// value replaces the parameter there. `args` are the instance's arguments, types first.
fn bind_comptime_values(
    def: &mut FnDef,
    tparams: &[TParam],
    args: &[TArg],
    lits: Vec<Literal>,
    span: Span,
) {
    let mut binds = Vec::new();
    let mut vals = lits.into_iter();
    let mut lits = HashMap::new();
    let inst = |t: &Type| yan_core::subst::apply(t, tparams, &args[..tparams.len()]);
    def.params.retain(|p| match p {
        Param::Value {
            comptime: true,
            name,
            ty,
            ..
        } if !is_fn(ty) => {
            let lit = vals.next().expect("one for each at the call");
            lits.insert(name.clone(), (lit.clone(), inst(ty)));
            binds.push(Stmt {
                kind: StmtKind::Let {
                    mutable: false,
                    pat: Pat::Bind(name.clone()),
                    pat_span: span,
                    ty: ty.clone(),
                    rhs: Rhs::Atom(Atom::Lit(lit, span)),
                    rhs_span: span,
                },
                span,
            });
            false
        }
        _ => true,
    });
    if let Some(b) = &mut def.body {
        b.stmts.splice(0..0, binds);
    }
    for e in contract_exprs(&mut def.contracts) {
        // A bare literal takes no type from its place, so one of another integer type than
        // `i64` keeps its parameter's through a checked add of 0.
        if let Expr::Atom(Atom::Name(n, s)) = e
            && let Some((Literal::Int(v), Type::Named(t))) = lits.get(n)
            && let [t] = t.path.as_slice()
            && INTS.contains(&t.as_str())
            && t != "i64"
        {
            let lit = |v: &str| Arg::Value(Conv::Let, Atom::Lit(Literal::Int(v.into()), *s), *s);
            *e = Expr::Call(Call {
                path: vec![format!("add_checked_{t}")],
                span: *s,
                targs: Vec::new(),
                args: vec![lit(v), lit("0")],
            });
            continue;
        }
        let atoms: Vec<&mut Atom> = match e {
            Expr::Atom(a) => vec![a],
            Expr::Call(c) => c
                .args
                .iter_mut()
                .filter_map(|a| match a {
                    Arg::Value(_, a, _) => Some(a),
                    // A contract takes no place argument (E017).
                    Arg::Place(..) | Arg::Cap(..) => None,
                })
                .collect(),
        };
        for a in atoms {
            if let Atom::Name(n, s) = a
                && let Some((v, _)) = lits.get(n)
            {
                *a = Atom::Lit(v.clone(), *s);
            }
        }
    }
}

const INTS: [&str; 10] = [
    "i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128",
];

/// The expressions a contract evaluates in the parameters' scope; an `example` stands alone.
fn contract_exprs(cs: &mut [Contract]) -> impl Iterator<Item = &mut Expr> {
    cs.iter_mut().flat_map(|k| -> Vec<&mut Expr> {
        match k {
            Contract::Requires(e) | Contract::Ensures(e) => vec![e],
            Contract::Decreases(es) => es.iter_mut().collect(),
            Contract::Cost { steps, alloc } => steps.iter_mut().chain(alloc.iter_mut()).collect(),
            Contract::Example(..) => Vec::new(),
        }
    })
}

struct Mono<'a> {
    file: &'a str,
    m: &'a Module,
    keys: HashMap<Key, usize>,
    /// Each instance and its nesting depth.
    insts: Vec<(Found, usize)>,
    budget: crate::budget::Instances,
}

impl Mono<'_> {
    fn add(
        &mut self,
        found: Vec<Found>,
        depth: usize,
        hashes: &[hash::Hashed],
    ) -> Result<(), Error> {
        for f in found {
            let Found {
                def,
                ref args,
                method,
                at,
                ..
            } = f;
            let name = match (&self.m.items[def].kind, method) {
                (ItemKind::Fn(f), _) => {
                    let name = f.path.join(".");
                    if f.tparams.iter().any(|t| t.kind == Kind::Dim) {
                        return Err(Error::Unsupported("a Dim type parameter".into()));
                    }
                    if f.tparams.len() + comptime_params(f).len() != args.len() {
                        return Err(Error::Unsupported(format!(
                            "call of `{name}` without its type arguments"
                        )));
                    }
                    name
                }
                (ItemKind::Impl(i), None) => format!("impl {}", i.trait_.path.join(".")),
                (ItemKind::Impl(i), Some(k)) => {
                    let f = &i.fns[k];
                    let name = f.path.join(".");
                    if f.tparams.iter().any(|t| t.kind != Kind::Type)
                        || !comptime_params(f).is_empty()
                    {
                        return Err(Error::Unsupported(format!(
                            "the generic method `{name}` with a parameter that is not a type"
                        )));
                    }
                    if i.tparams.len() + f.tparams.len() != args.len() {
                        return Err(Error::Unsupported(format!(
                            "call of `{name}` without its type arguments"
                        )));
                    }
                    name
                }
                _ => unreachable!("only generic fns and impls are found"),
            };
            // No type's text starts with a dot, so a method's key is no impl's.
            let text = method
                .map(|_| format!(".{name}"))
                .into_iter()
                .chain(args.iter().map(|a| match a {
                    TArg::Type(t) => yan_core::type_text(t),
                    TArg::Nat(n) => n.clone(),
                }))
                .collect();
            let key: Key = (hashes[def].identity, text);
            if self.keys.contains_key(&key) {
                continue;
            }
            if depth > DEPTH {
                let d = Diagnostic::error(
                    "E275",
                    self.file,
                    at,
                    "",
                    yan_diag::message(
                        "E275",
                        &[("name", &name.to_string()), ("depth", &DEPTH.to_string())],
                    ),
                )
                .with_item(name);
                return Err(Error::Diag(Box::new(d)));
            }
            let prototype = &self.m.items[def].kind;
            let nodes = match (prototype, method) {
                (ItemKind::Fn(f), _) => crate::budget::fn_nodes(f),
                (ItemKind::Impl(i), Some(k)) => crate::budget::fn_nodes(&i.fns[k]),
                (ItemKind::Impl(i), None) => i
                    .fns
                    .iter()
                    .map(crate::budget::fn_nodes)
                    .fold(1, usize::saturating_add),
                _ => unreachable!(),
            };
            let ty_nodes = crate::budget::arg_nodes(args).max(1);
            if !self.budget.admit(nodes.saturating_mul(ty_nodes)) {
                return Err(crate::budget_error(
                    self.file,
                    at,
                    &format!(
                        "generic specialization of `{name}` exceeding its instance or node budget"
                    ),
                ));
            }
            self.keys.insert(key, self.insts.len());
            self.insts.push((f, depth));
        }
        Ok(())
    }
}

/// What a call needs to know of the function that it names.
struct Callees {
    /// The generic functions, by name.
    generic: HashMap<String, usize>,
    /// The `comptime` value parameter indexes of each of those.
    comptime_at: HashMap<usize, Vec<usize>>,
    /// The `comptime` function parameters of each function that has some.
    takes_fn: HashMap<String, Vec<usize>>,
}

/// What the names in scope have, where an inner scope may give a name something else.
struct Scoped<V> {
    map: HashMap<Name, V>,
    /// What each name had before, latest last.
    undo: Vec<(Name, Option<V>)>,
}

impl<V> Default for Scoped<V> {
    fn default() -> Self {
        Scoped {
            map: HashMap::new(),
            undo: Vec::new(),
        }
    }
}

impl<V> std::ops::Deref for Scoped<V> {
    type Target = HashMap<Name, V>;

    fn deref(&self) -> &Self::Target {
        &self.map
    }
}

impl<V> Scoped<V> {
    /// Gives `n` the value `v`, or none.
    fn set(&mut self, n: Name, v: Option<V>) {
        let old = match v {
            Some(v) => self.map.insert(n.clone(), v),
            None => self.map.remove(&n),
        };
        self.undo.push((n, old));
    }

    fn back_to(&mut self, len: usize) {
        for (n, old) in self.undo.drain(len..).rev() {
            match old {
                Some(v) => self.map.insert(n, v),
                None => self.map.remove(&n),
            };
        }
    }
}

/// What a local is, where its binding says it.
enum Known {
    /// A closure that a `let` names, or a `comptime` function parameter, which was given one.
    Closure,
    Lit(Literal),
    No,
}

impl Known {
    fn of(rhs: &Rhs, mutable: bool) -> Self {
        match rhs {
            Rhs::Closure(_) => Known::Closure,
            Rhs::Atom(Atom::Lit(l, _)) if !mutable => Known::Lit(l.clone()),
            _ => Known::No,
        }
    }
}

/// Replaces type parameters by `env` and collects the calls that name generic fns.
struct Walk<'a> {
    file: &'a str,
    m: &'a Module,
    env: &'a HashMap<String, TArg>,
    callees: &'a Callees,
    found: Vec<Found>,
    err: Option<Error>,
    /// Declared types of the locals in scope, where they are known; `local` alone writes this and `known`.
    locals: Scoped<Type>,
    /// What each local in scope is. A name that is not here is no local.
    known: Scoped<Known>,
    impls: &'a impls::Table<'a>,
    /// The types whose generic `drop`s are in `found`.
    dropped: HashSet<String>,
    ctors: &'a yan_check::own::Ctors,
}

impl<'a> Walk<'a> {
    fn new(
        file: &'a str,
        m: &'a Module,
        env: &'a HashMap<String, TArg>,
        callees: &'a Callees,
        impls: &'a impls::Table<'a>,
        ctors: &'a yan_check::own::Ctors,
    ) -> Self {
        Walk {
            impls,
            ctors,
            file,
            m,
            env,
            callees,
            found: Vec::new(),
            err: None,
            locals: Scoped::default(),
            known: Scoped::default(),
            dropped: HashSet::new(),
        }
    }

    fn finish(&mut self) -> Result<(), Error> {
        self.err.take().map_or(Ok(()), Err)
    }

    fn item(&mut self, k: &mut ItemKind) {
        match k {
            ItemKind::Fn(f) | ItemKind::Gen(f) => self.func(f),
            ItemKind::Inst(i) => self.func(&mut i.def),
            ItemKind::Impl(i) => {
                self.targs(&mut i.trait_.args);
                self.ty(&mut i.for_ty);
                i.assoc.iter_mut().for_each(|(_, t)| self.ty(t));
                i.fns.iter_mut().for_each(|f| self.func(f));
            }
            ItemKind::Test(t) => self.block(&mut t.body),
            _ => {}
        }
    }

    fn func(&mut self, f: &mut FnDef) {
        self.scope(|w| w.func_in_scope(f));
    }

    fn func_in_scope(&mut self, f: &mut FnDef) {
        f.params.iter_mut().for_each(|p| self.param(p));
        self.ty(&mut f.ret);
        if let Some(t) = &mut f.fail {
            self.ty(t);
        }
        for c in &mut f.contracts {
            match c {
                Contract::Requires(e) | Contract::Ensures(e) | Contract::Example(e, _) => {
                    self.expr(e)
                }
                Contract::Decreases(es) => es.iter_mut().for_each(|e| self.expr(e)),
                Contract::Cost { steps, alloc } => {
                    steps.iter_mut().chain(alloc).for_each(|e| self.expr(e))
                }
            }
        }
        if let Some(b) = &mut f.body {
            self.block(b);
        }
    }

    fn param(&mut self, p: &mut Param) {
        let known = match known_fn(p) {
            true => Known::Closure,
            false => Known::No,
        };
        match p {
            Param::Value { name, ty, .. } => {
                self.ty(ty);
                self.local(name.clone(), Some(ty.clone()), known);
            }
            Param::Cap { name, ty, .. } => {
                self.targs(&mut ty.args);
                self.local(name.clone(), None, Known::No);
            }
        }
    }

    /// Binds the local `n`, which hides what had the name.
    fn local(&mut self, n: Name, ty: Option<Type>, known: Known) {
        self.locals.set(n.clone(), ty);
        self.known.set(n, Some(known));
    }

    /// Binds what the pattern `p` at `site` binds, of those that `of` keeps, where the value has the type `ty`, if
    /// that is known, and is `known`.
    fn pattern(
        &mut self,
        (p, site): (&Pat, bindings::Site),
        ty: Option<&Type>,
        known: Known,
        of: impl Fn(&Name) -> bool,
    ) {
        let whole = site == bindings::Site::Let;
        let mut names = Vec::new();
        crate::unshadow::binders(p, whole, self.ctors.variants(), &mut names);
        let mut types = HashMap::new();
        if let Some(t) = ty {
            bindings::bind(self.m, p, t, site, &mut |n, t| {
                types.insert(n.clone(), t.clone());
            });
        }
        for n in names.into_iter().filter(|n| of(n)) {
            let ty = types.remove(&n);
            self.local(n, ty, Known::No);
        }
        if let Pat::Bind(n) = p
            && whole
            && of(n)
        {
            self.known.set(n.clone(), Some(known));
        }
    }

    /// Binds what the join points of the branches of a `par` bind for what comes after it (`bindings::jp_exports`).
    fn exported(&mut self, blocks: &[Block], jps: &HashMap<*const Stmt, Vec<Name>>) {
        for s in blocks.iter().flat_map(|b| &b.stmts) {
            match &s.kind {
                StmtKind::Let {
                    pat,
                    ty,
                    rhs,
                    mutable,
                    ..
                } if let Some(names) = jps.get(&std::ptr::from_ref(s)) => {
                    let p = (pat, bindings::Site::Let);
                    self.pattern(p, Some(ty), Known::of(rhs, *mutable), |n| names.contains(n));
                }
                StmtKind::Jp { body, .. } => self.exported(std::slice::from_ref(body), jps),
                _ => {}
            }
        }
    }

    fn ty(&mut self, t: &mut Type) {
        let env = self.env;
        yan_core::subst::ty(t, env, &mut |e| self.expr(e));
        self.impls.drops(t, &mut self.dropped, &mut self.found);
    }

    fn targs(&mut self, args: &mut [TArg]) {
        let env = self.env;
        yan_core::subst::targs(args, env, &mut |e| self.expr(e));
    }

    fn call(&mut self, c: &mut Call) {
        self.targs(&mut c.targs);
        let name = c.path.join(".");
        for &i in self.callees.takes_fn.get(&name).into_iter().flatten() {
            self.given_closure(&name, c.args.get(i));
        }
        let Some(&def) = self.callees.generic.get(&name) else {
            let found = self
                .impls
                .instance(c, &self.locals)
                .and_then(|i| Ok((i, self.impls.method_instance(c, &self.locals)?)));
            match found {
                Ok((i, m)) => self.found.extend(i.into_iter().chain(m)),
                Err(e) => drop(self.err.get_or_insert(e)),
            }
            return;
        };
        // A `comptime` argument moves from the call's arguments to its type arguments.
        let mut lits = Vec::new();
        for &i in self.callees.comptime_at[&def].iter().rev() {
            let given = match c.args.get(i) {
                Some(Arg::Value(_, Atom::Lit(l, _), _)) => Some(l),
                Some(Arg::Value(_, Atom::Name(n, _), _)) => match self.known.get(n) {
                    Some(Known::Lit(l)) => Some(l),
                    Some(_) => None,
                    None => self.constant(n),
                },
                _ => None,
            };
            let Some(l) = given else {
                self.err.get_or_insert(Error::Unsupported(format!(
                    "a `comptime` argument of `{name}` that is not a literal"
                )));
                return;
            };
            lits.push(l.clone());
            c.args.remove(i);
        }
        lits.reverse();
        c.targs.extend(lits.iter().map(|l| {
            TArg::Nat(match l {
                Literal::Int(n) => n.clone(),
                l => yan_core::const_text(&ConstVal::Lit(l.clone())),
            })
        }));
        self.found.push(Found {
            def,
            args: c.targs.clone(),
            method: None,
            at: c.span,
            lits,
        });
    }

    /// The literal that the constant `name` of the module is.
    fn constant(&self, name: &str) -> Option<&'a Literal> {
        self.m.items.iter().find_map(|it| match &it.kind {
            ItemKind::Const(c) if matches!(c.path.as_slice(), [n] if n == name) => match &c.value {
                ConstVal::Lit(l) => Some(l),
                _ => None,
            },
            _ => None,
        })
    }

    /// E263 where the argument `a` for a `comptime` function parameter of `function` is no closure that a `let` names.
    fn given_closure(&mut self, function: &str, a: Option<&Arg>) {
        if let Some(Arg::Value(_, Atom::Name(name, span), _)) = a
            && !matches!(self.known.get(name), Some(Known::Closure))
        {
            let msg = yan_diag::message("E263", &[("name", name), ("function", function)]);
            let d = Diagnostic::error("E263", self.file, *span, "", msg);
            self.err.get_or_insert(Error::Diag(Box::new(d)));
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        if let Expr::Call(c) = e {
            self.call(c);
        }
    }

    fn block(&mut self, b: &mut Block) {
        self.scope(|w| b.stmts.iter_mut().for_each(|s| w.stmt(&mut s.kind)));
    }

    /// Runs `f`, and takes back what it bound.
    fn scope(&mut self, f: impl FnOnce(&mut Self)) {
        let at = (self.locals.undo.len(), self.known.undo.len());
        f(self);
        self.locals.back_to(at.0);
        self.known.back_to(at.1);
    }

    fn stmt(&mut self, s: &mut StmtKind) {
        match s {
            StmtKind::Let {
                pat,
                ty,
                rhs,
                mutable,
                ..
            } => {
                self.ty(ty);
                self.rhs(rhs);
                self.view_copy(ty, rhs);
                let known = Known::of(rhs, *mutable);
                self.pattern((pat, bindings::Site::Let), Some(ty), known, |_| true);
            }
            StmtKind::Assign { place, rhs, .. } => {
                self.rhs(rhs);
                let ty = (self.locals.get(&place.root))
                    .and_then(|t| yan_core::lent::place_ty(self.m, t, &place.projs));
                if let Some(t) = ty {
                    self.view_copy(&t, rhs);
                }
            }
            StmtKind::Rhs(rhs) => self.rhs(rhs),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.block(then);
                if let Some(b) = els {
                    self.block(b);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                let ty = match scrutinee {
                    Atom::Name(n, _) => self.locals.get(n).cloned(),
                    Atom::Lit(..) => None,
                };
                for (p, b) in arms {
                    self.scope(|w| {
                        w.pattern((p, bindings::Site::Test), ty.as_ref(), Known::No, |_| true);
                        w.block(b);
                    });
                }
            }
            StmtKind::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants.iter_mut().for_each(|e| self.expr(e));
                decreases.iter_mut().for_each(|e| self.expr(e));
                self.block(body);
            }
            StmtKind::Jp { params, body, .. } => {
                self.scope(|w| {
                    params.iter_mut().for_each(|p| w.param(p));
                    w.block(body);
                });
            }
            StmtKind::Become(c) => self.call(c),
            StmtKind::With { name, body, .. } => self.scope(|w| {
                w.local(name.clone(), None, Known::No);
                w.block(body);
            }),
            StmtKind::Deadline { body, .. } | StmtKind::Unsafe(body) => self.block(body),
            // What the branches bind stays in scope after a `par` that each of them falls through (R427).
            StmtKind::Par { blocks, .. } if bindings::par_exports(blocks) => {
                for s in blocks.iter_mut().flat_map(|b| &mut b.stmts) {
                    self.stmt(&mut s.kind);
                }
                let jps = bindings::jp_exports(self.m, blocks);
                self.exported(blocks, &jps);
            }
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| self.block(b)),
            StmtKind::ComptimeFor { name, ty, body, .. } => {
                self.ty(ty);
                self.scope(|w| {
                    w.local(name.clone(), None, Known::No);
                    w.block(body);
                });
            }
            StmtKind::Assert(e) => self.expr(e),
            StmtKind::Reuse { ctor, .. } => self.ctor(ctor),
            StmtKind::Break { .. }
            | StmtKind::Continue { .. }
            | StmtKind::Jump { .. }
            | StmtKind::Ret(_)
            | StmtKind::Fail(_)
            | StmtKind::Yield(_)
            | StmtKind::Unreachable
            | StmtKind::Asm { .. }
            | StmtKind::Drop(_) => {}
        }
    }

    fn rhs(&mut self, r: &mut Rhs) {
        match r {
            Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => self.call(c),
            Rhs::Ctor(c) => self.ctor(c),
            Rhs::Closure(c) => self.scope(|w| {
                c.params.iter_mut().for_each(|p| w.param(p));
                w.ty(&mut c.ret);
                if let Some(t) = &mut c.fail {
                    w.ty(t);
                }
                w.block(&mut c.body);
            }),
            Rhs::Atom(_)
            | Rhs::Proj(_)
            | Rhs::Copy(_)
            | Rhs::Move(_)
            | Rhs::Dyn { .. }
            | Rhs::Widen { .. } => {}
        }
    }

    /// A `copy` whose value, of type `ty`, is a view copies where the view points: a copy of a
    /// `MutView` (R1542), or of a type parameter this instance makes a view (R1534). It reads the
    /// place, so every `copy` left of a place `yan-mir` lays out as a view is the owned value
    /// a `View` or `StrView` shows (4.2).
    fn view_copy(&self, ty: &Type, rhs: &mut Rhs) {
        if let Rhs::Copy(p) = rhs
            && self.ctors.is_view(ty)
            && !self.ctors.is_arena_ref(ty)
        {
            *rhs = Rhs::Proj(p.clone());
        }
    }

    fn ctor(&mut self, c: &mut Ctor) {
        if let Ctor::Named { targs, .. } = c {
            self.targs(targs);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn opt(src: &str) -> Result<Module, Error> {
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        monomorphize("t.yir", &m)
    }

    #[test]
    fn rejects_before_admitting_a_new_generic_instance() {
        let src = "module t\nfn id[T: Type](let x: T) -> T {\n ret x\n}\nfn main() -> Unit {\n let x: i64 = id[i64](let 1)\n ret ()\n}\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let budget = crate::budget::Instances {
            instances: yan_core::budget::Work::new(0),
            nodes: yan_core::budget::Work::new(100),
        };
        let Err(Error::Diag(d)) = mono_with_budget("t.yir", &m.unwrap(), budget, |_, _, _| {})
        else {
            panic!("expected an instance budget diagnostic");
        };
        assert!(d.message.contains("instance or node budget"));
    }

    #[test]
    fn a_copy_that_is_a_view_reads_its_place() {
        // `copy` of a view is the owned list it shows (4.2), but `copy x` of a `T` the instance
        // makes `View[i64]` copies the view itself (R1534), and so does a copy of a `MutView`
        // (R1542), so each reads its place; a `copy` of a `View` to a list, and of `T` at a
        // list, stays.
        let src = "module t\n\
            fn dup[T: Type](let x: T) -> T {\n let y: T = copy x\n var z: T = copy x\n z = copy x\n ret y\n}\n\
            fn own(let v: View[i64]) -> List[i64] {\n let l: List[i64] = copy v\n ret l\n}\n\
            fn twin(let m: MutView[i64]) -> Unit {\n let w: MutView[i64] = copy m\n ret ()\n}\n\
            fn main() -> Unit {\n let xs: List[i64] = std.list.new[i64]()\n\
             let v: View[i64] = std.list.view[i64](let xs)\n let w: View[i64] = dup[View[i64]](let v)\n\
             let l: List[i64] = dup[List[i64]](let xs)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        let inst = |head: &str| {
            let at = text.find(head).unwrap_or_else(|| panic!("{head}: {text}"));
            text[at..].split("\n}\n").next().unwrap().to_owned()
        };
        let view = inst("inst fn dup[View[i64]]");
        assert!(view.contains("let y: View[i64] = x\n"), "{view}");
        assert!(view.contains("var z: View[i64] = x\n"), "{view}");
        assert!(view.contains("    z = x\n"), "{view}");
        assert!(!view.contains("copy"), "{view}");
        let list = inst("inst fn dup[List[i64]]");
        assert!(list.contains("let y: List[i64] = copy x"), "{list}");
        assert!(text.contains("let l: List[i64] = copy v"), "{text}");
        assert!(text.contains("let w: MutView[i64] = m\n"), "{text}");
    }

    #[test]
    fn replaces_generic_fns_by_their_instances() {
        let src = "module t\n\
            fn id[T: Type](let x: T) -> T {\n ret x\n}\n\
            fn twice[T: Type](let x: T) -> T {\n let y: T = id[T](let x)\n ret y\n}\n\
            fn main() -> Unit {\n let a: i64 = twice[i64](let 1)\n let b: Str = id[Str](let \"s\")\n\
             let c: i64 = id[i64](let a)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(!text.contains("fn id[T"), "{text}");
        let insts: Vec<&str> = text.lines().filter(|l| l.starts_with("inst fn")).collect();
        assert_eq!(
            insts,
            [
                "inst fn twice[i64](let x: i64) -> i64 {",
                "inst fn id[Str](let x: Str) -> Str {",
                "inst fn id[i64](let x: i64) -> i64 {",
            ]
        );
        assert!(text.contains("let y: i64 = id[i64](let x)"), "{text}");
        let again = yan_core::parse("t.yir", &text)
            .0
            .expect("optimized Yan Core parses");
        assert_eq!(yan_core::print(&again), text);
    }

    #[test]
    fn generic_methods_keep_the_selected_trait() {
        let src = "module t
record Tag { n: i64 }
trait A { fn get[T: Type](let self: Self, let x: T) -> i64 }
trait B { fn get[T: Type](let self: Self, let x: T) -> i64 }
impl A for Tag { fn get[T: Type](let self: Tag, let x: T) -> i64 { ret 1 } }
impl B for Tag { fn get[T: Type](let self: Tag, let x: T) -> i64 { ret 2 } }
fn main() -> i64 {
    let t: Tag = Tag { n: 0 }
    let a: i64 = A.get[i64](let t, let 0)
    let b: i64 = B.get[i64](let t, let 0)
    ret b
}
";
        let text = yan_core::print(&opt(src).unwrap());
        assert!(text.contains("inst fn Tag.A.get[i64]"));
        assert!(text.contains("inst fn Tag.B.get[i64]"));
    }

    #[test]
    fn instantiates_generic_methods_at_the_receiver_and_the_call() {
        let src = "module t\n\
            record Pair[T: Type] { a: T, b: T }\n\
            record Tag { n: i64 }\n\
            trait Joined {\n fn join[U: Type](let self: Self, let x: U) -> U\n}\n\
            impl Joined for Tag {\n fn join[U: Type](let self: Tag, let x: U) -> U {\n\
             ret x\n }\n}\n\
            impl[T: Type] Joined for Pair[T] {\n\
             fn join[U: Type](let self: Pair[T], let x: U) -> U {\n\
             let a: T = self.a\n ret x\n }\n}\n\
            fn through[J: Type is Joined](let j: J) -> i64 {\n\
             let n: i64 = join[i64](let j, let 1)\n ret n\n}\n\
            fn main() -> Unit {\n let t: Tag = Tag { n: 1 }\n\
             let p: Pair[Tag] = Pair[Tag] { a: t, b: t }\n\
             let a: i64 = Tag.join[i64](let t, let 1)\n\
             let b: Tag = join[Tag](let p, let t)\n\
             let c: i64 = through[Pair[Tag]](let p)\n\
             let d: i64 = through[Tag](let t)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        let insts: Vec<&str> = text.lines().filter(|l| l.starts_with("inst")).collect();
        assert_eq!(
            insts,
            [
                "inst fn Tag.join[i64](let self: Tag, let x: i64) -> i64 {",
                "inst fn Pair.join[Tag, Tag](let self: Pair[Tag], let x: Tag) -> Tag {",
                "inst fn through[Pair[Tag]](let j: Pair[Tag]) -> i64 {",
                "inst fn through[Tag](let j: Tag) -> i64 {",
                "inst fn Pair.join[Tag, i64](let self: Pair[Tag], let x: i64) -> i64 {",
            ]
        );
        assert!(
            text.contains("let n: i64 = Pair.join[Tag, i64](let j, let 1)"),
            "{text}"
        );
        assert!(
            !text.contains("    fn join[U: Type](let self: Tag"),
            "{text}"
        );
        let again = yan_core::parse("t.yir", &text)
            .0
            .expect("optimized Yan Core parses");
        assert_eq!(yan_core::print(&again), text);
        // A renamed call names the same instance when it is walked again.
        let twice = monomorphize("t.yir", &again).expect("specializes again");
        assert_eq!(yan_core::print(&twice), text);
    }

    #[test]
    fn instantiates_generic_impls_at_the_receivers_a_call_reaches() {
        let src = "module t\n\
            record Pair[T: Type] { a: T, b: T }\n\
            trait Shown {\n fn text(let self: Self) -> Str\n}\n\
            impl Shown for i64 {\n fn text(let self: i64) -> Str {\n ret \"i\"\n }\n}\n\
            impl[T: Type is Shown] Shown for Pair[T] {\n fn text(let self: Pair[T]) -> Str {\n\
             let x: T = self.a\n let s: Str = text(let x)\n ret s\n }\n}\n\
            fn show[U: Type is Shown](let x: U) -> Str {\n let s: Str = text(let x)\n ret s\n}\n\
            fn main() -> Unit {\n let p: Pair[i64] = Pair[i64] { a: 1, b: 2 }\n\
             let q: Pair[Pair[i64]] = Pair[Pair[i64]] { a: p, b: p }\n\
             let s: Str = show[Pair[Pair[i64]]](let q)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(!text.contains("impl[T"), "{text}");
        let impls: Vec<&str> = text.lines().filter(|l| l.starts_with("impl")).collect();
        assert_eq!(
            impls,
            [
                "impl Shown for i64 {",
                "impl Shown for Pair[Pair[i64]] {",
                "impl Shown for Pair[i64] {",
            ]
        );
        assert!(
            text.contains("fn text(let self: Pair[i64]) -> Str {"),
            "{text}"
        );
        let again = yan_core::parse("t.yir", &text)
            .0
            .expect("optimized Yan Core parses");
        assert_eq!(yan_core::print(&again), text);
    }

    #[test]
    fn polymorphic_recursion_is_e275() {
        let src = "module t\n\
            fn f[T: Type](let x: T) -> Unit {\n let l: List[T] = std.list.new[T]()\n\
             let u: Unit = f[List[T]](let l)\n ret ()\n}\n\
            fn main() -> Unit {\n let u: Unit = f[i64](let 1)\n ret ()\n}\n";
        let Err(Error::Diag(d)) = opt(src) else {
            panic!("expected E275")
        };
        assert_eq!(d.code, "E275");
    }

    #[test]
    fn comptime_values_make_one_instance_each() {
        let src = "module t\n\
            fn scale(comptime let k: i64, let x: i64) -> i64 {\n ret x\n}\n\
            fn sized[comptime n: Nat](let xs: Array[n, f64]) -> Array[n, f64] {\n\
             let ys: Array[n, f64] = copy xs\n ret ys\n}\n\
            fn main() -> Unit {\n let a: i64 = scale(let 3, let 1)\n\
             let b: i64 = scale(let 3, let 2)\n let c: i64 = scale(let 4, let 1)\n\
             let xs: Array[2, f64] = std.array.new[2, f64]()\n\
             let ys: Array[2, f64] = sized[2](let xs)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        let insts: Vec<&str> = text.lines().filter(|l| l.starts_with("inst fn")).collect();
        assert_eq!(
            insts,
            [
                "inst fn scale[3](let x: i64) -> i64 {",
                "inst fn scale[4](let x: i64) -> i64 {",
                "inst fn sized[2](let xs: Array[2, f64]) -> Array[2, f64] {",
            ]
        );
        assert!(text.contains("let k: i64 = 3"), "{text}");
        assert!(text.contains("scale[3](let 2)"), "{text}");
    }

    #[test]
    fn a_comptime_value_replaces_its_parameter_in_the_contracts() {
        let src = "module t\n\
            fn f(comptime let k: i64, let n: i64) -> i64\n requires ge_i64(let k, let 0)\n\
             decreases sub_checked_i64(let k, let n), k\n{\n ret n\n}\n\
            fn main() -> Unit {\n let a: i64 = f(let 5, let 1)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(text.contains("requires ge_i64(let 5, let 0)"), "{text}");
        assert!(
            text.contains("decreases sub_checked_i64(let 5, let n), 5"),
            "{text}"
        );
    }

    #[test]
    fn a_bare_comptime_value_keeps_its_integer_type() {
        let src = "module t\n\
            fn f(comptime let k: u64, let n: u64) -> u64\n decreases k\n{\n ret n\n}\n\
            fn main() -> Unit {\n let a: u64 = f(let 9223372036854775808, let 1)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(
            text.contains("decreases add_checked_u64(let 9223372036854775808, let 0)"),
            "{text}"
        );
    }

    #[test]
    fn a_generic_comptime_value_keeps_its_instance_integer_type() {
        let src = "module t\n\
            fn f[T: Type](comptime let k: T, let n: T) -> T\n\
             decreases k\n{\n ret n\n}\n\
            fn main() -> Unit {\n let r: u64 = f[u64](let 9223372036854775808, let 1)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(
            text.contains("decreases add_checked_u64(let 9223372036854775808, let 0)"),
            "{text}"
        );
    }

    #[test]
    fn a_contract_may_call_a_comptime_function() {
        let src = "module t\n\
            fn apply[T: Type](comptime let f: Fn(let T) -> T, let x: T) -> T\n\
             decreases f(let x)\n{\n ret x\n}\n\
            fn main() -> Unit {\n let g: Fn(let i64) -> i64 = fn [] (let v: i64) -> i64 {\n ret v\n}\n\
             let r: i64 = apply[i64](let g, let 1)\n ret ()\n}\n";
        let text = yan_core::print(&opt(src).expect("specializes"));
        assert!(text.contains("decreases f(let x)"), "{text}");
    }

    #[test]
    fn a_comptime_argument_is_a_literal_or_a_name_for_one() {
        let call = |bind: &str| {
            let src = format!(
                "module t\nconst K: i64 = 3\n\
                 fn scale(comptime let k: i64, let x: i64) -> i64 {{\n ret x\n}}\n\
                 fn main() -> Unit {{\n {bind}\n let a: i64 = scale(let n, let 1)\n\
                 let b: i64 = scale(let K, let 1)\n ret ()\n}}\n"
            );
            opt(&src).map(|m| yan_core::print(&m))
        };
        let text = call("let n: i64 = 4").expect("specializes");
        assert!(text.contains("let a: i64 = scale[4](let 1)"), "{text}");
        assert!(text.contains("let b: i64 = scale[3](let 1)"), "{text}");
        let e = call("var n: i64 = 4");
        assert!(matches!(e, Err(Error::Unsupported(m)) if m.contains("comptime")));
    }

    #[test]
    fn a_name_that_a_pattern_binds_is_no_known_literal() {
        for bound in ["n", "K"] {
            let src = format!(
                "module t\nconst K: i64 = 3\n\
                 fn scale(comptime let k: i64, let x: i64) -> i64 {{\n ret x\n}}\n\
                 fn main() -> Unit {{\n let n: i64 = 4\n let o: Option[i64] = Some {{ value: 7 }}\n\
                 match o {{\n Some {{ value: {bound} }} => {{\n\
                 let a: i64 = scale(let {bound}, let 1)\n}}\n None => {{\n}}\n}}\n ret ()\n}}\n"
            );
            let e = opt(&src);
            assert!(matches!(e, Err(Error::Unsupported(m)) if m.contains("comptime")));
        }
    }

    const APPLY: &str = "module t\n\
        fn apply(comptime let f: Fn(let i64) -> i64, let x: i64) -> i64 {\n\
         let r: i64 = f(let x)\n ret r\n}\n";

    #[test]
    fn a_comptime_function_stays_a_parameter() {
        let src = format!(
            "{APPLY}fn main() -> Unit {{\n let base: i64 = 10\n\
             let add: Fn(let i64) -> i64 = fn [let base](let x: i64) -> i64 {{\n ret x\n}}\n\
             let a: i64 = apply(let add, let 1)\n ret ()\n}}\n"
        );
        let text = yan_core::print(&opt(&src).expect("specializes"));
        assert!(!text.contains("inst fn"), "{text}");
        assert!(text.contains("apply(let add, let 1)"), "{text}");
    }

    #[test]
    fn a_closure_of_an_inner_block_is_out_of_scope_after_it() {
        let src = format!(
            "{APPLY}fn pass(let g: Fn(let i64) -> i64) -> i64 {{\n\
             if true {{\n let g: Fn(let i64) -> i64 = fn [] (let x: i64) -> i64 {{\n ret x\n}}\n\
             let q: i64 = apply(let g, let 1)\n}}\n\
             let r: i64 = apply(let g, let 1)\n ret r\n}}\n"
        );
        let Err(Error::Diag(d)) = opt(&src) else {
            panic!("expected E263")
        };
        assert_eq!((d.code.as_str(), d.span.line), ("E263", 13));
    }

    #[test]
    fn comptime_function_must_be_a_let_bound_closure() {
        let src = format!(
            "{APPLY}fn pass(let g: Fn(let i64) -> i64) -> i64 {{\n\
             let r: i64 = apply(let g, let 1)\n ret r\n}}\n"
        );
        let Err(Error::Diag(d)) = opt(&src) else {
            panic!("expected E263")
        };
        assert_eq!(d.code, "E263");
    }
}
