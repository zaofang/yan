//! `inout` place arguments (RFC 0191 D1). A call may take a field or element `inout`; the
//! backends pass it by value-result, which under exclusivity (4.3) gives the result passing
//! by reference would. [`unlend`] writes each such call as the read of the place into a
//! fresh variable, the call taking that variable `inout`, and the store of the variable back
//! into the place, in argument order: the read runs after the call's other arguments, which
//! are atoms, and the store runs once the call has returned.
//!
//! A call that propagates its failure (`?`) or ends the function (`become`) would leave before
//! the store, and a `let` that binds a place's root, or an assignment into one, would run
//! between the call and the store; Yan Core has none of these (E017), as elaboration catches
//! such a call with `try` or into a temporary first (R765).
//!
//! A call that makes a `MutView` keeps its place: the view borrows the list or `bytearray` where it lies, and is read and
//! written after that call has returned (4.5).

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};

use yan_diag::Span;

use crate::ast::*;
use crate::bindings::{self, Site};

/// Why a place argument cannot be passed: the E017 text and where.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Unlent {
    pub what: &'static str,
    /// The function or test, by its path in the module.
    pub item: String,
    pub at: Span,
}

/// Whether a call of `path` makes a `MutView` of the list or `bytearray` at its argument.
pub fn makes_mut_view(path: &[String]) -> bool {
    matches!(path, [s, l, f] if s == "std" && l == "list" && f == "mut_view")
        || matches!(path, [s, e, b, f] if s == "std" && e == "encoding" && b == "bytearray" && f == "mut_view")
}

/// Whether any call in `m` takes a place argument.
fn has_places(m: &Module) -> bool {
    use crate::path::Node;
    let mut found = false;
    // The walk visits a contract, an assertion and a loop as nodes, not their expressions.
    let mut see = |_: &[u32], n: Node| {
        found |= match n {
            Node::Arg(a) => matches!(a, Arg::Place(..)),
            Node::Contract(c) => contract_exprs(c).any(placed),
            Node::Stmt(s) => match &s.kind {
                StmtKind::Assert(e) => placed(e),
                StmtKind::Loop {
                    invariants,
                    decreases,
                    ..
                } => invariants.iter().chain(decreases).any(placed),
                _ => false,
            },
            _ => false,
        };
    };
    for it in &m.items {
        crate::path::walk(it, &mut see);
        // A trait's `derived` methods are in impl form, which the walk does not reach.
        if let ItemKind::Trait(t) = &it.kind {
            for f in t.derived.iter().flatten() {
                let it = Item {
                    attrs: Vec::new(),
                    kind: ItemKind::Fn(f.clone()),
                    span: it.span,
                };
                crate::path::walk(&it, &mut see);
            }
        }
    }
    found
}

/// The expressions of contract `c`.
fn contract_exprs(c: &Contract) -> impl Iterator<Item = &Expr> {
    let es: Vec<&Expr> = match c {
        Contract::Requires(e) | Contract::Ensures(e) | Contract::Example(e, _) => vec![e],
        Contract::Decreases(es) => es.iter().collect(),
        Contract::Cost { steps, alloc } => steps.iter().chain(alloc).collect(),
    };
    es.into_iter()
}

/// Whether `e` is a call that takes a place argument.
fn placed(e: &Expr) -> bool {
    matches!(e, Expr::Call(c) if c.args.iter().any(|a| matches!(a, Arg::Place(..))))
}

/// `m` with every place argument passed through a variable, as the module comment says, and
/// E017 for each call whose places cannot be: that call keeps them.
pub fn unlend(m: &Module) -> (Cow<'_, Module>, Vec<Unlent>) {
    if !has_places(m) {
        return (Cow::Borrowed(m), Vec::new());
    }
    let text = crate::print(m);
    let taken: HashSet<&str> = text
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .collect();
    let mut out = m.clone();
    let mut w = Walk {
        m,
        taken: &taken,
        next: 0,
        item: String::new(),
        errs: Vec::new(),
    };
    for it in &mut out.items {
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) => w.func(f),
            ItemKind::Inst(i) => w.func(&mut i.def),
            ItemKind::Impl(i) => i.fns.iter_mut().for_each(|f| w.func(f)),
            ItemKind::Trait(t) => (t.sigs.iter_mut())
                .chain(t.derived.iter_mut().flatten())
                .for_each(|f| w.func(f)),
            ItemKind::Test(t) => {
                w.item = t.path.join(".");
                w.block(&mut t.body, &mut HashMap::new());
            }
            _ => {}
        }
    }
    (Cow::Owned(out), w.errs)
}

/// The type of the place `p` whose root has type `root`; `None` where Yan Core does not
/// show it.
pub fn place_ty(m: &Module, root: &Type, projs: &[Proj]) -> Option<Type> {
    let mut t = root.clone();
    for pr in projs {
        while let Type::Refined { ty, .. } = t {
            t = *ty;
        }
        // A tuple's parts are its fields `_0`, `_1`, ...
        if let (Type::Tuple(ts), Proj::Field(f, _)) = (&t, pr) {
            t = (f.strip_prefix('_').and_then(|k| k.parse::<usize>().ok()))
                .filter(|k| *f == format!("_{k}"))
                .and_then(|k| ts.get(k))
                .cloned()?;
            continue;
        }
        let Type::Named(n) = &t else { return None };
        t = match pr {
            Proj::Field(f, _) => match newtype(m, n) {
                Some(base) if f == "value" => base,
                _ => match (bindings::field(m, n, n.path.last()?, f), n.args.as_slice()) {
                    (Some(t), _) => t,
                    // The built-in `MutexGuard[T]` holds its value (6.3), and `Mutex[T]`'s
                    // `get_mut` is the same word through `inout` of the mutex (R1039).
                    (None, [TArg::Type(t)])
                        if (n.path == ["MutexGuard"] || n.path == ["Mutex"]) && f == "value" =>
                    {
                        t.clone()
                    }
                    (None, _) if f == "value" => payload_ty(n)?.clone(),
                    _ => return None,
                },
            },
            Proj::Index(_) => elem_ty(n)?,
            Proj::Entry(..) => entry_ty(n)?.1.clone(),
        };
    }
    Some(t)
}

/// The type of the value that an `Option` of type `n` holds, which `o.value` names in its place;
/// `None` where `n` is another type.
pub fn payload_ty(n: &Named) -> Option<&Type> {
    match (n.path.as_slice(), n.args.as_slice()) {
        ([c], [TArg::Type(t)]) if c == "Option" => Some(t),
        _ => None,
    }
}

/// The type of an element of a value of type `n` read through an index, `xs[i]`; `None` where
/// `n` is not a type Yan Core indexes. A `Bytes` or `ByteArray` holds `u8`s (R579, R585).
pub fn elem_ty(n: &Named) -> Option<Type> {
    match (n.path.as_slice(), n.args.as_slice()) {
        ([c], [TArg::Type(e)]) if ["List", "View", "MutView", "Deque"].contains(&c.as_str()) => {
            Some(e.clone())
        }
        ([c], [.., TArg::Type(e)]) if c == "Array" => Some(e.clone()),
        ([c], []) if c == "Bytes" || c == "ByteArray" => Some(Type::Named(Named {
            path: vec!["u8".into()],
            args: Vec::new(),
        })),
        _ => None,
    }
}

/// The types of the key and the value of an entry of a map of type `n`, `m[key k]` (RFC 0280);
/// `None` where `n` is no map.
pub fn entry_ty(n: &Named) -> Option<(&Type, &Type)> {
    match (n.path.as_slice(), n.args.as_slice()) {
        ([c], [TArg::Type(k), TArg::Type(v)]) if c == "Map" || c == "SortedMap" => Some((k, v)),
        _ => None,
    }
}

/// The type of the module constant `n` (10.4): the one lookup for a name no local binds that
/// reads a constant, as an index here and as a place's root here and in `yan check`.
pub fn const_ty(m: &Module, n: &str) -> Option<Type> {
    m.items.iter().find_map(|it| match &it.kind {
        ItemKind::Const(c) if c.path.join(".") == n => Some(c.ty.clone()),
        _ => None,
    })
}

/// The type a newtype `n` wraps, at `n`'s arguments.
fn newtype(m: &Module, n: &Named) -> Option<Type> {
    m.items.iter().find_map(|it| match &it.kind {
        ItemKind::Newtype(t) if t.path == n.path => {
            Some(crate::subst::apply(&t.ty, &t.tparams, &n.args))
        }
        _ => None,
    })
}

type Env = HashMap<Name, Type>;

struct Walk<'a> {
    m: &'a Module,
    taken: &'a HashSet<&'a str>,
    next: usize,
    item: String,
    errs: Vec<Unlent>,
}

impl Walk<'_> {
    fn func(&mut self, f: &mut FnDef) {
        self.item = f.path.join(".");
        let mut env = Env::new();
        params(&f.params, &mut env);
        for e in f.contracts.iter().flat_map(contract_exprs) {
            self.expr(e);
        }
        if let Some(b) = &mut f.body {
            self.block(b, &mut env);
        }
    }

    fn expr(&mut self, e: &Expr) {
        if let Expr::Call(c) = e {
            self.leaves(c);
        }
    }

    /// E017 where the call `c` takes a place: it leaves before a store would run.
    fn leaves(&mut self, c: &Call) {
        if let Some(at) = c.args.iter().find_map(|a| match a {
            Arg::Place(_, at) => Some(*at),
            _ => None,
        }) {
            self.errs.push(Unlent {
                what: "E017.place_argument_leaves",
                item: self.item.clone(),
                at,
            });
        }
    }

    fn fresh(&mut self) -> Name {
        loop {
            let n = format!("_lent{}", self.next);
            self.next += 1;
            if !self.taken.contains(n.as_str()) {
                return n;
            }
        }
    }

    fn block(&mut self, b: &mut Block, env: &mut Env) {
        let mut out = Vec::with_capacity(b.stmts.len());
        for mut s in std::mem::take(&mut b.stmts) {
            self.nested(&mut s, env);
            let split = self.split(&mut s, env);
            if let StmtKind::Let { pat, ty, .. } = &s.kind {
                bindings::bind(self.m, pat, ty, Site::Let, &mut |n, t| {
                    env.insert(n.clone(), t.clone());
                });
            }
            match split {
                Some((reads, writes)) => {
                    out.extend(reads);
                    out.push(s);
                    out.extend(writes);
                }
                None => out.push(s),
            }
        }
        b.stmts = out;
    }

    /// The blocks inside `s`, each in its own scope.
    fn nested(&mut self, s: &mut Stmt, env: &mut Env) {
        let scoped = |w: &mut Self, b: &mut Block, env: &Env| w.block(b, &mut env.clone());
        match &mut s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                if let Rhs::Closure(c) = rhs {
                    let mut inner = env.clone();
                    params(&c.params, &mut inner);
                    self.block(&mut c.body, &mut inner);
                }
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                scoped(self, then, env);
                els.iter_mut().for_each(|b| scoped(self, b, env));
            }
            StmtKind::Match { scrutinee, arms } => {
                let t = match scrutinee {
                    Atom::Name(n, _) => env.get(n).cloned(),
                    Atom::Lit(..) => None,
                };
                for (p, b) in arms {
                    let mut inner = env.clone();
                    if let Some(t) = &t {
                        bindings::bind(self.m, p, t, Site::Test, &mut |n, t| {
                            inner.insert(n.clone(), t.clone());
                        });
                    }
                    self.block(b, &mut inner);
                }
            }
            StmtKind::Loop {
                invariants,
                decreases,
                body,
                ..
            } => {
                invariants
                    .iter()
                    .chain(decreases.iter())
                    .for_each(|e| self.expr(e));
                scoped(self, body, env);
            }
            StmtKind::Jp {
                params: ps, body, ..
            } => {
                let mut inner = env.clone();
                params(ps, &mut inner);
                self.block(body, &mut inner);
            }
            StmtKind::ComptimeFor { name, ty, body, .. } => {
                let mut inner = env.clone();
                inner.insert(name.clone(), ty.clone());
                self.block(body, &mut inner);
            }
            StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => scoped(self, body, env),
            // A `par` that exports binds its branches' names in the enclosing block.
            StmtKind::Par { blocks, .. } if crate::bindings::par_exports(blocks) => {
                let exported = crate::bindings::jp_export_types(self.m, blocks);
                blocks.iter_mut().for_each(|b| self.block(b, env));
                // A join point body's bindings end with it, save what the `par` exports.
                env.extend(exported);
            }
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| scoped(self, b, env)),
            StmtKind::Become(c) => self.leaves(c),
            StmtKind::Assert(e) => self.expr(e),
            _ => {}
        }
    }

    /// The reads before `s` and the stores after it, when its call takes places; `s` then
    /// takes the variables instead.
    fn split(&mut self, s: &mut Stmt, env: &Env) -> Option<(Vec<Stmt>, Vec<Stmt>)> {
        let (call, bound) = match &mut s.kind {
            StmtKind::Let { pat, rhs, .. } => (rhs, pat_names(pat)),
            StmtKind::Assign { place, rhs, .. } => (rhs, vec![place.root.clone()]),
            StmtKind::Rhs(rhs) => (rhs, Vec::new()),
            _ => return None,
        };
        let c = match call {
            Rhs::Call(c) | Rhs::Try(c) => c,
            Rhs::Propagate { call, .. } => {
                self.leaves(call);
                return None;
            }
            _ => return None,
        };
        if makes_mut_view(&c.path) {
            return None;
        }
        // Every place is typed before any is replaced, so a call either keeps all its places
        // or takes all of them through variables.
        let mut tys = Vec::new();
        for a in &c.args {
            let Arg::Place(p, at) = a else { continue };
            // A place rooted at a constant has its type too; `yan check` reports the store (E403).
            let root = (env.get(&p.root).cloned()).or_else(|| const_ty(self.m, &p.root));
            let ty = root.and_then(|t| place_ty(self.m, &t, &p.projs));
            let indexes = (p.projs.iter()).all(|pr| {
                !matches!(pr.operand(), Some(Atom::Name(i, _))
                    if !env.contains_key(i) && const_ty(self.m, i).is_none())
            });
            let what = if bound.contains(&p.root) {
                "E017.place_argument_rebound"
            } else {
                match ty.filter(|_| indexes) {
                    Some(t) => {
                        tys.push(t);
                        continue;
                    }
                    None => "E017.place_argument_type",
                }
            };
            self.errs.push(Unlent {
                what,
                item: self.item.clone(),
                at: *at,
            });
            return None;
        }
        if tys.is_empty() {
            return None;
        }
        let (mut reads, mut writes) = (Vec::new(), Vec::new());
        let mut tys = tys.into_iter();
        for a in &mut c.args {
            let Arg::Place(p, at) = a else { continue };
            let (at, ty) = (*at, tys.next().expect("one type per place"));
            // Its index atoms are read with it (R1467), so a `let` or assignment that rebinds
            // one does not move the store. A constant is never rebound.
            for pr in &mut p.projs {
                let Some(Atom::Name(i, isp)) = pr.operand_mut() else {
                    continue;
                };
                // A constant is snapshotted too: the statement may bind a local of its name.
                let Some(ity) = (env.get(i.as_str()).cloned()).or_else(|| const_ty(self.m, i))
                else {
                    continue;
                };
                let k = self.fresh();
                reads.push(Stmt {
                    kind: StmtKind::Let {
                        mutable: false,
                        pat: Pat::Bind(k.clone()),
                        pat_span: *isp,
                        ty: ity,
                        rhs: Rhs::Atom(Atom::Name(i.clone(), *isp)),
                        rhs_span: *isp,
                    },
                    span: s.span,
                });
                *i = k;
            }
            let w = self.fresh();
            reads.push(Stmt {
                kind: StmtKind::Let {
                    mutable: true,
                    pat: Pat::Bind(w.clone()),
                    pat_span: at,
                    ty,
                    rhs: Rhs::Proj(p.clone()),
                    rhs_span: at,
                },
                span: s.span,
            });
            writes.push(Stmt {
                kind: StmtKind::Assign {
                    moved: Vec::new(),
                    place: p.clone(),
                    rhs: Rhs::Proj(Place {
                        root: w.clone(),
                        root_span: at,
                        projs: Vec::new(),
                    }),
                    rhs_span: at,
                },
                span: s.span,
            });
            *a = Arg::Value(Conv::Inout, Atom::Name(w, at), at);
        }
        Some((reads, writes))
    }
}

fn params(ps: &[Param], env: &mut Env) {
    for p in ps {
        if let Param::Value { name, ty, .. } = p {
            env.insert(name.clone(), ty.clone());
        }
    }
}

/// Every name `p` could bind: a name that tests for a variant is kept too, which only makes
/// E017 report a `let` that rebinds nothing.
fn pat_names(p: &Pat) -> Vec<Name> {
    let mut out = Vec::new();
    fn go(p: &Pat, out: &mut Vec<Name>) {
        match p {
            Pat::Bind(n) => out.push(n.clone()),
            Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| go(p, out)),
            Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => fs.iter().for_each(|(_, p)| go(p, out)),
            Pat::Slice { elems, rest } => {
                elems.iter().for_each(|p| go(p, out));
                out.extend(rest.iter().flatten().cloned());
            }
            _ => {}
        }
    }
    go(p, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "module m

record P { a: i64 }

fn bump(inout x: i64) -> Unit {
    ret ()
}

fn f(let i: i64) -> Unit {
    var q: P = P { a: 1 }
    var xs: List[i64] = std.list.new[i64]()
    bump(inout q.a)
    bump(inout xs[i])
    ret ()
}
";

    #[test]
    fn reads_calls_and_stores_in_order() {
        let m = crate::parse("m.yir", SRC).0.expect("parses");
        let (out, errs) = unlend(&m);
        assert!(errs.is_empty(), "{errs:?}");
        let text = crate::print(&out);
        let body: Vec<&str> = text
            .lines()
            .skip_while(|l| !l.starts_with("fn f"))
            .collect();
        assert_eq!(
            body[3..10],
            [
                "    var _lent0: i64 = q.a",
                "    bump(inout _lent0)",
                "    q.a = _lent0",
                "    let _lent1: i64 = i",
                "    var _lent2: i64 = xs[_lent1]",
                "    bump(inout _lent2)",
                "    xs[_lent1] = _lent2",
            ]
        );
    }

    #[test]
    fn a_tuple_part_and_a_constant_index_are_places() {
        let src = "module m

const K: i64 = 0

fn bump(inout x: i64) -> Unit {
    ret ()
}

fn f() -> Unit {
    var p: Tuple(i64, i64) = (1, 2)
    var xs: List[i64] = std.list.new[i64]()
    bump(inout p._1)
    bump(inout xs[K])
    ret ()
}
";
        let m = crate::parse("m.yir", src).0.expect("parses");
        let (out, errs) = unlend(&m);
        assert!(errs.is_empty(), "{errs:?}");
        let text = crate::print(&out);
        assert!(text.contains("    var _lent0: i64 = p._1\n"), "{text}");
        assert!(text.contains("    let _lent1: i64 = K\n"), "{text}");
        assert!(
            text.contains("    var _lent2: i64 = xs[_lent1]\n"),
            "{text}"
        );
        assert!(text.contains("    xs[_lent1] = _lent2\n"), "{text}");
        let bad = src.replace("p._1)", "p._01)");
        let m = crate::parse("m.yir", &bad).0.expect("parses");
        let (_, errs) = unlend(&m);
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert_eq!(errs[0].what, "E017.place_argument_type");
    }

    /// A place rooted at a module constant has the constant's type, so the call is split and
    /// `yan check` reports the store (E403, #4616); a local of the same name still wins.
    #[test]
    fn a_place_in_a_constant_is_typed() {
        let src = "module m

record P { a: i64 }

const R: P = P { a: 1 }

fn bump(inout x: i64) -> Unit {
    ret ()
}

fn f() -> Unit {
    bump(inout R.a)
    var R: Str = \"r\"
    ret ()
}
";
        let m = crate::parse("m.yir", src).0.expect("parses");
        let (out, errs) = unlend(&m);
        assert!(errs.is_empty(), "{errs:?}");
        let text = crate::print(&out);
        assert!(text.contains("    var _lent0: i64 = R.a\n"), "{text}");
        assert!(text.contains("    R.a = _lent0\n"), "{text}");
        let shadowed = src.replace(
            "    bump(inout R.a)\n    var R: Str = \"r\"\n",
            "    var R: Str = \"r\"\n    bump(inout R.a)\n",
        );
        let m = crate::parse("m.yir", &shadowed).0.expect("parses");
        let (_, errs) = unlend(&m);
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert_eq!(errs[0].what, "E017.place_argument_type");
    }

    /// R1039: `m.get_mut` lowers to the place `m.value` of a `Mutex[T]`, of type `T`, as
    /// `g.value` of a `MutexGuard[T]` does (R1035).
    #[test]
    fn a_mutex_value_is_a_place() {
        let src = "module m

fn bump(inout x: i64) -> Unit {
    ret ()
}

fn f(inout m: Mutex[i64]) -> Unit {
    bump(inout m.value)
    ret ()
}
";
        let m = crate::parse("m.yir", src).0.expect("parses");
        let (out, errs) = unlend(&m);
        assert!(errs.is_empty(), "{errs:?}");
        let text = crate::print(&out);
        assert!(text.contains("    var _lent0: i64 = m.value\n"), "{text}");
        assert!(text.contains("    m.value = _lent0\n"), "{text}");
    }

    #[test]
    fn a_place_only_in_an_assertion_is_reported() {
        let src = "module m

record P { a: i64 }

fn pos(inout x: i64) -> bool {
    ret true
}

fn f() -> Unit {
    var q: P = P { a: 1 }
    assert pos(inout q.a)
    ret ()
}
";
        let m = crate::parse("m.yir", src).0.expect("parses");
        let (_, errs) = unlend(&m);
        assert_eq!(errs.len(), 1, "{errs:?}");
        assert_eq!(errs[0].what, "E017.place_argument_leaves");
    }

    #[test]
    fn a_rebound_root_is_reported() {
        let src = SRC.replace("    bump(inout q.a)", "    q = bump(inout q.a)");
        let m = crate::parse("m.yir", &src).0.expect("parses");
        let (_, errs) = unlend(&m);
        assert_eq!(errs.len(), 1);
        assert_eq!(errs[0].what, "E017.place_argument_rebound");
        assert_eq!(errs[0].item, "f");
    }
}
