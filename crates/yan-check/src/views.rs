//! The view rules of 4.5 over Yan Core: the `from` clause (E414) and the caller's borrow (E402).
//!
//! A view borrows its sources until its last use. The sources of a view a statement binds or
//! assigns are the variables a call passes at the `from` positions of a function that returns a
//! view: a function of the module, or a std function whose declaration says so
//! (`std.text.view(let t)`, `slice_clamped`, read from the std sources by
//! `yan_std::registry::view_from`). A variable that
//! is itself a view is no source: a view of a view borrows what that view borrows, which the
//! first view's own borrow covers. While the view, a view made from it or a copy of one is still
//! to be read, a source is not assigned, rebound, passed `inout` or `sink`, or moved (4.5 with
//! 4.3); after the last read it may be. A copy a nested block leaves in a variable of an
//! enclosing block is still to be read where that block reads it (#3132).
//!
//! The rule is the Lean model's (`Block.borrowKeeps` and `Block.borrowBadAt` in
//! `formal/YanCore`, decision #3045), so `yan check` and `yancore check` agree on Yan Core text:
//! "still to be read" is "named by a later statement", a join point body counts as read later
//! at every statement of its block and of the blocks within it, and in a loop body what runs
//! before the view is made runs again before the next iteration makes it, while a loan the loop
//! leaves in a variable is live from the body's start (#3143). A `jump k(args)` lends its
//! arguments' borrows to `k`'s parameters, so what `k`'s body copies them into keeps the source
//! (#3144). A move is what [`own::consumed`] says a statement consumes, as drop elaboration
//! reads it. `yan-elab` checks the same rule on surface code, before lowering (#3005).
//!
//! A closure holds the views it captures (4.6, R1416): a function returns one only `from` what
//! its captured views borrow (E406 at the capture otherwise), and a call of such a function
//! lends its `from` arguments to the closure as a view's call does (#3253). The Lean model still
//! rejects every closure capture of a view, so it has no counterpart yet (#3272).
//!
//! The `from` rules (E414): `from` names `let` or `inout` parameters that hold data (an `inout` one
//! lends as a lending iterator's `self` does, 4.5); a function that returns a view has a `from`
//! clause, does not `become` and returns only views of the parameters it names; a failure is
//! never a view.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};

use yan_core::ast::*;
use yan_core::bindings::Site;
use yan_diag::{Diagnostic, Span};

use super::{Globals, error, own};

/// A view, or a type containing one, including fields of a declared record or sum.
pub(super) fn holds_view(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |g, t| g.ctors.is_view(t))
}

/// A `MutView`, or a type containing one, including fields of a declared record or sum.
pub(super) fn holds_mut_view(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |g, t| g.ctors.is_mut_view(t))
}

/// An arena `Ref`, or a type containing one, including fields of a declared record or sum.
pub(super) fn holds_arena_ref(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |g, t| g.ctors.is_arena_ref(t))
}

/// A `MutexGuard`, or a type containing one (`Option[MutexGuard[T]]` from `try_lock`), including
/// fields of a declared record or sum.
pub(super) fn holds_guard(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |g, t| g.ctors.is_guard(t))
}

/// A `Ptr` or an `Owned`, or a type containing one, including fields of a declared record or sum.
pub(super) fn holds_ptr(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |g, t| {
        matches!(t, Type::Named(n) if matches!(n.path.as_slice(), [b]
            if matches!(b.as_str(), "Ptr" | "Owned") && !g.declares_type(b)))
    })
}

/// A handle of a channel end, an actor or a group, or a type containing one, including fields of a
/// declared record or sum: a copy of it is the same channel or actor.
pub(super) fn holds_handle(g: &Globals<'_>, t: &Type) -> bool {
    const HANDLES: [&str; 7] = [
        "Actor", "Group", "Receiver", "Remote", "Scope", "SendOnly", "Sender",
    ];
    holds_decl(g, t, |g, t| match t {
        Type::Named(n) => match n.path.as_slice() {
            [b] => HANDLES.contains(&b.as_str()) && !g.declares_type(b),
            _ => false,
        },
        _ => false,
    })
}

/// A closure or a lazy iterator, or a type containing one, including fields of a declared
/// record or sum. A lazy iterator holds the closures and views it was built from (4.5, R1335).
pub(super) fn holds_fn(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |_, t| {
        matches!(t, Type::Fn(_)) || yan_core::failing::is_iter(t)
    })
}

/// A `dyn` value, or a type containing one, including fields of a declared record or sum.
pub(super) fn holds_dyn(g: &Globals<'_>, t: &Type) -> bool {
    holds_decl(g, t, |_, t| matches!(t, Type::Dyn(_)))
}

/// Whether a value of type `t`, in a body with type parameters `tparams`, can hold a closure:
/// its type holds one ([`holds_fn`]), or names a type parameter or `dyn` type, which may stand
/// for one. A value whose type cannot holds no closure, so none of a closure's captures or its
/// failure (R1536, R1550).
pub(super) fn holds_closure(g: &Globals<'_>, t: &Type, tparams: &HashSet<String>) -> bool {
    holds_fn(g, t) || own::mentions(t, tparams) || holds_dyn(g, t)
}

/// Whether `t` is, or holds inside a built-in container, tuple, union or refinement, a type
/// `leaf` accepts. A declared record or sum hides what it holds.
pub(super) fn shows(t: &Type, leaf: &dyn Fn(&Type) -> bool) -> bool {
    leaf(t)
        || match t {
            Type::Named(n) if is_container(n) => {
                (n.args.iter()).any(|a| matches!(a, TArg::Type(t) if shows(t, leaf)))
            }
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| shows(t, leaf)),
            Type::Refined { ty, .. } => shows(ty, leaf),
            _ => false,
        }
}

/// A built-in container, whose type shows what it holds only through its arguments; a
/// literal-sized `Array` is one, as its storage list is (RFC 0206 D2).
pub(super) fn is_container(n: &Named) -> bool {
    matches!(n.path.as_slice(), [b] if ["List", "Set", "Map", "Option", "Result"].contains(&b.as_str()))
        || yan_core::array::literal(n).is_some()
}

/// Whether a parameter of type `ty`, in a function returning `ret`, is passed on as itself, with
/// no loan of its own in the callee (#3299). One that holds closures or iterators its type shows
/// passes its argument's sources to the caller's result (R1435); one that holds no view, where
/// the result holds none, cannot be viewed into it. Closures held only through a declared record
/// or sum reach the caller only through `from` (R1416, #3712).
pub(super) fn passed_on(g: &Globals<'_>, ty: &Type, ret: &Type) -> bool {
    !holds_view(g, ty)
        && (shows_fn(ty) || !holds_view(g, ret) && !(holds_fn(g, ty) && holds_fn(g, ret)))
}

/// Whether `t` shows a closure or a lazy iterator (`shows`): one held other than through a
/// declared record or sum, whose sources its type does not name.
pub(super) fn shows_fn(t: &Type) -> bool {
    shows(t, &|t| {
        matches!(t, Type::Fn(_)) || yan_core::failing::is_iter(t)
    })
}

/// The names of a tuple's fields, as a projection spells them, for the tuples a field trail
/// follows; a binder deeper in a wider tuple holds the whole value.
const TUPLE_FIELDS: [&str; 16] = [
    "_0", "_1", "_2", "_3", "_4", "_5", "_6", "_7", "_8", "_9", "_10", "_11", "_12", "_13", "_14",
    "_15",
];

/// The fields, outermost first, that pattern `p` passes through to bind `n`: a tuple's by
/// position, a record's or variant's by name. `None` where `n` is bound under an or-pattern or a
/// slice, or deeper in a tuple wider than [`TUPLE_FIELDS`], which hold no single field.
fn field_trail<'a>(g: &Globals<'_>, p: &'a Pat, n: &str) -> Option<Vec<&'a str>> {
    fn find<'a>(g: &Globals<'_>, p: &'a Pat, n: &str, trail: &mut Vec<&'a str>) -> Option<bool> {
        match p {
            Pat::Bind(m) => Some(m == n),
            Pat::Tuple(ps) => {
                for (i, p) in ps.iter().enumerate() {
                    trail.push(TUPLE_FIELDS.get(i)?);
                    if find(g, p, n, trail)? {
                        return Some(true);
                    }
                    trail.pop();
                }
                Some(false)
            }
            Pat::Ctor {
                fields: Some((fs, _)),
                ..
            } => {
                for (f, p) in fs {
                    trail.push(f.as_str());
                    if find(g, p, n, trail)? {
                        return Some(true);
                    }
                    trail.pop();
                }
                Some(false)
            }
            Pat::Or(_) | Pat::Slice { .. } => binders(g, p, Site::Test)
                .iter()
                .all(|m| m != n)
                .then_some(false),
            _ => Some(false),
        }
    }
    let mut trail = Vec::new();
    find(g, p, n, &mut trail)?.then_some(trail)
}

/// A type whose values own storage a view can point into: one holding, outside any view or
/// closure, a value of a type that is neither a copy type nor declared here, such as a `List` or
/// a `Str`. A view only points at what another value owns, and a closure's captures are out of
/// reach of a view, so neither counts; a declared type owns what its fields own.
pub(super) fn owns_storage(g: &Globals<'_>, t: &Type) -> bool {
    use yan_core::facts::Body;
    /// `seen` and `done` as in [`holds_decl`]: a declaration reached along several paths is
    /// followed once.
    fn visit(
        g: &Globals<'_>,
        t: &Type,
        seen: &mut HashSet<Name>,
        done: &mut HashMap<Type, bool>,
    ) -> bool {
        match t {
            _ if g.ctors.is_view(t) => false,
            Type::Fn(_) | Type::Dyn(_) => false,
            // A lazy iterator holds what it is built from, as a closure does; no view of its
            // own storage exists (R1335).
            _ if yan_core::failing::is_iter(t) => false,
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| visit(g, t, seen, done)),
            Type::Refined { ty, .. } => visit(g, ty, seen, done),
            Type::Named(n) => {
                let name = n.path.join(".");
                let Some(d) = g.decl(&name) else {
                    return !g.ctors.is_copy(t);
                };
                if let Some(&r) = done.get(t) {
                    return r;
                }
                if !seen.insert(name.clone()) {
                    return false;
                }
                let owns = match d.at(&n.args) {
                    Body::Record(fs) => fs.iter().any(|(_, t)| visit(g, t, seen, done)),
                    Body::Sum(vs) => {
                        (vs.iter().flat_map(|(_, fs)| fs)).any(|(_, t)| visit(g, t, seen, done))
                    }
                    Body::Newtype(t) => visit(g, &t, seen, done),
                    Body::Capability { .. } => false,
                };
                seen.remove(&name);
                done.insert(t.clone(), owns);
                owns
            }
        }
    }
    visit(g, t, &mut HashSet::new(), &mut HashMap::new())
}

/// The type each binder of pattern `p` at `site` gets from a value of type `t`, where the type
/// says it: the binder typing every pass shares (`yan_core::bindings`).
fn bind_types<'p>(
    g: &Globals<'_>,
    p: &'p Pat,
    t: &Type,
    site: Site,
    out: &mut Vec<(&'p str, Type)>,
) {
    yan_core::bindings::bind(g.ast, p, t, site, &mut |n, t| out.push((n, t.clone())));
}

/// Where the storage a local binding owns lies: its own, inside the place a pattern names,
/// resolved where the binding statement stands, or nowhere (a literal field).
#[derive(Clone, Copy)]
enum Storage<'a> {
    Own,
    In(&'a str, *const Stmt),
    None,
}

/// A type `leaf` holds, or a type containing one, including fields of a declared record or sum.
fn holds_decl(g: &Globals<'_>, t: &Type, leaf: fn(&Globals<'_>, &Type) -> bool) -> bool {
    use yan_core::facts::Body;
    /// `seen` holds the declarations on the path being followed, which ends a cycle; `done`
    /// the answer for each named type followed to its end, so a declaration reached along
    /// several paths is followed once. An answer cut short by a cycle can only be `false` while
    /// an enclosing type is still being followed; were that type `true`, so would the whole be.
    fn visit(
        g: &Globals<'_>,
        t: &Type,
        leaf: fn(&Globals<'_>, &Type) -> bool,
        seen: &mut HashSet<Name>,
        done: &mut HashMap<Type, bool>,
    ) -> bool {
        match t {
            _ if leaf(g, t) => true,
            Type::Named(n) => {
                if let Some(&r) = done.get(t) {
                    return r;
                }
                if n.args
                    .iter()
                    .any(|a| matches!(a, TArg::Type(t) if visit(g, t, leaf, seen, done)))
                {
                    done.insert(t.clone(), true);
                    return true;
                }
                let name = n.path.join(".");
                if !seen.insert(name.clone()) {
                    return false;
                }
                let result = g.decl(&name).is_some_and(|d| match d.at(&n.args) {
                    Body::Record(fields) => {
                        fields.iter().any(|(_, t)| visit(g, t, leaf, seen, done))
                    }
                    Body::Sum(variants) => variants
                        .iter()
                        .flat_map(|(_, fields)| fields)
                        .any(|(_, t)| visit(g, t, leaf, seen, done)),
                    Body::Newtype(t) => visit(g, &t, leaf, seen, done),
                    Body::Capability { .. } => false,
                });
                seen.remove(&name);
                done.insert(t.clone(), result);
                result
            }
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| visit(g, t, leaf, seen, done)),
            Type::Refined { ty, .. } => visit(g, ty, leaf, seen, done),
            Type::Dyn(_) | Type::Fn(_) => false,
        }
    }
    visit(g, t, leaf, &mut HashSet::new(), &mut HashMap::new())
}

/// A type whose values can carry a view's sources: one that holds a view, or a closure, which
/// holds the views it captures (4.6, R1416). A closure's type does not say what it captured, so
/// its bindings decide what it borrows; this only says it can borrow.
pub(super) fn carries_view(g: &Globals<'_>, t: &Type) -> bool {
    holds_view(g, t) || holds_fn(g, t)
}

/// The arguments a call passes at the `from` positions of a callee that returns a view, as
/// positions; `None` when the callee is not known to return one. `local` says whether a name is
/// a local of the calling function, so a one-name path is a call through a closure it holds.
pub(super) fn lent_positions(
    g: &Globals<'_>,
    c: &Call,
    local: impl Fn(&str) -> bool,
) -> Option<Vec<usize>> {
    if c.path.len() == 1 && local(&c.path[0]) {
        return None;
    }
    let path = c.path.join(".");
    if let Some((_, f)) = g.function(&path) {
        if !carries_view(g, &f.ret) {
            return None;
        }
        let names = f.params.iter().map(|p| match p {
            Param::Value { name, .. } | Param::Cap { name, .. } => name,
        });
        return Some(
            names
                .enumerate()
                .filter(|(_, n)| f.from.contains(n))
                .map(|(k, _)| k)
                .collect(),
        );
    }
    let id = yan_std::registry::id(&path)?;
    if id == yan_std::registry::id::STD_ARENA_REF_GET
        && matches!(c.targs.as_slice(), [TArg::Type(t)] if holds_ref(&g.ctors, t))
    {
        return Some(vec![0]);
    }
    yan_std::registry::view_from(yan_std::registry::entry(id))
}

/// The built-in arena reference, or a type whose arguments hold one.
pub(crate) fn holds_ref(c: &own::Ctors, t: &Type) -> bool {
    c.is_arena_ref(t)
        || match t {
            Type::Named(n) => n
                .args
                .iter()
                .any(|a| matches!(a, TArg::Type(t) if holds_ref(c, t))),
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| holds_ref(c, t)),
            Type::Refined { ty, .. } => holds_ref(c, ty),
            Type::Dyn(_) | Type::Fn(_) => false,
        }
}

/// What a statement names, writes and moves, nested blocks included (`Stmt.names`,
/// `Stmt.noWrite` and `Stmt.noMove` of the model).
#[derive(Default)]
struct Info<'a> {
    names: HashSet<&'a str>,
    writes: HashSet<&'a str>,
    moves: HashSet<&'a str>,
    /// A `become`, which leaves nothing of the frame.
    becomes: bool,
}

impl<'a> Info<'a> {
    fn add(&mut self, o: &Info<'a>) {
        self.names.extend(&o.names);
        self.writes.extend(&o.writes);
        self.moves.extend(&o.moves);
        self.becomes |= o.becomes;
    }

    /// The statement leaves `y` as it is (`Stmt.keepsSrc`).
    fn keeps(&self, y: &str) -> bool {
        !self.becomes && !self.writes.contains(y) && !self.moves.contains(y)
    }
}

/// Where a borrow breaks: the statement, and a later read of the view if one is in sight.
struct Break {
    at: Span,
    key: &'static str,
    used: Option<Span>,
}

/// A set of names read after some point: unions of known sets and of the statements of a block
/// from or before an index, so no union is ever built.
#[derive(Clone, Default)]
struct Later<'s, 'a> {
    parts: Vec<Part<'s, 'a>>,
}

#[derive(Clone, Copy)]
enum Part<'s, 'a> {
    Set(&'s HashSet<&'a str>),
    /// The statements of a block from this index on.
    From(&'s Span2<'a>, usize),
    /// The statements of a block before this index.
    Before(&'s Span2<'a>, usize),
}

/// For each name a block's statements name, the first and the last index that names it.
type Span2<'a> = HashMap<&'a str, (usize, usize)>;

impl<'s, 'a> Later<'s, 'a> {
    fn with(&self, p: Part<'s, 'a>) -> Self {
        let mut l = self.clone();
        l.parts.push(p);
        l
    }

    fn contains(&self, n: &str) -> bool {
        self.parts.iter().any(|p| match *p {
            Part::Set(s) => s.contains(n),
            Part::From(m, i) => m.get(n).is_some_and(|&(_, last)| last >= i),
            Part::Before(m, i) => m.get(n).is_some_and(|&(first, _)| first < i),
        })
    }
}

/// A source of a view a function returns (E414).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Src<'a> {
    /// A parameter passed on as itself.
    Param(&'a str),
    /// A view of a parameter's storage, which only `from` lends.
    Viewed(&'a str),
    Local(&'a str),
    /// Not known here: a call through a closure or of a function this module does not declare.
    Unknown,
}

/// `Fx::carried`: `carries` answers by statement and sorted carried set.
type Carried<'a> = HashMap<(*const Stmt, Vec<&'a str>), Vec<&'a str>>;

/// A join point `jp_carries` is following: the join point, the parameters it follows, and the
/// parameters a `jump` back into it asked for that it does not follow yet.
type JpVisit<'a> = (*const Stmt, Vec<&'a str>, Vec<&'a str>);

/// A view-bearing binder of a declaration, what it holds a borrow from, and the record fields
/// leading to it from the bound value where only record and variant patterns lie between.
type ViewBind<'a> = (&'a str, Vec<&'a str>, Option<Vec<&'a str>>);

/// A set of parameters for each statement or join point (`Fx::hidden_params`).
type Hidden<'a> = HashMap<*const Stmt, HashSet<&'a str>>;

/// The parameters each statement cannot see (`Fx::out_of_sight`).
#[derive(Default)]
struct Sight<'a> {
    /// Under a binder of their name, or assigned whole earlier.
    hidden: Hidden<'a>,
    /// Under a binder of their name: there the name is a local.
    shadowed: Hidden<'a>,
}

struct Fx<'g, 'a> {
    g: &'g Globals<'a>,
    def: &'a FnDef,
    stmts: HashMap<*const Stmt, Info<'a>>,
    blocks: HashMap<*const Block, Span2<'a>>,
    /// What `carries` gave, by statement and the sorted names it carries from: a loop's fixed
    /// point runs its body more than once, so nested loops ask again with the same names.
    carried: RefCell<Carried<'a>>,
    /// How many loop fixed points `carries` is inside: `carried` is kept only while it is in one.
    in_loop: Cell<u32>,
    /// Each variable's type where it is first declared: parameters, then `let`s in order.
    ty: HashMap<&'a str, &'a Type>,
    /// Join point bodies' names, by block.
    jp_names: HashMap<*const Block, HashSet<&'a str>>,
    /// The join points declared by the blocks `block_info` is in, innermost last.
    jp_stack: Vec<Vec<&'a Stmt>>,
    /// The join point each `jump` goes to, where one is in scope.
    jump_to: HashMap<*const Stmt, &'a Stmt>,
    /// The join point bodies `jp_carries` is following, each with the parameters it follows
    /// and those a `jump` back into it asked for since (a join point that jumps to itself).
    jp_visiting: RefCell<Vec<JpVisit<'a>>>,
    /// E402: where, the message and a later read of the view.
    broken: RefCell<Vec<(Span, String, Option<Span>)>>,
    errs414: RefCell<Vec<(Span, String)>>,
    /// E406: a returned closure that captures a view of a local or of a parameter its function's
    /// `from` clause does not name (4.6, R1416).
    errs406: RefCell<Vec<(Span, String)>>,
}

/// The `from` rules (E414) on the signature of `def`, as the item `item`: the part of
/// [`check`] that is no loan analysis.
pub(crate) fn signature(
    g: &Globals<'_>,
    file: &str,
    src: &str,
    item: &str,
    def: &FnDef,
    diags: &mut Vec<Diagnostic>,
) {
    let fx = Fx::new(g, def);
    fx.clause_rules();
    let mut seen = HashSet::new();
    for (at, msg) in fx.errs414.take() {
        if seen.insert((at.line, at.col, msg.clone())) {
            diags.push(error(file, src, item, "E414", at, msg));
        }
    }
}

/// E402 and E414 for the body `def`, as the item `item`.
pub(crate) fn check(
    g: &Globals<'_>,
    file: &str,
    src: &str,
    item: &str,
    def: &FnDef,
    diags: &mut Vec<Diagnostic>,
) {
    let mut fx = Fx::new(g, def);
    if let Some(b) = &def.body {
        fx.block_info(b);
    }
    fx.clause_rules();
    if let Some(b) = &def.body {
        fx.returns(b);
        let top = Later::default();
        fx.bad_at(&top, false, &top, b);
    }
    let mut seen414 = HashSet::new();
    for (code, errs) in [("E406", fx.errs406.take()), ("E414", fx.errs414.take())] {
        for (at, msg) in errs {
            if seen414.insert((at.line, at.col, msg.clone())) {
                diags.push(error(file, src, item, code, at, msg));
            }
        }
    }
    let mut seen = HashSet::new();
    for (at, msg, used) in fx.broken.into_inner() {
        if !seen.insert((at.line, at.col, msg.clone())) {
            continue;
        }
        let d = error(file, src, item, "E402", at, msg);
        diags.push(match used {
            Some(u) => d.with_label(u, yan_diag::message("E402.label_view_used_here", &[])),
            None => d,
        });
    }
}

impl<'g, 'a> Fx<'g, 'a> {
    fn new(g: &'g Globals<'a>, def: &'a FnDef) -> Self {
        let mut fx = Fx {
            g,
            def,
            stmts: HashMap::new(),
            blocks: HashMap::new(),
            carried: RefCell::new(HashMap::new()),
            in_loop: Cell::new(0),
            ty: HashMap::new(),
            jp_names: HashMap::new(),
            jp_stack: Vec::new(),
            jump_to: HashMap::new(),
            jp_visiting: RefCell::new(Vec::new()),
            broken: RefCell::new(Vec::new()),
            errs414: RefCell::default(),
            errs406: RefCell::default(),
        };
        for p in &def.params {
            if let Param::Value { name, ty, .. } = p {
                fx.ty.entry(name).or_insert(ty);
            }
        }
        fx
    }
}

fn atom_name(a: &Atom) -> Option<&str> {
    match a {
        Atom::Name(n, _) => Some(n),
        Atom::Lit(..) => None,
    }
}

fn place_names<'a>(p: &'a Place, out: &mut HashSet<&'a str>) {
    out.insert(&p.root);
    for pr in &p.projs {
        if let Proj::Index(a) = pr {
            out.extend(atom_name(a));
        }
    }
}

/// The names `p` binds at `site`, by the checker's own rule: the whole pattern of a `let` that is
/// one name binds it, and elsewhere a variant's name tests for the variant and binds nothing
/// (#3327).
fn binders(g: &Globals<'_>, p: &Pat, site: Site) -> Vec<Name> {
    if let (Site::Let, Pat::Bind(n)) = (site, p) {
        return vec![n.clone()];
    }
    let mut out = Vec::new();
    super::pat_names(p, &mut out, g.ctors.variants());
    out
}

fn param_name(p: &Param) -> &str {
    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
    name
}

pub use yan_core::bindings::par_exports;

/// A statement with blocks: one whose carries a loop's fixed point may ask for again.
fn has_blocks(s: &Stmt) -> bool {
    matches!(
        s.kind,
        StmtKind::If { .. }
            | StmtKind::ComptimeIf { .. }
            | StmtKind::Match { .. }
            | StmtKind::Loop { .. }
            | StmtKind::ComptimeFor { .. }
            | StmtKind::Jp { .. }
            | StmtKind::With { .. }
            | StmtKind::Deadline { .. }
            | StmtKind::Unsafe(_)
            | StmtKind::Par { .. }
    )
}

/// The join points declared directly in a block.
fn jps(b: &Block) -> Vec<&Stmt> {
    (b.stmts.iter())
        .filter(|s| matches!(s.kind, StmtKind::Jp { .. }))
        .collect()
}

impl<'g, 'a> Fx<'g, 'a> {
    fn info(&self, s: &Stmt) -> &Info<'a> {
        &self.stmts[&(s as *const Stmt)]
    }

    fn local(&self, n: &str) -> bool {
        self.ty.contains_key(n)
    }

    /// A call through a closure the function holds.
    fn via_var(&self, c: &Call) -> bool {
        c.path.len() == 1 && self.local(&c.path[0])
    }

    fn call_names(&self, c: &'a Call, out: &mut HashSet<&'a str>) {
        if self.via_var(c) {
            out.insert(&c.path[0]);
        }
        for a in &c.args {
            match a {
                Arg::Value(_, a, _) => out.extend(atom_name(a)),
                Arg::Place(p, _) => {
                    out.insert(&p.root);
                    out.extend(p.projs.iter().filter_map(|pr| match pr {
                        Proj::Index(a) => atom_name(a),
                        Proj::Field(..) => None,
                    }));
                }
                Arg::Cap(n, _) => {
                    out.insert(n);
                }
            }
        }
    }

    fn rhs_names(&self, r: &'a Rhs, out: &mut HashSet<&'a str>) {
        match r {
            Rhs::Atom(a) => out.extend(atom_name(a)),
            Rhs::Call(c) | Rhs::Try(c) => self.call_names(c, out),
            Rhs::Propagate { call, drops, .. } => {
                self.call_names(call, out);
                out.extend(drops.iter().map(|d| d.name.as_str()));
            }
            Rhs::Ctor(Ctor::Named { fields, .. }) => {
                out.extend(fields.iter().filter_map(|(_, a)| atom_name(a)))
            }
            Rhs::Ctor(Ctor::Tuple(xs)) => out.extend(xs.iter().filter_map(atom_name)),
            Rhs::Proj(p)
            | Rhs::Copy(p)
            | Rhs::Move(p)
            | Rhs::Dyn { place: p, .. }
            | Rhs::Widen { place: p, .. } => place_names(p, out),
            Rhs::Closure(c) => out.extend(c.captures.iter().map(|(_, n, _)| n.as_str())),
        }
    }

    /// The variables a right-hand side writes: an `inout` argument, or a closure's capture by
    /// reference.
    fn rhs_writes(r: &'a Rhs, out: &mut HashSet<&'a str>) {
        match r {
            Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => {
                Self::call_writes(c, out)
            }
            Rhs::Closure(c) => out.extend(
                (c.captures.iter())
                    .filter(|(cv, ..)| *cv == Conv::Inout)
                    .map(|(_, n, _)| n.as_str()),
            ),
            _ => {}
        }
    }

    fn call_writes(c: &'a Call, out: &mut HashSet<&'a str>) {
        for a in &c.args {
            if let Arg::Value(Conv::Inout, Atom::Name(n, _), _) = a {
                out.insert(n);
            }
        }
    }

    fn block_info(&mut self, b: &'a Block) -> Info<'a> {
        let mut all = Info::default();
        let mut at: Span2<'a> = HashMap::new();
        let mut jn = HashSet::new();
        self.jp_stack.push(jps(b));
        for (i, s) in b.stmts.iter().enumerate() {
            let info = self.stmt_info(s);
            for &n in &info.names {
                at.entry(n).and_modify(|e| e.1 = i).or_insert((i, i));
            }
            all.add(&info);
            self.stmts.insert(s, info);
            if let StmtKind::Jp { body, .. } = &s.kind {
                jn.extend(self.blocks[&(body as *const Block)].keys().copied());
            }
        }
        self.jp_stack.pop();
        self.blocks.insert(b, at);
        self.jp_names.insert(b, jn);
        all
    }

    fn stmt_info(&mut self, s: &'a Stmt) -> Info<'a> {
        let mut i = Info::default();
        i.moves
            .extend(own::consumed(&s.kind).into_iter().map(String::as_str));
        match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                for n in binders(self.g, pat, Site::Let) {
                    // Each binder borrows the `String` the pattern holds for this function.
                    let n: &'a str = self.binder(pat, &n);
                    i.names.insert(n);
                    i.writes.insert(n);
                }
                if let Pat::Bind(n) = pat {
                    self.ty.entry(n).or_insert(ty);
                }
                self.rhs_names(rhs, &mut i.names);
                Self::rhs_writes(rhs, &mut i.writes);
            }
            StmtKind::Assign { place, rhs, .. } => {
                place_names(place, &mut i.names);
                i.writes.insert(&place.root);
                self.rhs_names(rhs, &mut i.names);
                Self::rhs_writes(rhs, &mut i.writes);
            }
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                i.names.extend(atom_name(cond));
                i.add(&self.block_info(then));
                if let Some(e) = els {
                    i.add(&self.block_info(e));
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                i.names.extend(atom_name(scrutinee));
                for (p, b) in arms {
                    for n in binders(self.g, p, Site::Test) {
                        let n: &'a str = self.binder(p, &n);
                        i.names.insert(n);
                        i.writes.insert(n);
                    }
                    i.add(&self.block_info(b));
                }
            }
            StmtKind::Loop { body, .. } | StmtKind::Unsafe(body) => i.add(&self.block_info(body)),
            StmtKind::Deadline { at, body, .. } => {
                i.names.extend(atom_name(at));
                i.add(&self.block_info(body));
            }
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    i.add(&self.block_info(b));
                }
            }
            StmtKind::Jp { params, body, .. } => {
                for p in params {
                    let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
                    i.names.insert(name);
                    i.writes.insert(name);
                }
                i.add(&self.block_info(body));
            }
            StmtKind::With {
                name,
                handler,
                body,
                ..
            } => {
                i.names.insert(name);
                i.writes.insert(name);
                i.names.extend(atom_name(handler));
                i.add(&self.block_info(body));
            }
            StmtKind::ComptimeFor {
                name, iter, body, ..
            } => {
                i.names.insert(name);
                i.writes.insert(name);
                i.names.extend(atom_name(iter));
                i.add(&self.block_info(body));
            }
            StmtKind::Break { value, .. } => i.names.extend(value.iter().filter_map(atom_name)),
            StmtKind::Jump { name, args } => {
                i.names.extend(args.iter().filter_map(atom_name));
                // The join point of that name in the innermost block that declares one.
                let to = (self.jp_stack.iter().rev().flatten())
                    .find(|j| matches!(&j.kind, StmtKind::Jp { name: k, .. } if k == name));
                if let Some(&to) = to {
                    self.jump_to.insert(s, to);
                }
            }
            StmtKind::Ret(a) | StmtKind::Fail(a) | StmtKind::Yield(a) => {
                i.names.extend(atom_name(a))
            }
            StmtKind::Become(c) => {
                self.call_names(c, &mut i.names);
                i.becomes = true;
            }
            StmtKind::Assert(e) => match e {
                Expr::Atom(a) => i.names.extend(atom_name(a)),
                Expr::Call(c) => {
                    self.call_names(c, &mut i.names);
                    Self::call_writes(c, &mut i.writes);
                }
            },
            StmtKind::Asm { operands, .. } => {
                for o in operands {
                    if let AsmOperand::Reg { dir, value, .. } = o {
                        i.names.extend(atom_name(value));
                        if *dir != AsmDir::In {
                            i.writes.extend(atom_name(value));
                        }
                    }
                }
            }
            StmtKind::Drop(d) => {
                i.names.insert(&d.name);
            }
            StmtKind::Reuse { name, ctor } => {
                i.names.insert(name);
                i.writes.insert(name);
                self.rhs_names_ctor(ctor, &mut i.names);
            }
            StmtKind::Rhs(r) => {
                self.rhs_names(r, &mut i.names);
                Self::rhs_writes(r, &mut i.writes);
            }
            StmtKind::Continue { .. } | StmtKind::Unreachable => {}
        }
        i
    }

    fn rhs_names_ctor(&self, c: &'a Ctor, out: &mut HashSet<&'a str>) {
        match c {
            Ctor::Named { fields, .. } => {
                out.extend(fields.iter().filter_map(|(_, a)| atom_name(a)))
            }
            Ctor::Tuple(xs) => out.extend(xs.iter().filter_map(atom_name)),
        }
    }

    /// The name `n` as the pattern `p` holds it.
    fn binder(&self, p: &'a Pat, n: &str) -> &'a str {
        fn find<'a>(p: &'a Pat, n: &str) -> Option<&'a str> {
            match p {
                Pat::Bind(m) if m == n => Some(m),
                Pat::Ctor {
                    fields: Some((fs, _)),
                    ..
                } => fs.iter().find_map(|(_, p)| find(p, n)),
                Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().find_map(|p| find(p, n)),
                Pat::Slice { elems, rest } => elems
                    .iter()
                    .find_map(|p| find(p, n))
                    .or_else(|| rest.as_ref().and_then(|r| r.as_deref()).filter(|r| *r == n)),
                _ => None,
            }
        }
        find(p, n).expect("a binder of the pattern")
    }

    // ---- the caller's borrow (E402) ----

    /// The variables the value of `r` borrows: those a call passes at the `from` positions of a
    /// function that returns a view (`Rhs.borrowSrcs`).
    fn borrow_srcs(&self, r: &'a Rhs) -> Vec<&'a str> {
        match r {
            Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => self.call_srcs(c),
            _ => Vec::new(),
        }
    }

    fn lent_positions(&self, c: &Call) -> Option<Vec<usize>> {
        lent_positions(self.g, c, |n| self.local(n))
    }

    fn call_srcs(&self, c: &'a Call) -> Vec<&'a str> {
        let Some(at) = self.lent_positions(c) else {
            return Vec::new();
        };
        at.iter()
            .filter_map(|&k| match c.args.get(k)? {
                Arg::Value(_, a, _) => atom_name(a),
                Arg::Place(p, _) => Some(p.root.as_str()),
                Arg::Cap(..) => None,
            })
            .collect()
    }

    fn ref_members(&self, r: &'a Rhs) -> Vec<&'a str> {
        let names: Vec<_> = match r {
            Rhs::Ctor(Ctor::Named { fields, .. }) => {
                fields.iter().filter_map(|(_, a)| atom_name(a)).collect()
            }
            Rhs::Ctor(Ctor::Tuple(args)) => args.iter().filter_map(atom_name).collect(),
            Rhs::Closure(c) => c.captures.iter().map(|(_, n, _)| n.as_str()).collect(),
            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) if !p.projs.is_empty() => vec![&p.root],
            _ => vec![],
        };
        names
            .into_iter()
            .filter(|n| self.ty.get(n).is_some_and(|t| holds_ref(&self.g.ctors, t)))
            .collect()
    }

    /// Names whose existing loans a value can carry forward. Calls contribute their declared
    /// sources separately: viewing an owned value starts a loan rather than copying one.
    fn value_inputs(r: &'a Rhs) -> Vec<&'a str> {
        match r {
            Rhs::Atom(a) => atom_name(a).into_iter().collect(),
            Rhs::Proj(p)
            | Rhs::Copy(p)
            | Rhs::Move(p)
            | Rhs::Dyn { place: p, .. }
            | Rhs::Widen { place: p, .. } => vec![&p.root],
            Rhs::Ctor(Ctor::Tuple(xs)) => xs.iter().filter_map(atom_name).collect(),
            Rhs::Ctor(Ctor::Named { fields, .. }) => {
                fields.iter().filter_map(|(_, a)| atom_name(a)).collect()
            }
            // A closure holds what it captures (4.6).
            Rhs::Closure(c) => c.captures.iter().map(|(_, n, _)| n.as_str()).collect(),
            _ => Vec::new(),
        }
    }

    /// View-bearing bindings of a declaration, each with the record fields that lead to it from
    /// the bound value, where only record and variant patterns lie between. Destructuring a
    /// constructor in the same statement follows the operand of each field directly.
    fn view_binds(&self, p: &'a Pat, t: &Type, r: &'a Rhs) -> Vec<ViewBind<'a>> {
        fn walk<'a>(
            g: &Globals<'_>,
            p: &'a Pat,
            t: &Type,
            fields: Option<&'a [Atom]>,
            inputs: &[&'a str],
            trail: Option<Vec<&'a str>>,
            out: &mut Vec<ViewBind<'a>>,
        ) {
            match (p, t) {
                (Pat::Bind(n), _) if carries_view(g, t) => out.push((n, inputs.to_vec(), trail)),
                (Pat::Tuple(ps), Type::Tuple(ts)) => {
                    for (i, (p, t)) in ps.iter().zip(ts).enumerate() {
                        if let Some(a) = fields.and_then(|fs| fs.get(i)) {
                            let from: Vec<_> = atom_name(a).into_iter().collect();
                            walk(g, p, t, None, &from, None, out);
                        } else {
                            let trail = trail.clone().and_then(|mut p| {
                                p.push(TUPLE_FIELDS.get(i)?);
                                Some(p)
                            });
                            walk(g, p, t, None, inputs, trail, out);
                        }
                    }
                }
                // A record or variant pattern: each field's binder holds what the value holds,
                // at the field's declared type.
                (
                    Pat::Ctor {
                        path,
                        fields: Some((fs, _)),
                    },
                    Type::Named(n),
                ) => {
                    use yan_core::facts::Body;
                    let Some(d) = g.decl(&n.path.join(".")) else {
                        return;
                    };
                    let declared = match d.at(&n.args) {
                        Body::Record(fs) => fs,
                        Body::Sum(vs) => (vs.into_iter())
                            .find(|(v, _)| path.last() == Some(v))
                            .map(|(_, fs)| fs)
                            .unwrap_or_default(),
                        Body::Newtype(_) | Body::Capability { .. } => return,
                    };
                    for (f, sub) in fs {
                        if let Some((_, t)) = declared.iter().find(|(d, _)| d == f) {
                            let trail = trail.clone().map(|mut p| {
                                p.push(f.as_str());
                                p
                            });
                            walk(g, sub, t, None, inputs, trail, out);
                        }
                    }
                }
                _ => {}
            }
        }

        let mut out = Vec::new();
        let fields = match r {
            Rhs::Ctor(Ctor::Tuple(xs)) => Some(xs.as_slice()),
            _ => None,
        };
        let trail = fields.is_none().then(Vec::new);
        walk(
            self.g,
            p,
            t,
            fields,
            &Self::value_inputs(r),
            trail,
            &mut out,
        );
        out
    }

    /// The variables a statement binds or assigns to a value that carries a borrow of one of `c`
    /// (`Stmt.carries`): a view made from one of `c`, or a copy of one. A statement with blocks
    /// carries what its blocks assign such a value to outside the names each block binds, the
    /// variables of an enclosing block (#3132): a loop body as it runs again, to a fixed point, a
    /// `match` on one of `c` through the names its patterns bind, and a `par` that exports its
    /// bindings with them.
    fn carries(&self, c: &[&'a str], s: &'a Stmt) -> Vec<&'a str> {
        // Only a statement with blocks inside a loop is asked again, by the loop's fixed point;
        // anything else is asked once per carried set, so caching it would keep a set per
        // statement of a flat block.
        // A join point body followed for a `jump` back into it gives a partial answer until its
        // fixed point ends, so nothing is cached while one is followed.
        if !has_blocks(s) || self.in_loop.get() == 0 || !self.jp_visiting.borrow().is_empty() {
            return self.carries_of(c, s);
        }
        // What `s` carries depends only on the names of `c` that `s` names, so they are the key:
        // a statement that reads none of a growing carried set keeps one small key.
        let names = &self.info(s).names;
        let mut key: Vec<&'a str> = (c.iter().copied()).filter(|n| names.contains(n)).collect();
        key.sort_unstable();
        key.dedup();
        let key = (s as *const Stmt, key);
        if let Some(v) = self.carried.borrow().get(&key) {
            return v.clone();
        }
        let v = self.carries_of(&key.1, s);
        self.carried.borrow_mut().insert(key, v.clone());
        v
    }

    fn carries_of(&self, c: &[&'a str], s: &'a Stmt) -> Vec<&'a str> {
        let (w, r) = match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                let call = self.borrow_srcs(rhs).iter().any(|y| c.contains(y));
                let mut out: Vec<&'a str> = self
                    .view_binds(pat, ty, rhs)
                    .into_iter()
                    .filter(|(_, from, _)| call || from.iter().any(|y| c.contains(y)))
                    .map(|(name, ..)| name)
                    .collect();
                out.extend(self.ref_store(rhs, c));
                return out;
            }
            StmtKind::Rhs(rhs) => return self.ref_store(rhs, c).into_iter().collect(),
            StmtKind::Assign { place, rhs, .. } => (place.root.as_str(), rhs),
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                let mut v = self.carries_out(c, &[], true, then, 0);
                v.extend(
                    els.iter()
                        .flat_map(|e| self.carries_out(c, &[], true, e, 0)),
                );
                return v;
            }
            StmtKind::Match { scrutinee, arms } => {
                let on = atom_name(scrutinee).is_some_and(|n| c.contains(&n));
                let mut v = Vec::new();
                for (q, b) in arms {
                    let names = self.pat_names(q, Site::Test);
                    // The pattern's names are the arm's own, not the incoming ones they shadow.
                    let mut c2: Vec<&'a str> =
                        (c.iter().copied()).filter(|n| !names.contains(n)).collect();
                    if on {
                        c2.extend(&names);
                    }
                    v.extend(self.carries_out(&c2, &names, true, b, 0));
                }
                return v;
            }
            StmtKind::Loop { body, .. } | StmtKind::ComptimeFor { body, .. } => {
                // The body runs again: what it carries grows until nothing new comes, then the
                // names it leaves outside its own bindings.
                let bound: Vec<&'a str> = match &s.kind {
                    StmtKind::ComptimeFor { name, .. } => vec![name],
                    _ => Vec::new(),
                };
                let mut c2: Vec<&'a str> =
                    (c.iter().copied()).filter(|n| !bound.contains(n)).collect();
                self.in_loop.set(self.in_loop.get() + 1);
                loop {
                    let new: Vec<&'a str> = (self.carries_all(&c2, &body.stmts).into_iter())
                        .filter(|w| !c2.contains(w))
                        .collect();
                    if new.is_empty() {
                        break;
                    }
                    for w in new {
                        if !c2.contains(&w) {
                            c2.push(w);
                        }
                    }
                }
                let v = self.carries_out(&c2, &bound, true, body, 0);
                self.in_loop.set(self.in_loop.get() - 1);
                if self.in_loop.get() == 0 {
                    self.carried.borrow_mut().clear();
                }
                return v;
            }
            StmtKind::Jp { params, body, .. } => {
                let bound: Vec<&'a str> = params.iter().map(param_name).collect();
                let c2: Vec<&'a str> = (c.iter().copied()).filter(|n| !bound.contains(n)).collect();
                return self.carries_out(&c2, &bound, true, body, 0);
            }
            StmtKind::With { name, body, .. } => {
                let c2: Vec<&'a str> = (c.iter().copied()).filter(|n| n != name).collect();
                return self.carries_out(&c2, &[name.as_str()], true, body, 0);
            }
            StmtKind::Deadline { body, .. } | StmtKind::Unsafe(body) => {
                return self.carries_out(c, &[], true, body, 0);
            }
            StmtKind::Par { blocks, .. } => {
                let own = !par_exports(blocks);
                return (blocks.iter())
                    .flat_map(|b| self.carries_out(c, &[], own, b, 0))
                    .collect();
            }
            StmtKind::Jump { args, .. } => {
                // `jump k(args)` binds `k`'s parameters to its arguments and runs `k`'s body,
                // which carries what it assigns from them to names it does not bind (#3144).
                let Some(&jp) = self.jump_to.get(&(s as *const Stmt)) else {
                    return Vec::new();
                };
                let StmtKind::Jp { params, body, .. } = &jp.kind else {
                    return Vec::new();
                };
                let ps: Vec<&'a str> = params.iter().map(param_name).collect();
                let from: Vec<&'a str> = (ps.iter().zip(args))
                    .filter(|(_, a)| atom_name(a).is_some_and(|n| c.contains(&n)))
                    .map(|(q, _)| *q)
                    .collect();
                if from.is_empty() {
                    return Vec::new();
                }
                return self.jp_carries(jp, &ps, from, body);
            }
            _ => return Vec::new(),
        };
        let mut from = self.borrow_srcs(r);
        from.extend(Self::value_inputs(r));
        from.extend(self.ref_members(r));
        if from.iter().any(|y| c.contains(y))
            && self.ty.get(w).is_none_or(|t| carries_view(self.g, t))
        {
            vec![w]
        } else {
            Vec::new()
        }
    }

    /// The reference a `std.arena.ref.set` of a reference stores, when it carries one of `c`:
    /// the stored reference then lives in the destination's slot, so the destination carries its
    /// borrows as an assignment of it would.
    fn ref_store(&self, r: &'a Rhs, c: &[&'a str]) -> Option<&'a str> {
        let Rhs::Call(call) = r else { return None };
        if self.via_var(call)
            || yan_std::registry::id(&call.path.join("."))
                != Some(yan_std::registry::id::STD_ARENA_REF_SET)
            || !matches!(call.targs.as_slice(), [TArg::Type(t)] if holds_view(self.g, t))
        {
            return None;
        }
        let [Arg::Value(_, dest, _), Arg::Value(_, stored, _)] = call.args.as_slice() else {
            return None;
        };
        let (dest, stored) = (atom_name(dest)?, atom_name(stored)?);
        c.contains(&stored).then_some(dest)
    }

    /// What the body of the join point `jp`, with parameters `ps`, carries from the parameters
    /// `from` to names it does not bind. A `jump` back into a body being followed asks for its
    /// parameters there: the body is followed again with them until nothing new is asked, so a
    /// join point that jumps to itself, which `yan check` accepts, is covered too.
    fn jp_carries(
        &self,
        jp: &'a Stmt,
        ps: &[&'a str],
        from: Vec<&'a str>,
        body: &'a Block,
    ) -> Vec<&'a str> {
        let key = jp as *const Stmt;
        {
            let mut v = self.jp_visiting.borrow_mut();
            if let Some(e) = v.iter_mut().find(|e| e.0 == key) {
                for q in from {
                    if !e.1.contains(&q) && !e.2.contains(&q) {
                        e.2.push(q);
                    }
                }
                return Vec::new();
            }
            v.push((key, from.clone(), Vec::new()));
        }
        let mut cur = from;
        loop {
            let out = self.carries_out(&cur, ps, true, body, 0);
            let mut v = self.jp_visiting.borrow_mut();
            let e = v.last_mut().expect("this join point is followed");
            if e.2.is_empty() {
                v.pop();
                return out;
            }
            let more = std::mem::take(&mut e.2);
            e.1.extend(more);
            cur = e.1.clone();
        }
    }

    /// What the statements `ss` carry from `c` as they run, in order, bound in them or not
    /// (`Block.carriesAll`).
    fn carries_all(&self, c: &[&'a str], ss: &'a [Stmt]) -> Vec<&'a str> {
        let mut c = c.to_vec();
        let mut out = Vec::new();
        for t in ss {
            let n = self.carries(&c, t);
            // What `t` binds is its own from here on, not an incoming name it shadows.
            let binds = self.top_binds(t);
            c.retain(|x| !binds.contains(x));
            c.extend(&n);
            out.extend(n);
        }
        out
    }

    /// What the statements of `b` from `from` on carry from `c` to names not bound by then
    /// (`Block.carriesOut`): `bound` and, when `own`, what their own `let`s bind before. Escapes
    /// are filtered at each block's boundary, so renaming a binder never changes what escapes.
    fn carries_out(
        &self,
        c: &[&'a str],
        bound: &[&'a str],
        own: bool,
        b: &'a Block,
        from: usize,
    ) -> Vec<&'a str> {
        let at = &self.blocks[&(b as *const Block)];
        let last = |c: &[&'a str]| c.iter().filter_map(|n| at.get(n)).map(|&(_, l)| l).max();
        // Only a statement that names a carried name can carry it on, so the scan ends at the
        // last use of one, not at the end of the block (#3151).
        let mut until = last(c);
        let mut c = c.to_vec();
        let mut bound = bound.to_vec();
        let mut out = Vec::new();
        for (i, t) in b.stmts.iter().enumerate().skip(from) {
            if until.is_none_or(|u| i > u) {
                break;
            }
            if own {
                bound.extend(self.top_binds(t));
            }
            let n = self.carries(&c, t);
            out.extend(n.iter().copied().filter(|w| !bound.contains(w)));
            let binds = self.top_binds(t);
            c.retain(|x| !binds.contains(x));
            until = until.max(last(&n));
            c.extend(n);
        }
        out
    }

    /// The names a statement binds in its own block (`Stmt.topBinds`): what a `let` binds, and
    /// what the branches of a `par` that exports them bind in theirs.
    fn top_binds(&self, s: &'a Stmt) -> Vec<&'a str> {
        match &s.kind {
            StmtKind::Let { pat, .. } => self.pat_names(pat, Site::Let),
            StmtKind::Par { blocks, .. } if par_exports(blocks) => (blocks.iter())
                .flat_map(|b| b.stmts.iter().flat_map(|t| self.top_binds(t)))
                .collect(),
            _ => Vec::new(),
        }
    }

    fn pat_names(&self, p: &'a Pat, site: Site) -> Vec<&'a str> {
        binders(self.g, p, site)
            .iter()
            .map(|n| self.binder(p, n))
            .collect()
    }

    /// Whether `y` is followed to its sources rather than borrowed as storage: a view or a value
    /// that holds one, a closure, or a lazy iterator (R1335). A container of closures owns
    /// storage a view of it borrows.
    fn is_view_var(&self, y: &str) -> bool {
        self.ty.get(y).is_some_and(|t| {
            holds_view(self.g, t) || matches!(t, Type::Fn(_)) || yan_core::failing::is_iter(t)
        })
    }

    /// Whether `y` can carry a view's sources (see [`carries_view`]).
    fn is_carrier(&self, y: &str) -> bool {
        self.ty.get(y).is_some_and(|t| carries_view(self.g, t))
    }

    /// The borrows `s` makes (`Stmt.borrows`), each a view with a source that is not a view: one
    /// it binds, or assigns from a call that returns a view (#3136), and one a block of it makes
    /// and leaves, by itself or by a copy, in a variable of an enclosing block (#3132). A loop
    /// body's are followed through the copies the body makes as it runs again; a `par` that
    /// exports its bindings leaves them too.
    fn borrows(&self, s: &'a Stmt) -> Vec<(&'a str, &'a str)> {
        let (x, rhs) = match &s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                let srcs = self.borrow_srcs(rhs);
                if srcs.is_empty() {
                    return Vec::new();
                }
                return self
                    .view_binds(pat, ty, rhs)
                    .into_iter()
                    .flat_map(|(x, ..)| {
                        srcs.iter()
                            .filter(|y| !self.is_view_var(y))
                            .map(move |&y| (x, y))
                    })
                    .collect();
            }
            StmtKind::Assign { place, rhs, .. } if place.projs.is_empty() => {
                (place.root.as_str(), rhs)
            }
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                let mut v = self.borrows_out(&[], true, then);
                if let Some(e) = els {
                    v.extend(self.borrows_out(&[], true, e));
                }
                return v;
            }
            StmtKind::Match { arms, .. } => {
                let mut v = Vec::new();
                for (q, b) in arms {
                    v.extend(self.borrows_out(&self.pat_names(q, Site::Test), true, b));
                }
                return v;
            }
            StmtKind::Loop { body, .. } | StmtKind::ComptimeFor { body, .. } => {
                let bound: Vec<&'a str> = match &s.kind {
                    StmtKind::ComptimeFor { name, .. } => vec![name],
                    _ => Vec::new(),
                };
                let mut v = self.borrows_out(&bound, true, body);
                for (w, y) in v.clone() {
                    for u in self.carries(&[w], s) {
                        if !v.contains(&(u, y)) {
                            v.push((u, y));
                        }
                    }
                }
                return v;
            }
            StmtKind::Jp { params, body, .. } => {
                let bound: Vec<&'a str> = params.iter().map(param_name).collect();
                return self.borrows_out(&bound, true, body);
            }
            StmtKind::With { name, body, .. } => {
                return self.borrows_out(&[name.as_str()], true, body);
            }
            StmtKind::Deadline { body, .. } | StmtKind::Unsafe(body) => {
                return self.borrows_out(&[], true, body);
            }
            StmtKind::Par { blocks, .. } => {
                let own = !par_exports(blocks);
                return (blocks.iter())
                    .flat_map(|b| self.borrows_out(&[], own, b))
                    .collect();
            }
            _ => return Vec::new(),
        };
        let mut out: Vec<(&str, &str)> = Vec::new();
        for y in self.borrow_srcs(rhs) {
            if !self.is_view_var(y) && !out.iter().any(|(_, z)| *z == y) {
                out.push((x, y));
            }
        }
        out
    }

    /// The borrows the statements of `b` make that outlive it (`Block.borrowsOut`): the view, or
    /// each copy of it the rest of the block makes, to a name the block has not bound by then.
    fn borrows_out(&self, bound: &[&'a str], own: bool, b: &'a Block) -> Vec<(&'a str, &'a str)> {
        let initial = bound.len();
        let mut bound = bound.to_vec();
        let mut out = Vec::new();
        for (i, s) in b.stmts.iter().enumerate() {
            if own {
                bound.extend(self.top_binds(s));
            }
            for (x, y) in self.borrows(s) {
                let mut ws = vec![x];
                ws.extend(self.carries_out(&[x], &bound, own, b, i + 1));
                for w in ws {
                    if bound.contains(&w) {
                        continue;
                    }
                    if bound[initial..].contains(&y)
                        && self
                            .ty
                            .get(y)
                            .is_some_and(|t| matches!(t, Type::Named(n) if n.path == ["Arena"]))
                    {
                        self.err414(s.span, "E414.arena_ends_with_scope", &[("root", y)]);
                    } else if !out.contains(&(w, y)) {
                        out.push((w, y));
                    }
                }
            }
        }
        out
    }

    fn jp_set(&self, b: &Block) -> &HashSet<&'a str> {
        &self.jp_names[&(b as *const Block)]
    }

    /// The borrows broken in block `b` (`Block.borrowBadAt`): `after` holds the names read after
    /// it, `wrap` says it is a loop body, `pre` the names read before it in that body.
    fn bad_at<'s>(&'s self, after: &Later<'s, 'a>, wrap: bool, pre: &Later<'s, 'a>, b: &'a Block)
    where
        'a: 's,
    {
        let at = &self.blocks[&(b as *const Block)];
        let jps = jps(b);
        let jn = self.jp_set(b);
        for (i, s) in b.stmts.iter().enumerate() {
            let pre_i = pre.with(Part::Before(at, i));
            let mut later = after.with(Part::Set(jn));
            if wrap {
                later.parts.extend(pre_i.parts.iter().copied());
            }
            for (x, y) in self.borrows(s) {
                let broke = self.keeps(&later, vec![x], y, b, i + 1).or_else(|| {
                    let read = later.with(Part::From(at, i + 1)).contains(x);
                    let jp = jps.iter().find(|j| !self.info(j).keeps(y))?;
                    read.then(|| self.broke(y, jp, None))
                });
                if let Some(br) = broke {
                    self.report(y, x, br);
                }
            }
            let inner = after.with(Part::From(at, i + 1)).with(Part::Set(jn));
            self.bad_stmt(&inner, wrap, &pre_i, s);
        }
    }

    fn bad_stmt<'s>(&'s self, later: &Later<'s, 'a>, wrap: bool, pre: &Later<'s, 'a>, s: &'a Stmt)
    where
        'a: 's,
    {
        let none = Later::default();
        match &s.kind {
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                self.bad_at(later, wrap, pre, then);
                if let Some(e) = els {
                    self.bad_at(later, wrap, pre, e);
                }
            }
            StmtKind::Match { arms, .. } => {
                for (_, b) in arms {
                    self.bad_at(later, wrap, pre, b);
                }
            }
            StmtKind::Loop { body, .. } | StmtKind::ComptimeFor { body, .. } => {
                self.bad_at(later, true, if wrap { pre } else { &none }, body);
                // A loan the loop leaves in a variable reaches the top of the next iteration, so
                // the body keeps its source from its start while the variable is still to be
                // read (#3143, #3140).
                let mut top = later.with(Part::Set(self.jp_set(body)));
                if wrap {
                    top.parts.extend(pre.parts.iter().copied());
                }
                for (w, y) in self.borrows(s) {
                    if let Some(br) = self.keeps(&top, vec![w], y, body, 0) {
                        self.report(y, w, br);
                    }
                }
            }
            StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => self.bad_at(later, wrap, pre, body),
            StmtKind::Par { blocks, .. } => {
                for b in blocks {
                    self.bad_at(later, wrap, pre, b);
                }
            }
            _ => {}
        }
    }

    /// Whether `b` from statement `from` on keeps `y` while a name of `c` is still to be read
    /// (`Block.borrowKeeps`); where it does not, the statement that breaks it.
    fn keeps<'s>(
        &'s self,
        later: &Later<'s, 'a>,
        mut c: Vec<&'a str>,
        y: &str,
        b: &'a Block,
        from: usize,
    ) -> Option<Break> {
        let at = &self.blocks[&(b as *const Block)];
        let read_after =
            |n: &&str, k: usize| at.get(n).is_some_and(|&(_, last)| last > k) || later.contains(n);
        for k in from..b.stmts.len() {
            let t = &b.stmts[k];
            let n = self.carries(&c, t);
            if c.iter().any(|v| read_after(v, k)) {
                if !self.info(t).keeps(y) {
                    let used = (b.stmts[k + 1..].iter())
                        .find(|u| (c.iter().chain(&n)).any(|v| self.info(u).names.contains(v)))
                        .map(|u| u.span);
                    return Some(self.broke(y, t, used));
                }
            } else if n.iter().any(|v| read_after(v, k)) {
                // Only the copies `t` makes are read after it: `t` reads `c` last, with what
                // follows it read later (#3132).
                if let Some(br) = self.last(&later.with(Part::From(at, k + 1)), &c, y, t) {
                    return Some(br);
                }
            } else {
                return self.last(later, &c, y, t);
            }
            for w in n {
                if !c.contains(&w) {
                    c.push(w);
                }
            }
        }
        None
    }

    /// The statement `t` that reads a name of `c` last keeps `y` until its own last read
    /// (`Stmt.borrowLast`). A branch's join points run at each `jump` to them, so the names
    /// their bodies read are still to be read at every statement of the branch (#3075).
    fn last<'s>(
        &'s self,
        later: &Later<'s, 'a>,
        c: &[&'a str],
        y: &str,
        t: &'a Stmt,
    ) -> Option<Break> {
        let keeps = |b: &'a Block| {
            let later = later.with(Part::Set(self.jp_set(b)));
            self.keeps(&later, c.to_vec(), y, b, 0)
        };
        let named = |ns: &HashSet<&str>| c.iter().any(|n| ns.contains(n));
        let whole = |t: &'a Stmt| (!self.info(t).keeps(y)).then(|| self.broke(y, t, None));
        let in_c = |a: &Atom| atom_name(a).is_some_and(|n| c.contains(&n));
        match &t.kind {
            StmtKind::If { cond, then, els } => {
                if in_c(cond) {
                    return whole(t);
                }
                keeps(then).or_else(|| els.as_ref().and_then(&keeps))
            }
            StmtKind::Match { scrutinee, arms } => {
                if in_c(scrutinee) {
                    return whole(t);
                }
                arms.iter().find_map(|(p, b)| {
                    if binders(self.g, p, Site::Test).iter().any(|n| n == y) {
                        return Some(self.broke(y, t, None));
                    }
                    keeps(b)
                })
            }
            StmtKind::Let { pat, rhs, .. } => {
                let mut rn = HashSet::new();
                self.rhs_names(rhs, &mut rn);
                if named(&rn) {
                    return self.rhs_break(y, t, rhs);
                }
                let bound = binders(self.g, pat, Site::Let);
                if bound.iter().any(|n| c.contains(&n.as_str())) {
                    whole(t)
                } else {
                    None
                }
            }
            StmtKind::Assign { place, rhs, .. } => {
                let mut pn = HashSet::new();
                place_names(place, &mut pn);
                if named(&pn) {
                    return whole(t);
                }
                let mut rn = HashSet::new();
                self.rhs_names(rhs, &mut rn);
                if named(&rn) {
                    self.rhs_break(y, t, rhs)
                } else {
                    None
                }
            }
            _ if named(&self.info(t).names) => whole(t),
            _ => None,
        }
    }

    /// A `let` or an assignment whose right-hand side reads the view last: only that right-hand
    /// side must keep `y`, not the binding it then makes.
    fn rhs_break(&self, y: &str, t: &'a Stmt, rhs: &'a Rhs) -> Option<Break> {
        let mut w = HashSet::new();
        Self::rhs_writes(rhs, &mut w);
        let moved = own::consumed(&t.kind).iter().any(|n| *n == y);
        (w.contains(y) || moved).then_some(Break {
            at: Self::arg_at(y, t).unwrap_or(t.span),
            key: if moved {
                "E402.source_moved"
            } else {
                "E402.source_written"
            },
            used: None,
        })
    }

    /// The break of a borrow of `y` at the statement `t` that does not keep it, classified at
    /// the innermost statement that writes or moves `y`.
    fn broke(&self, y: &str, t: &'a Stmt, used: Option<Span>) -> Break {
        let s = self.breaker(y, t);
        let assigned = match &s.kind {
            StmtKind::Assign { place, .. } => place.projs.is_empty() && place.root == y,
            StmtKind::Let { pat, .. } => binders(self.g, pat, Site::Let).iter().any(|n| n == y),
            StmtKind::Match { .. } => true,
            _ => false,
        };
        let key = if self.info(s).moves.contains(y) {
            "E402.source_moved"
        } else if assigned {
            "E402.source_assigned"
        } else {
            "E402.source_written"
        };
        Break {
            at: Self::arg_at(y, s).unwrap_or(s.span),
            key,
            used,
        }
    }

    /// The `inout` or `sink` argument of `s`'s call that passes `y`: the offending argument.
    fn arg_at(y: &str, s: &Stmt) -> Option<Span> {
        let c = match &s.kind {
            StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
                match rhs {
                    Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. } => c,
                    _ => return None,
                }
            }
            StmtKind::Become(c) | StmtKind::Assert(Expr::Call(c)) => c,
            _ => return None,
        };
        c.args.iter().find_map(|a| match a {
            Arg::Value(Conv::Inout | Conv::Sink, Atom::Name(n, _), at) if n == y => Some(*at),
            _ => None,
        })
    }

    /// The innermost statement of `t` that writes or moves `y`.
    fn breaker(&self, y: &str, t: &'a Stmt) -> &'a Stmt {
        let inner: Vec<&Block> = match &t.kind {
            StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                std::iter::once(then).chain(els).collect()
            }
            StmtKind::Match { arms, .. } => {
                if arms
                    .iter()
                    .any(|(p, _)| binders(self.g, p, Site::Test).iter().any(|n| n == y))
                {
                    return t;
                }
                arms.iter().map(|(_, b)| b).collect()
            }
            StmtKind::Loop { body, .. }
            | StmtKind::ComptimeFor { body, .. }
            | StmtKind::Jp { body, .. }
            | StmtKind::With { body, .. }
            | StmtKind::Deadline { body, .. }
            | StmtKind::Unsafe(body) => vec![body],
            StmtKind::Par { blocks, .. } => blocks.iter().collect(),
            _ => Vec::new(),
        };
        (inner.iter().flat_map(|b| &b.stmts))
            .find(|s| !self.info(s).keeps(y))
            .map_or(t, |s| self.breaker(y, s))
    }

    fn report(&self, y: &str, x: &str, br: Break) {
        let msg = yan_diag::message(br.key, &[("n", y), ("v", x)]);
        self.broken.borrow_mut().push((br.at, msg, br.used));
    }

    // ---- the `from` rules (E414) ----

    fn err414(&self, at: Span, key: &str, args: &[(&str, &str)]) {
        self.errs414
            .borrow_mut()
            .push((at, yan_diag::message(key, args)));
    }

    /// `from` names parameters a view can borrow; a function that returns a view has a `from`
    /// clause; no failure is a view.
    fn clause_rules(&self) {
        let def = self.def;
        let f = def.path.join(".");
        let at = def.name_span;
        // A value of a copy type that is no view owns nothing a view could point into, and a
        // `sink` parameter ends with the call. An `inout` one lends (lending iterators, 4.5).
        let lends = |conv: Conv, ty: &Type| {
            conv != Conv::Sink && (holds_view(self.g, ty) || !self.g.ctors.is_copy(ty))
        };
        for n in &def.from {
            let p = def.params.iter().find_map(|p| match p {
                Param::Value { conv, name, ty, .. } if name == n => Some((*conv, ty)),
                _ => None,
            });
            let Some((conv, ty)) = p else {
                self.err414(at, "E414.from_not_parameter", &[("n", n), ("f", &f)]);
                continue;
            };
            if !lends(conv, ty) {
                self.err414(at, "E414.from_not_lent", &[("n", n)]);
            }
        }
        // With no parameter that lends or holds a view, there is nothing to name: what the
        // function returns is checked against its empty `from` at the return (R1462), the one
        // finding. A view passed in is a source the body holds no loan on.
        let lent = (def.params.iter()).any(|p| {
            matches!(p, Param::Value { conv, ty, .. } if lends(*conv, ty) || holds_view(self.g, ty))
        });
        if holds_view(self.g, &def.ret) && def.from.is_empty() && lent {
            self.err414(at, "E414.view_without_from", &[("f", &f)]);
        }
        if def.fail.as_ref().is_some_and(|t| holds_view(self.g, t)) {
            self.err414(at, "E414.fails_with_view", &[]);
        }
    }

    /// The type of the scrutinee of each `match` in `b` that matches a name whose type is in
    /// sight there: `scope`, the names bound around `b` with their types, and what the
    /// statements before it in its block bind. Returns the names in sight at the end of `b`.
    fn scrutinee_types(
        &self,
        b: &'a Block,
        mut scope: HashMap<&'a str, Type>,
        out: &mut HashMap<*const Stmt, Type>,
    ) -> HashMap<&'a str, Type> {
        // The checker keeps one flat scope: what a nested body binds stays in sight after it,
        // except the names a match arm's pattern or a `with` binds, whose outer bindings come back.
        let nested = |scope: HashMap<&'a str, Type>,
                      names: &[&str],
                      typed: Vec<(&'a str, Type)>,
                      body: &'a Block,
                      restore: bool,
                      out: &mut HashMap<*const Stmt, Type>|
         -> HashMap<&'a str, Type> {
            let outer: Vec<_> = (names.iter())
                .filter_map(|n| scope.get_key_value(*n).map(|(k, t)| (*k, t.clone())))
                .collect();
            let mut h = scope;
            names.iter().for_each(|n| _ = h.remove(*n));
            h.extend(typed);
            let mut h = self.scrutinee_types(body, h, out);
            if restore {
                names.iter().for_each(|n| _ = h.remove(*n));
                h.extend(outer);
            }
            h
        };
        for s in &b.stmts {
            match &s.kind {
                StmtKind::Let { pat, ty, .. } => {
                    let mut typed = Vec::new();
                    bind_types(self.g, pat, ty, Site::Let, &mut typed);
                    self.pat_names(pat, Site::Let)
                        .iter()
                        .for_each(|n| _ = scope.remove(n));
                    scope.extend(typed);
                }
                StmtKind::Match { scrutinee, arms } => {
                    let t = match scrutinee {
                        Atom::Name(x, _) => scope.get(x.as_str()).cloned(),
                        _ => None,
                    };
                    for (p, arm) in arms {
                        let mut typed = Vec::new();
                        if let Some(t) = &t {
                            bind_types(self.g, p, t, Site::Test, &mut typed);
                        }
                        // What the arm binds, as the checker scopes it: a variant's name tests
                        // for the variant and leaves an outer binding of it in sight.
                        let mut names = Vec::new();
                        super::pat_names(p, &mut names, self.g.ctors.variants());
                        let names: Vec<&str> = names.iter().map(Name::as_str).collect();
                        scope = nested(scope, &names, typed, arm, true, out);
                    }
                    if let Some(t) = t {
                        out.insert(s as *const Stmt, t);
                    }
                }
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    scope = self.scrutinee_types(then, scope, out);
                    if let Some(e) = els {
                        scope = self.scrutinee_types(e, scope, out);
                    }
                }
                StmtKind::Loop { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::Unsafe(body) => scope = self.scrutinee_types(body, scope, out),
                StmtKind::ComptimeFor { name, body, .. } => {
                    scope = nested(scope, &[name.as_str()], Vec::new(), body, false, out);
                }
                StmtKind::With { name, body, .. } => {
                    scope = nested(scope, &[name.as_str()], Vec::new(), body, true, out);
                }
                StmtKind::Jp { params, body, .. } => {
                    let names: Vec<&'a str> = params.iter().map(param_name).collect();
                    let typed = (params.iter())
                        .filter_map(|p| match p {
                            Param::Value { name, ty, .. } => Some((name.as_str(), ty.clone())),
                            Param::Cap { .. } => None,
                        })
                        .collect();
                    scope = nested(scope, &names, typed, body, false, out);
                }
                // The checker runs the branches in turn on its one scope, and a `par` that
                // exports nothing gives back the scope it found.
                StmtKind::Par { blocks, .. } => {
                    let outer = (!par_exports(blocks)).then(|| scope.clone());
                    for blk in blocks {
                        scope = self.scrutinee_types(blk, scope, out);
                    }
                    if let Some(outer) = outer {
                        scope = outer;
                    }
                }
                _ => {}
            }
        }
        scope
    }

    /// Every statement of `b`, nested ones included (not a closure's body).
    fn all_stmts(b: &'a Block, out: &mut Vec<&'a Stmt>) {
        for s in &b.stmts {
            out.push(s);
            match &s.kind {
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    Self::all_stmts(then, out);
                    if let Some(e) = els {
                        Self::all_stmts(e, out);
                    }
                }
                StmtKind::Match { arms, .. } => {
                    for (_, b) in arms {
                        Self::all_stmts(b, out);
                    }
                }
                StmtKind::Loop { body, .. }
                | StmtKind::ComptimeFor { body, .. }
                | StmtKind::Jp { body, .. }
                | StmtKind::With { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::Unsafe(body) => Self::all_stmts(body, out),
                StmtKind::Par { blocks, .. } => {
                    for b in blocks {
                        Self::all_stmts(b, out);
                    }
                }
                _ => {}
            }
        }
    }

    /// Follow the projection `projs` of `root`, then the record fields `then`, through known
    /// constructor fields. If a base can have several definitions (or is an opaque call result),
    /// retain the origins of the whole base.
    fn projected_input(
        root: &'a str,
        projs: &[Proj],
        then: &[&str],
        ctors: &HashMap<&'a str, &'a Ctor>,
    ) -> Option<&'a str> {
        let mut base = root;
        let fields = (projs.iter())
            .map(|proj| match proj {
                Proj::Field(f, _) => Some(f.as_str()),
                _ => None,
            })
            .chain(then.iter().map(|f| Some(*f)));
        for f in fields {
            let Some(f) = f else { break };
            let Some(ctor) = ctors.get(base) else { break };
            let field = match ctor {
                Ctor::Tuple(xs) => f
                    .strip_prefix('_')
                    .and_then(|i| i.parse::<usize>().ok())
                    .and_then(|i| xs.get(i)),
                Ctor::Named { fields, .. } => fields.iter().find(|(n, _)| n == f).map(|(_, a)| a),
            };
            base = atom_name(field?)?;
        }
        Some(base)
    }

    /// A function that returns a view does not `become`, and returns only views of the
    /// parameters its `from` clause names (`Fn.viewErrors`).
    fn returns(&self, b: &'a Block) {
        if !carries_view(self.g, &self.def.ret) {
            return;
        }
        let mut stmts = Vec::new();
        Self::all_stmts(b, &mut stmts);
        if holds_view(self.g, &self.def.ret) {
            for s in &stmts {
                if let StmtKind::Become(_) = s.kind {
                    self.err414(s.span, "E414.become_returns_view", &[]);
                }
            }
        }
        // A unique constructor definition can answer queries about one field. A write
        // anywhere in the function can invalidate that answer, including an inout call.
        let mut ctors = HashMap::new();
        let mut writes = HashMap::new();
        for p in &self.def.params {
            writes.insert(param_name(p), 1);
        }
        for s in &stmts {
            if !has_blocks(s) {
                for &n in &self.info(s).writes {
                    *writes.entry(n).or_insert(0) += 1;
                }
            }
            match &s.kind {
                StmtKind::Let {
                    pat: Pat::Bind(n),
                    rhs: Rhs::Ctor(ctor),
                    ..
                } => {
                    ctors.insert(n.as_str(), ctor);
                }
                StmtKind::Match { arms, .. } => {
                    for (p, _) in arms {
                        for n in self.pat_names(p, Site::Test) {
                            *writes.entry(n).or_insert(0) += 1;
                        }
                    }
                }
                StmtKind::Jp { params, .. } => {
                    for p in params {
                        *writes.entry(param_name(p)).or_insert(0) += 1;
                    }
                }
                StmtKind::ComptimeFor { name, .. } | StmtKind::With { name, .. } => {
                    *writes.entry(name.as_str()).or_insert(0) += 1;
                }
                _ => {}
            }
        }
        ctors.retain(|n, _| writes.get(n) == Some(&1));
        // Where the storage of each local that owns some lies, by its bindings: its own for a
        // `let` of a single name or of a value no place holds, and a join point parameter; the
        // place's for a binder of a pattern over a place, which names part of it, as its sources
        // do. A binder whose type the pattern does not tell is left out, as is one that owns no
        // storage.
        let mut scrutinees = HashMap::new();
        let params = (self.def.params.iter())
            .filter_map(|p| match p {
                Param::Value { name, ty, .. } => Some((name.as_str(), ty.clone())),
                Param::Cap { .. } => None,
            })
            .collect();
        self.scrutinee_types(b, params, &mut scrutinees);
        let mut stores: HashMap<&'a str, Vec<Storage<'a>>> = HashMap::new();
        for s in &stmts {
            let at = *s as *const Stmt;
            let mut bound = Vec::new();
            let mut place = None;
            match &s.kind {
                StmtKind::Let { pat, ty, rhs, .. } => {
                    bind_types(self.g, pat, ty, Site::Let, &mut bound);
                    place = match rhs {
                        _ if matches!(pat, Pat::Bind(_)) => None,
                        Rhs::Atom(Atom::Name(n, _)) => Some((n.as_str(), &[][..], pat)),
                        Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => {
                            Some((p.root.as_str(), &p.projs[..], pat))
                        }
                        _ => None,
                    };
                }
                StmtKind::Match {
                    scrutinee: Atom::Name(x, _),
                    arms,
                } => {
                    if let Some(t) = scrutinees.get(&at) {
                        for (p, _) in arms {
                            let mut here = Vec::new();
                            bind_types(self.g, p, t, Site::Test, &mut here);
                            for (n, t) in here {
                                let into = field_trail(self.g, p, n)
                                    .map(|path| Self::projected_input(x, &[], &path, &ctors))
                                    .unwrap_or(Some(x.as_str()));
                                if owns_storage(self.g, &t) {
                                    let place = into.map_or(Storage::None, |m| Storage::In(m, at));
                                    stores.entry(n).or_default().push(place);
                                }
                            }
                        }
                    }
                }
                StmtKind::Jp { params, .. } => {
                    bound.extend(params.iter().filter_map(|p| match p {
                        Param::Value { name, ty, .. } => Some((name.as_str(), ty.clone())),
                        Param::Cap { .. } => None,
                    }))
                }
                _ => {}
            }
            for (n, t) in bound {
                if owns_storage(self.g, &t) {
                    let place = match place {
                        Some((root, projs, pat)) => field_trail(self.g, pat, n)
                            .map(|path| Self::projected_input(root, projs, &path, &ctors))
                            .unwrap_or(Some(root))
                            .map_or(Storage::None, |m| Storage::In(m, at)),
                        None => Storage::Own,
                    };
                    stores.entry(n).or_default().push(place);
                }
            }
        }
        // What each view variable borrows: the least solution of its bindings.
        let mut binds = Vec::new();
        for s in &stmts {
            let at = *s as *const Stmt;
            match &s.kind {
                StmtKind::Let { pat, ty, rhs, .. } => {
                    for (x, inputs, path) in self.view_binds(pat, ty, rhs) {
                        let place = match rhs {
                            Rhs::Atom(Atom::Name(n, _)) => Some((n, &[][..])),
                            Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p) => {
                                Some((&p.root, &p.projs[..]))
                            }
                            _ => None,
                        };
                        match (place, path) {
                            // A field a pattern binds out of a place: that field's operand where
                            // its constructor is known, as for a projection of the field.
                            (Some((root, projs)), Some(path)) if !path.is_empty() => {
                                let input = Self::projected_input(root, projs, &path, &ctors);
                                binds.push((x, None, input.into_iter().collect(), at));
                            }
                            _ => binds.push((x, Some(rhs), inputs, at)),
                        }
                    }
                }
                StmtKind::Assign { place, rhs, .. } if self.is_carrier(&place.root) => {
                    binds.push((place.root.as_str(), Some(rhs), Self::value_inputs(rhs), at));
                }
                StmtKind::Match {
                    scrutinee: Atom::Name(x, _),
                    arms,
                } => {
                    // Each binder holds the field of the scrutinee it binds, where the
                    // scrutinee's constructor is known, as a `let` pattern's binder does.
                    for (p, _) in arms {
                        for n in self.pat_names(p, Site::Test) {
                            let input = match field_trail(self.g, p, n) {
                                Some(path) => Self::projected_input(x, &[], &path, &ctors),
                                None => Some(x.as_str()),
                            };
                            binds.push((n, None, input.into_iter().collect(), at));
                        }
                    }
                }
                StmtKind::Jump { args, .. } => {
                    if let Some(jp) = self.jump_to.get(&(*s as *const Stmt))
                        && let StmtKind::Jp { params, .. } = &jp.kind
                    {
                        for (p, a) in params.iter().zip(args) {
                            if matches!(p, Param::Value { ty, .. } if carries_view(self.g, ty)) {
                                binds.push((
                                    param_name(p),
                                    None,
                                    atom_name(a).into_iter().collect(),
                                    at,
                                ));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut srcs: HashMap<&'a str, BTreeSet<Src<'a>>> =
            binds.iter().map(|(x, ..)| (*x, BTreeSet::new())).collect();
        // Where a parameter's own binding is out of sight: under a binder of its name, or after
        // an assignment of the whole of it earlier in the same block or before every `jump` into
        // a join point.
        let sight = self.out_of_sight(b);
        let hidden = &sight.hidden;
        // A call's result borrows its `from` arguments, which it takes by `let`: it holds the
        // views they hold or views of their storage, never their storage itself. So a parameter
        // one of them holds is viewed, unless it is a closure or a lazy iterator, passed on as itself
        // (#3299, R1335). For a
        // parameter that holds a view the two are lent alike, so only owned storage tells them
        // apart: an argument that owns storage is borrowed as itself too, beside what it
        // carries, a parameter as viewed and a local, or a binder that hides a parameter of its
        // name, as a local.
        let call_result = |srcs: &HashMap<&'a str, BTreeSet<Src<'a>>>,
                           c: &'a Call,
                           at: *const Stmt|
         -> BTreeSet<Src<'a>> {
            let own = (self.call_srcs(c).into_iter())
                .flat_map(|y| self.storage(y, at, &sight.shadowed, &stores))
                .collect::<Vec<_>>();
            (self.call_srcs(c).into_iter())
                .flat_map(|y| self.src_at(srcs, hidden, at, y))
                .map(|s| match s {
                    Src::Param(p) if !self.is_fn_param(p) => Src::Viewed(p),
                    s => s,
                })
                .chain(own)
                .collect()
        };
        loop {
            let mut changed = false;
            for (x, r, inputs, at) in &binds {
                let src = |y: &str| self.src_at(&srcs, hidden, *at, y);
                let new: BTreeSet<_> = match r {
                    Some(Rhs::Call(c) | Rhs::Try(c) | Rhs::Propagate { call: c, .. }) => {
                        call_result(&srcs, c, *at)
                    }
                    Some(Rhs::Proj(p) | Rhs::Copy(p) | Rhs::Move(p)) if !p.projs.is_empty() => {
                        Self::projected_input(&p.root, &p.projs, &[], &ctors)
                            .into_iter()
                            .flat_map(src)
                            .collect()
                    }
                    Some(Rhs::Ctor(_) | Rhs::Closure(_)) => inputs
                        .iter()
                        .filter(|y| srcs.contains_key(**y) || self.is_carrier(y))
                        .flat_map(|y| src(y))
                        .collect(),
                    _ => inputs.iter().flat_map(|y| src(y)).collect(),
                };
                let old = srcs.get_mut(x).expect("all carriers initialized");
                let n = old.len();
                old.extend(new);
                changed |= old.len() != n;
            }
            if !changed {
                break;
            }
        }
        // Each closure bound once, with the statement that makes it: its captures are read there.
        let closures: HashMap<&'a str, (*const Stmt, &'a Closure)> = (stmts.iter())
            .filter_map(|s| match &s.kind {
                StmtKind::Let {
                    pat: Pat::Bind(n),
                    rhs: Rhs::Closure(c),
                    ..
                } if writes.get(n.as_str()) == Some(&1) => {
                    Some((n.as_str(), (*s as *const Stmt, &**c)))
                }
                _ => None,
            })
            .collect();
        for s in &stmts {
            let at = *s as *const Stmt;
            // A `become` returns its callee's result, as a call's result is followed above; a
            // view result is refused above, and a borrowed local is E420.
            if let StmtKind::Become(c) = &s.kind {
                let unnamed = (call_result(&srcs, c, at).iter()).find_map(|src| self.unlent(src));
                if let Some(n) = unnamed.filter(|_| !holds_view(self.g, &self.def.ret)) {
                    self.err414(s.span, "E414.closure_unnamed_source", &[("n", n)]);
                }
                continue;
            }
            let StmtKind::Ret(Atom::Name(x, _)) = &s.kind else {
                continue;
            };
            // A returned closure made here: E406 at the capture that borrows what `from` does
            // not name, as the surface checker reports it.
            if let Some((made, c)) = closures.get(x.as_str()) {
                let bad = c.captures.iter().find(|(_, n, _)| {
                    self.ty
                        .get(n.as_str())
                        .is_some_and(|t| carries_view(self.g, t))
                        && self
                            .src_at(&srcs, hidden, *made, n)
                            .iter()
                            .any(|src| match src {
                                Src::Local(_) => true,
                                src => self.unlent(src).is_some(),
                            })
                });
                if let Some((_, n, sp)) = bad {
                    self.errs406
                        .borrow_mut()
                        .push((*sp, yan_diag::message("E406", &[("n", n)])));
                    continue;
                }
            }
            let got = self.src_at(&srcs, hidden, at, x);
            for src in got {
                match src {
                    Src::Local(n) => {
                        self.err414(s.span, "E414.value_borrows_from", &[("root", n)]);
                        break;
                    }
                    src => {
                        if let Some(n) = self.unlent(&src) {
                            self.err414(
                                s.span,
                                "E414.returns_unnamed_source",
                                &[("v", x), ("n", n)],
                            );
                            break;
                        }
                    }
                }
            }
        }
    }

    /// Where the storage that a view of `y` at statement `at` points into lies, if `y` owns
    /// storage: a parameter's, viewed, or a local's, following a pattern binder to the place it
    /// names (`stores`) as seen where the binder is bound. A binding that hides a parameter of
    /// its name is a local.
    fn storage(
        &self,
        y: &'a str,
        at: *const Stmt,
        shadowed: &Hidden<'a>,
        stores: &HashMap<&'a str, Vec<Storage<'a>>>,
    ) -> BTreeSet<Src<'a>> {
        let mut out = BTreeSet::new();
        let mut seen = HashSet::new();
        let mut todo = vec![(y, at)];
        while let Some((n, at)) = todo.pop() {
            if !seen.insert((n, at)) {
                continue;
            }
            if self.is_param(n) && !shadowed.get(&at).is_some_and(|h| h.contains(n)) {
                let ty = self.def.params.iter().find_map(|q| match q {
                    Param::Value { name, ty, .. } if name == n => Some(ty),
                    _ => None,
                });
                if ty.is_some_and(|t| owns_storage(self.g, t)) {
                    out.insert(Src::Viewed(n));
                }
                continue;
            }
            for place in stores.get(n).into_iter().flatten() {
                match *place {
                    Storage::Own => {
                        out.insert(Src::Local(n));
                    }
                    Storage::In(m, bound_at) => todo.push((m, bound_at)),
                    Storage::None => {}
                }
            }
        }
        out
    }

    /// Whether a returned value may borrow parameter `p`: its `from` clause names it, or it is
    /// passed on as itself, never viewed (`passed_on`); a view of its storage is `Viewed`, so a
    /// view of a container of closures borrows it and needs `from`. What a closure parameter's
    /// argument carries is not followed through it (#3299).
    fn lends(&self, p: &str) -> bool {
        self.names_from(p)
            || self.def.params.iter().any(|q| match q {
                Param::Value { name, ty, .. } if name == p => passed_on(self.g, ty, &self.def.ret),
                _ => false,
            })
    }

    /// The parameter a returned value borrows from that the function does not lend.
    fn unlent(&self, src: &Src<'a>) -> Option<&'a str> {
        match *src {
            Src::Param(p) if !self.lends(p) => Some(p),
            Src::Viewed(p) if !self.names_from(p) => Some(p),
            _ => None,
        }
    }

    /// Whether the `from` clause names parameter `p`.
    fn names_from(&self, p: &str) -> bool {
        self.def.from.iter().any(|f| f == p)
    }

    /// Whether `p` names a parameter.
    fn is_param(&self, p: &str) -> bool {
        self.def.params.iter().any(|q| param_name(q) == p)
    }

    /// Whether `p` is a closure or lazy iterator parameter, which is passed on as itself.
    fn is_fn_param(&self, p: &str) -> bool {
        (self.def.params.iter()).any(|q| {
            matches!(q, Param::Value { name, ty, .. } if name == p
                && (matches!(ty, Type::Fn(_)) || yan_core::failing::is_iter(ty)))
        })
    }

    /// What reading `x` at statement `at` borrows: what [`Fx::src_of`] says, and, for a
    /// parameter some binding or assignment of a view also names, the parameter itself where its
    /// own binding is still in sight. The bindings of a name are not told apart, so this keeps
    /// every source a read there may see.
    fn src_at(
        &self,
        srcs: &HashMap<&'a str, BTreeSet<Src<'a>>>,
        hidden: &Hidden<'a>,
        at: *const Stmt,
        x: &str,
    ) -> BTreeSet<Src<'a>> {
        let mut out = self.src_of(srcs, x);
        if srcs.contains_key(x)
            && !hidden.get(&at).is_some_and(|h| h.contains(x))
            && let Some(p) = self.def.params.iter().map(param_name).find(|p| *p == x)
        {
            out.insert(Src::Param(p));
        }
        out
    }

    /// For each statement of body `b`, the parameters whose own binding it cannot see
    /// ([`Self::hidden_params`]). A join point body runs only from its `jump`s, so it starts with
    /// the parameters assigned whole before every one of them: the greatest such sets, from all
    /// parameters at each join point a `jump` reaches, narrowed until they hold. If they do not
    /// settle within `JP_ROUNDS` rounds, join point bodies start with none, which keeps every
    /// source.
    fn out_of_sight(&self, b: &'a Block) -> Sight<'a> {
        const JP_ROUNDS: usize = 16;
        let none = HashSet::new();
        let params: HashSet<&'a str> = self.def.params.iter().map(param_name).collect();
        let mut entry: Hidden<'a> = (self.jump_to.values())
            .map(|&jp| (jp as *const Stmt, params.clone()))
            .collect();
        for _ in 0..JP_ROUNDS {
            let mut out = Sight::default();
            let mut at_jump = HashMap::new();
            self.hidden_params(b, &none, &none, (&entry, &mut at_jump), &mut out);
            let mut next: Hidden<'a> = HashMap::new();
            for (j, killed) in at_jump {
                let Some(&jp) = self.jump_to.get(&j) else {
                    continue;
                };
                (next.entry(jp as *const Stmt))
                    .and_modify(|e| e.retain(|p| killed.contains(p)))
                    .or_insert_with(|| killed);
            }
            if next == entry {
                return out;
            }
            entry = next;
        }
        let mut out = Sight::default();
        let never = HashMap::new();
        self.hidden_params(b, &none, &none, (&never, &mut HashMap::new()), &mut out);
        out
    }

    /// For each statement of `b`, the parameters whose own binding it cannot see: `shadow`, the
    /// names bound around it, and `killed`, the parameters assigned whole by an earlier statement
    /// of its block or an enclosing one. A join point body may run from a `jump` anywhere its
    /// name is in scope, so only the names bound around it carry into it, with the parameters
    /// `jps.0` says are assigned whole on entry. `jps.1` gets `killed` at each `jump`.
    fn hidden_params(
        &self,
        b: &'a Block,
        shadow: &HashSet<&'a str>,
        killed: &HashSet<&'a str>,
        jps: (&Hidden<'a>, &mut Hidden<'a>),
        out: &mut Sight<'a>,
    ) {
        let (entry, at_jump) = jps;
        let params: HashSet<&'a str> = self.def.params.iter().map(param_name).collect();
        let mut shadow = shadow.clone();
        let mut killed = killed.clone();
        for s in &b.stmts {
            (out.hidden).insert(s as *const Stmt, shadow.union(&killed).copied().collect());
            out.shadowed.insert(s as *const Stmt, shadow.clone());
            let with = |names: &[&'a str]| -> HashSet<&'a str> {
                let mut h = shadow.clone();
                h.extend(names.iter().filter(|n| params.contains(*n)));
                h
            };
            match &s.kind {
                StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
                    self.hidden_params(then, &shadow, &killed, (entry, &mut *at_jump), out);
                    if let Some(e) = els {
                        self.hidden_params(e, &shadow, &killed, (entry, &mut *at_jump), out);
                    }
                }
                StmtKind::Match { arms, .. } => {
                    for (p, b) in arms {
                        self.hidden_params(
                            b,
                            &with(&self.pat_names(p, Site::Test)),
                            &killed,
                            (entry, &mut *at_jump),
                            out,
                        );
                    }
                }
                StmtKind::Loop { body, .. }
                | StmtKind::Deadline { body, .. }
                | StmtKind::Unsafe(body) => {
                    self.hidden_params(body, &shadow, &killed, (entry, &mut *at_jump), out)
                }
                StmtKind::ComptimeFor { name, body, .. } | StmtKind::With { name, body, .. } => {
                    self.hidden_params(
                        body,
                        &with(&[name.as_str()]),
                        &killed,
                        (entry, &mut *at_jump),
                        out,
                    );
                }
                StmtKind::Jp {
                    params: ps, body, ..
                } => {
                    let names: Vec<&'a str> = ps.iter().map(param_name).collect();
                    let on_entry = entry.get(&(s as *const Stmt)).cloned().unwrap_or_default();
                    self.hidden_params(body, &with(&names), &on_entry, (entry, &mut *at_jump), out);
                }
                StmtKind::Par { blocks, .. } => {
                    for b in blocks {
                        self.hidden_params(b, &shadow, &killed, (entry, &mut *at_jump), out);
                    }
                }
                StmtKind::Jump { .. } => {
                    at_jump.insert(s as *const Stmt, killed.clone());
                }
                StmtKind::Assign { place, .. }
                    if place.projs.is_empty()
                        && params.contains(place.root.as_str())
                        && !shadow.contains(place.root.as_str()) =>
                {
                    killed.insert(place.root.as_str());
                }
                _ => {}
            }
            shadow.extend(self.top_binds(s).into_iter().filter(|n| params.contains(n)));
        }
    }

    /// What viewing or copying the variable `x` borrows: what a view variable's bindings
    /// borrow, a parameter itself, or a local that ends with the function.
    fn src_of(&self, srcs: &HashMap<&'a str, BTreeSet<Src<'a>>>, x: &str) -> BTreeSet<Src<'a>> {
        if let Some(s) = srcs.get(x) {
            return s.clone();
        }
        let param = self.def.params.iter().find_map(|p| match p {
            Param::Value { name, .. } | Param::Cap { name, .. } if name == x => Some(name),
            _ => None,
        });
        let one = match param {
            Some(p) => Src::Param(p),
            None => match self.ty.get_key_value(x) {
                Some((n, _)) => Src::Local(n),
                // Bound by a pattern, a join point or a `with`: not followed here.
                None => Src::Unknown,
            },
        };
        BTreeSet::from([one])
    }
}

#[cfg(test)]
mod tests {
    /// The functions the borrow probes call, as `formal/drt.py` declares them.
    const FNS: &str = "fn whole(let t: Str) -> StrView from t {
    let v: StrView = std.text.view(let t)
    ret v
}

fn pick(let s: StrView, let u: StrView, let b: bool) -> StrView from s, u {
    if b { ret s }
    ret u
}

fn show(cap io: Io, let v: StrView) -> Unit {
    let o: Str = std.text.of_view(let v)
    std.io.print(cap io, let o)
    ret ()
}

fn put(let v: StrView, inout t: Str) -> Unit {
    t = std.text.of_view(let v)
    ret ()
}

fn eat(sink t: Str) -> Unit {
    ret ()
}
";

    /// The codes of 4.5's checks for `src`, with their lines.
    fn codes(src: &str) -> Vec<(String, u32)> {
        let src = format!("module t\n\n{src}");
        let (m, d) = yan_core::parse("t.yir", &src);
        assert!(
            d.is_empty(),
            "{:?}",
            d.iter().map(|d| d.render_line(None)).collect::<Vec<_>>()
        );
        super::super::check("t.yir", &src, &m.expect("parses"))
            .into_iter()
            .filter(|d| ["E402", "E406", "E414"].contains(&d.code.as_str()))
            .map(|d| (d.code, d.span.line))
            .collect()
    }

    fn main(body: &str) -> Vec<(String, u32)> {
        let body: String = body.lines().map(|l| format!("    {l}\n")).collect();
        codes(&format!(
            "{FNS}\nfn main(cap io: Io) -> Unit {{\n{body}    ret ()\n}}\n"
        ))
    }

    fn e402(body: &str) -> bool {
        let got = main(body);
        assert!(got.iter().all(|(c, _)| c == "E402"), "{got:?}");
        !got.is_empty()
    }

    #[test]
    fn a_source_is_kept_until_the_last_read_of_its_views() {
        // The #3044 reproducer, and its `std.text.view` form.
        assert!(e402(
            "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\nt = \"bye\"\nshow(cap io, let v)"
        ));
        assert!(e402(
            "var t: Str = \"hello\"\nlet v: StrView = std.text.view(let t)\nt = \"bye\"\nshow(cap io, let v)"
        ));
        // A copy of the view, and a view made from it through `from`.
        assert!(e402(
            "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\nlet w: StrView = v\nt = \"bye\"\nshow(cap io, let w)"
        ));
        assert!(e402(
            "var t: Str = \"hello\"\nlet s: Str = \"x\"\nlet v: StrView = whole(let t)\nlet k: StrView = whole(let s)\nlet u: StrView = pick(let v, let k, let true)\nt = \"bye\"\nshow(cap io, let u)"
        ));
        // `inout` and `sink` while the view is in use.
        assert!(e402(
            "var t: Str = \"hello\"\nlet v: StrView = std.text.view(let t)\nput(let v, inout t)\nstd.io.print(cap io, let t)"
        ));
        assert!(e402(
            "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\neat(sink t)\nshow(cap io, let v)"
        ));
        // After the last use, a write is allowed.
        assert!(!e402(
            "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\nshow(cap io, let v)\nt = \"bye\"\nstd.io.print(cap io, let t)"
        ));
        assert!(!e402(
            "var t: Str = \"hello\"\nvar s: Str = \"x\"\nlet v: StrView = whole(let t)\nlet k: StrView = whole(let s)\nlet u: StrView = pick(let v, let k, let false)\nshow(cap io, let u)\nt = \"bye\"\ns = \"y\"\nstd.io.print(cap io, let t)"
        ));
        // The assignment that reads the view last binds after the read.
        assert!(!e402(
            "var t: Str = \"hello\"\nlet v: StrView = std.text.view(let t)\nt = std.text.of_view(let v)\nstd.io.print(cap io, let t)"
        ));
    }

    #[test]
    fn branches_loops_and_join_points_follow_the_model() {
        let branch =
            "var t: Str = \"hello\"\nlet v: StrView = std.text.view(let t)\nlet c: bool = true\n";
        assert!(!e402(&format!(
            "{branch}if c {{\n    show(cap io, let v)\n    t = \"x\"\n}} else {{\n    t = \"y\"\n}}\nstd.io.print(cap io, let t)"
        )));
        assert!(e402(&format!(
            "{branch}if c {{\n    t = \"x\"\n}} else {{\n    t = \"y\"\n}}\nshow(cap io, let v)"
        )));
        let head = "var t: Str = \"a\"\nvar i: i64 = 0\nloop 'l {\n    let c: bool = ge_i64(let i, let 2)\n    if c { break 'l }\n";
        let tail = "    i = add_checked_i64(let i, let 1)\n}";
        assert!(!e402(&format!(
            "{head}    let v: StrView = std.text.view(let t)\n    show(cap io, let v)\n    t = \"b\"\n{tail}"
        )));
        assert!(!e402(&format!(
            "{head}    let d: bool = true\n    if d {{\n        let v: StrView = std.text.view(let t)\n        show(cap io, let v)\n        t = \"b\"\n    }}\n{tail}"
        )));
        // A view made before the loop and read in it, or read before it is made again.
        assert!(e402(&format!(
            "var t: Str = \"a\"\nlet v: StrView = std.text.view(let t)\nvar i: i64 = 0\nloop 'l {{\n    let c: bool = ge_i64(let i, let 2)\n    if c {{ break 'l }}\n    show(cap io, let v)\n    t = \"b\"\n{tail}"
        )));
        // A `let` in the loop body ends with the iteration, so the next one reads the outer `v`.
        assert!(!e402(&format!(
            "var t: Str = \"a\"\nlet s: Str = \"z\"\nlet v: StrView = std.text.view(let s)\nvar i: i64 = 0\nloop 'l {{\n    let c: bool = ge_i64(let i, let 2)\n    if c {{ break 'l }}\n    show(cap io, let v)\n    let v: StrView = std.text.view(let t)\n    t = \"b\"\n{tail}"
        )));
        assert!(e402(
            "var t: Str = \"a\"\nlet v: StrView = std.text.view(let t)\njp k(let r: i64) {\n    t = \"b\"\n}\nlet c: bool = true\nif c { jump k(1) } else { jump k(2) }\nshow(cap io, let v)"
        ));
    }

    #[test]
    fn a_branch_join_point_reads_its_views_at_each_jump() {
        // #3075: the join point reads `v` at the jump, after the write in the same branch.
        let head = "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\nlet c: bool = true\n";
        let jp = "    jp k(let r: i64) {\n        show(cap io, let v)\n        ret ()\n    }\n";
        assert!(e402(&format!(
            "{head}if c {{\n{jp}    t = \"bye\"\n    jump k(1)\n}}\n"
        )));
        assert!(e402(&format!(
            "{head}if c {{\n    ret ()\n}} else {{\n{jp}    t = \"bye\"\n    jump k(1)\n}}\n"
        )));
        assert!(e402(&format!(
            "{head}let d: i64 = 0\nmatch d {{\n    0 => {{\n{jp}        t = \"bye\"\n        jump k(1)\n    }}\n    _ => {{\n        ret ()\n    }}\n}}\n"
        )));
        // After the branch, nothing reads `v`: the write there is fine.
        assert!(!e402(&format!(
            "{head}if c {{\n{jp}    jump k(1)\n}}\nt = \"bye\"\nstd.io.print(cap io, let t)\n"
        )));
    }

    #[test]
    fn a_copy_left_in_an_enclosing_block_keeps_the_source() {
        // #3132: the copy `d = v`, made in a branch, is read after the branch.
        let head = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nvar d: StrView = w\nlet c: bool = true\n";
        let tail = "y = \"bye\"\nshow(cap io, let d)";
        assert!(e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    d = v\n}}\n{tail}"
        )));
        // A view of the enclosing block copied in a branch, a loop body or a `match` arm.
        assert!(e402(&format!(
            "{head}let v: StrView = std.text.view(let y)\nif c {{\n    d = v\n}}\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}var i: i64 = 0\nloop 'l {{\n    let e: bool = ge_i64(let i, let 1)\n    if e {{ break 'l }}\n    let v: StrView = std.text.view(let y)\n    d = v\n    i = add_checked_i64(let i, let 1)\n}}\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}let v: StrView = std.text.view(let y)\nmatch v {{\n    k => {{\n        d = k\n    }}\n}}\n{tail}"
        )));
        // A copy of a copy, made in a nested branch, and a write within the branch.
        assert!(e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    if c {{\n        let u: StrView = v\n        d = u\n    }}\n}}\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    d = v\n    y = \"x\"\n}}\nshow(cap io, let d)"
        )));
        // After the copy's last read the source may change, and a branch that does not copy
        // may change it.
        assert!(!e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    d = v\n}}\nshow(cap io, let d)\ny = \"bye\"\nstd.io.print(cap io, let y)"
        )));
        assert!(!e402(&format!(
            "{head}let v: StrView = std.text.view(let y)\nif c {{\n    d = v\n}} else {{\n    y = \"bye\"\n}}\nshow(cap io, let d)"
        )));
        // A copy into a name the branch binds ends with the branch.
        assert!(!e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    let u: StrView = v\n    show(cap io, let u)\n}}\n{tail}"
        )));
    }

    #[test]
    fn escapes_follow_scopes_loop_iterations_and_par() {
        let head = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nvar d: StrView = w\nlet c: bool = true\n";
        let tail = "y = \"bye\"\nshow(cap io, let d)";
        // A binder of the same name in a nested block, run or not, does not hide the outer copy.
        assert!(e402(&format!(
            "{head}if c {{\n    let v: StrView = std.text.view(let y)\n    d = v\n    match w {{\n        d => {{\n            show(cap io, let d)\n        }}\n    }}\n}}\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}let v: StrView = std.text.view(let y)\nif c {{\n    d = v\n    let f: bool = false\n    if f {{\n        let d: StrView = w\n    }}\n}}\n{tail}"
        )));
        // A copy made before the view in the body copies the previous iteration's view.
        assert!(e402(&format!(
            "{head}var a: StrView = w\nvar i: i64 = 0\nloop 'l {{\n    let e: bool = ge_i64(let i, let 2)\n    if e {{ break 'l }}\n    d = a\n    let v: StrView = std.text.view(let y)\n    a = v\n    i = add_checked_i64(let i, let 1)\n}}\n{tail}"
        )));
        // A `par` exports its branches' bindings, unless a branch jumps out of it.
        assert!(e402(
            "var y: Str = \"hello\"\npar {\n    { let v: StrView = std.text.view(let y) }\n}\ny = \"bye\"\nshow(cap io, let v)"
        ));
        assert!(!e402(
            "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\njp k() {\n    ret ()\n}\npar {\n    { let v: StrView = std.text.view(let y)\n      jump k() }\n}\ny = \"bye\"\nlet v: StrView = w\nshow(cap io, let v)"
        ));
        // A name bound in a block is its own: an arm binder or an inner `let` that shadows a
        // carried view carries nothing of it.
        let shadow = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nlet v: StrView = std.text.view(let y)\nvar e: StrView = w\nlet c: bool = true\n";
        assert!(!e402(&format!(
            "{shadow}match w {{\n    v => {{ e = v }}\n}}\ny = \"bye\"\nshow(cap io, let e)"
        )));
        assert!(!e402(&format!(
            "{shadow}if c {{\n    let v: StrView = w\n    e = v\n}}\ny = \"bye\"\nshow(cap io, let e)"
        )));
        assert!(e402(&format!(
            "{shadow}if c {{\n    e = v\n    let v: StrView = w\n}}\ny = \"bye\"\nshow(cap io, let e)"
        )));
        // What a `par` exports is bound in the block around it, not past that block.
        assert!(!e402(&format!(
            "{head}if c {{\n    par {{\n        {{ let d: StrView = std.text.view(let y) }}\n    }}\n}}\n{tail}"
        )));
    }

    #[test]
    fn a_loan_a_loop_leaves_is_live_from_the_body_start() {
        // #3143: the copy `d = a` at the top of the body reads the view the previous iteration
        // left in `a`, so the write before `show(d)` is E402; #3140: the copy `d = v` is read
        // by the next iteration after the write.
        let head = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nvar a: StrView = w\nvar d: StrView = w\nvar i: i64 = 0\nloop 'l {\n    let c: bool = ge_i64(let i, let 2)\n    if c { break 'l }\n";
        let tail = "    i = add_checked_i64(let i, let 1)\n}";
        assert!(e402(&format!(
            "{head}    d = a\n    y = \"bye\"\n    show(cap io, let d)\n    a = whole(let y)\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}    y = \"bye\"\n    show(cap io, let d)\n    let v: StrView = std.text.view(let y)\n    d = v\n{tail}"
        )));
        // Made in a branch of the body, or in a nested loop.
        assert!(e402(&format!(
            "{head}    d = a\n    y = \"bye\"\n    show(cap io, let d)\n    if c {{\n        a = whole(let y)\n    }}\n{tail}"
        )));
        assert!(e402(&format!(
            "{head}    d = a\n    y = \"bye\"\n    show(cap io, let d)\n    loop 'm {{\n        a = whole(let y)\n        break 'm\n    }}\n{tail}"
        )));
        // A view the body binds ends with the iteration, and one left unread may be dropped.
        assert!(!e402(&format!(
            "{head}    y = \"bye\"\n    let v: StrView = std.text.view(let y)\n    show(cap io, let v)\n{tail}"
        )));
        assert!(!e402(&format!(
            "{head}    show(cap io, let d)\n    d = whole(let y)\n{tail}\ny = \"bye\"\nstd.io.print(cap io, let y)"
        )));
    }

    #[test]
    fn a_jump_lends_its_arguments_borrows_to_the_join_points_parameters() {
        // #3144: `d = p` in the join point copies the view `jump k(v)` passes.
        let head = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nvar d: StrView = w\nlet c: bool = ge_i64(let 0, let 1)\n";
        let tail = "y = \"bye\"\nshow(cap io, let d)";
        assert!(e402(&format!(
            "{head}jp k(let p: StrView) {{ d = p }}\nif c {{ let v: StrView = std.text.view(let y)\n       jump k(v) }} else {{ jump k(w) }}\n{tail}"
        )));
        // A view of the enclosing block, through a copy in the body, and a second parameter.
        assert!(e402(&format!(
            "{head}let v: StrView = std.text.view(let y)\njp k(let n: i64, let p: StrView) {{\n    let q: StrView = p\n    d = q\n}}\nif c {{ jump k(1, v) }} else {{ jump k(2, w) }}\n{tail}"
        )));
        // A join point that jumps to itself, which `yan check` accepts, carries through each pass.
        assert!(e402(&format!(
            "{head}var e: StrView = w\njp k(let p: StrView, let q: StrView) {{\n    d = q\n    if c {{ jump k(w, p) }}\n}}\nlet v: StrView = std.text.view(let y)\njump k(v, e)\n{tail}"
        )));
        // A parameter the body only reads, and an argument that is no view of `y`.
        assert!(!e402(&format!(
            "{head}jp k(let p: StrView) {{ show(cap io, let p) }}\nif c {{ let v: StrView = std.text.view(let y)\n       jump k(v) }} else {{ jump k(w) }}\n{tail}"
        )));
        assert!(!e402(&format!(
            "{head}jp k(let p: StrView) {{ d = p }}\nif c {{ jump k(w) }} else {{ jump k(w) }}\n{tail}"
        )));
    }

    #[test]
    fn a_view_assigned_from_a_call_borrows_its_from_arguments() {
        // #3136: `d = whole(let y)` makes a view of `y`, as `let` does.
        let head = "var y: Str = \"hello\"\nlet z: Str = \"zz\"\nlet w: StrView = std.text.view(let z)\nvar d: StrView = w\n";
        assert!(e402(&format!(
            "{head}d = whole(let y)\ny = \"bye\"\nshow(cap io, let d)"
        )));
        assert!(e402(&format!(
            "{head}d = std.text.view(let y)\ny = \"bye\"\nshow(cap io, let d)"
        )));
        assert!(e402(&format!(
            "{head}d = whole(let y)\neat(sink y)\nshow(cap io, let d)"
        )));
        assert!(!e402(&format!(
            "{head}d = whole(let y)\nshow(cap io, let d)\ny = \"bye\"\nstd.io.print(cap io, let y)"
        )));
        // Assigned in a branch, it is read after the branch.
        assert!(e402(&format!(
            "{head}let c: bool = true\nif c {{\n    d = whole(let y)\n}}\ny = \"bye\"\nshow(cap io, let d)"
        )));
    }

    #[test]
    fn a_break_is_reported_where_the_source_changes() {
        let got = main(
            "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\nt = \"bye\"\nshow(cap io, let v)",
        );
        // `module t`, a blank line, `FNS`, a blank line, `fn main`, then the third statement.
        let line = 2 + FNS.lines().count() as u32 + 5;
        assert_eq!(got, [("E402".to_owned(), line)]);
    }

    #[test]
    fn tuple_holders_keep_a_loan_through_projection_and_destructuring() {
        for extract in [
            "let w: StrView = pair._0",
            "let (w, _): Tuple(StrView, i64) = pair",
        ] {
            let pre = "var t: Str = \"hello\"\nlet v: StrView = whole(let t)\n\
                let pair: Tuple(StrView, i64) = (v, 1)";
            assert!(e402(&format!(
                "{pre}\n{extract}\nt = \"bye\"\nshow(cap io, let w)"
            )));
            assert!(!e402(&format!(
                "{pre}\n{extract}\nshow(cap io, let w)\nt = \"bye\""
            )));
        }
    }

    #[test]
    fn record_holders_keep_a_loan_through_destructuring() {
        for extract in [
            "let w: StrView = h.v",
            "let Holder { v: w, n: _ }: Holder = h",
        ] {
            let pre = "var t: Str = \"hello\"\n    let v: StrView = whole(let t)\n    \
                let h: Holder = Holder { v: v, n: 1 }";
            let run = |tail: &str| {
                codes(&format!(
                    "record Holder {{ v: StrView, n: i64 }}\n{FNS}\nfn main(cap io: Io) -> Unit {{\n    \
                     {pre}\n    {extract}\n{tail}    ret ()\n}}\n"
                ))
            };
            let got = run("    t = \"bye\"\n    show(cap io, let w)\n");
            assert_eq!(
                got.iter().map(|(c, _)| c.as_str()).collect::<Vec<_>>(),
                ["E402"],
                "{extract}"
            );
            assert!(
                run("    show(cap io, let w)\n    t = \"bye\"\n").is_empty(),
                "{extract}"
            );
        }
    }

    #[test]
    fn an_aggregate_return_checks_the_origin_of_its_views() {
        let src = "fn f(let a: Str, let b: Str) -> Tuple(StrView, i64) from a {\n\
             let v: StrView = std.text.view(let SOURCE)\n\
             let pair: Tuple(StrView, i64) = (v, 1)\n\
             ret pair\n}\n";
        assert!(codes(&src.replace("SOURCE", "a")).is_empty());
        assert_eq!(codes(&src.replace("SOURCE", "b")).len(), 1);
        let local = src
            .replace("let v:", "let local: Str = \"x\"\n let v:")
            .replace("SOURCE", "local");
        assert_eq!(codes(&local).len(), 1);
    }

    #[test]
    fn returning_a_selected_field_uses_its_own_origin() {
        let src = "fn f(let a: StrView, let b: StrView) -> StrView from a {\n\
            let pair: Tuple(StrView, StrView) = (a, b)\n\
            let v: StrView = pair._0\n ret v\n}\n";
        assert!(codes(src).is_empty());
        assert_eq!(codes(&src.replace("pair._0", "pair._1")).len(), 1);
        assert!(
            codes("fn f(let p: Tuple(StrView, i64)) -> Tuple(StrView, i64) from p {\n ret p\n}\n")
                .is_empty()
        );
    }

    #[test]
    fn destructuring_a_record_field_uses_that_fields_origin() {
        let src = "record Pair { first: StrView, second: StrView }\n\
            fn f(let a: StrView, let b: StrView) -> StrView from a {\n\
            let h: Pair = Pair { first: a, second: b }\n\
            EXTRACT\n ret w\n}\n";
        for (extract, errors) in [
            ("let w: StrView = h.first", 0),
            ("let Pair { first: w, second: _ }: Pair = h", 0),
            ("let w: StrView = h.second", 1),
            ("let Pair { first: _, second: w }: Pair = h", 1),
        ] {
            assert_eq!(
                codes(&src.replace("EXTRACT", extract)).len(),
                errors,
                "{extract}"
            );
        }
        // A value whose constructor is not known keeps the origins of the whole value.
        let opaque = "record Pair { first: StrView, second: StrView }\n\
            fn f(let h: Pair, let a: StrView) -> StrView from a {\n\
            let Pair { first: w, second: _ }: Pair = h\n ret w\n}\n";
        assert_eq!(codes(opaque).len(), 1);
    }

    #[test]
    fn a_join_point_sees_the_assignments_before_every_jump_to_it() {
        let e414 = |src: &str| -> usize {
            let got = codes(src);
            assert!(got.iter().all(|(c, _)| c == "E414"), "{got:?}");
            got.len()
        };
        let head = "fn f(inout a: StrView, let b: StrView, let c: bool) -> StrView from b {\n";
        // Every jump follows `a = b`, so in the body `a` views `b` only.
        assert_eq!(
            e414(&format!(
                "{head}    a = b\n    jp k() {{\n        ret a\n    }}\n    jump k()\n}}\n"
            )),
            0
        );
        assert_eq!(
            e414(&format!(
                "{head}    jp k() {{\n        ret a\n    }}\n    a = b\n    jump k()\n}}\n"
            )),
            0
        );
        // A jump before the assignment reaches the body with `a` as given.
        assert_eq!(
            e414(&format!(
                "{head}    jp k() {{\n        ret a\n    }}\n    if c {{\n        jump k()\n    }}\n    \
                 a = b\n    jump k()\n}}\n"
            )),
            1
        );
        // A jump back from the body keeps what held on entry.
        assert_eq!(
            e414(&format!(
                "{head}    a = b\n    jp k() {{\n        if c {{\n            jump k()\n        }}\n        \
                 ret a\n    }}\n    jump k()\n}}\n"
            )),
            0
        );
    }

    #[test]
    fn a_closure_returned_from_a_view_borrows_and_needs_from() {
        // #3253: a closure that captures a view parameter is returned only `from` it, and the
        // caller's `from` argument stays borrowed while it is live (E402). Named before it is
        // returned, it is a returned value that holds the closure: E414 at the return (R1416).
        let adder = |from: &str| {
            format!(
                "fn adder(let s: View[i64]) -> Fn(let i64) -> i64{from} {{
    let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {{
        let a: i64 = s[i]
        ret a
    }}
    ret f
}}
"
            )
        };
        let main = |tail: &str| {
            format!(
                "fn main() -> i64 {{
    var xs: List[i64] = std.list.new[i64]()
    std.list.append[i64](inout xs, sink 1)
    std.list.append[i64](inout xs, sink 2)
    let v: View[i64] = std.list.view[i64](let xs)
    let f: Fn(let i64) -> i64 = adder(let v)
{tail}}}
"
            )
        };
        let late = "    std.list.append[i64](inout xs, sink 3)
    let r: i64 = f(let 1)
    ret r
";
        let done = "    let r: i64 = f(let 1)
    std.list.append[i64](inout xs, sink 3)
    ret r
";
        assert_eq!(codes(&adder("")), [("E414".to_owned(), 8)]);
        assert_eq!(
            codes(&format!("{}\n{}", adder(" from s"), main(late))),
            [("E402".to_owned(), 17)]
        );
        let ok = format!("{}\n{}", adder(" from s"), main(done));
        assert!(codes(&ok).is_empty(), "{:?}", codes(&ok));
        // A closure parameter, `let` or `sink`, is passed on as itself: returning it or a
        // closure that captures it needs no `from` (#3299).
        let pass = "fn keep(let f: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {
    ret f
}

fn take(sink f: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {
    ret f
}

fn compose(let f: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {
    let g: Fn(let i64) -> i64 = fn [let f](let i: i64) -> i64 {
        let t: i64 = f(let i)
        ret t
    }
    ret g
}
";
        assert!(codes(pass).is_empty(), "{:?}", codes(pass));
        // A list of closures is storage: a view of it borrows it, and returning that view needs
        // `from` naming the list.
        let list = "fn main() -> i64 {
    var xs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    std.list.clear[Fn(let i64) -> i64](inout xs)
    let n: i64 = std.view.len[Fn(let i64) -> i64](let v)
    ret n
}

fn pick(let xs: List[Fn(let i64) -> i64], let ys: List[Fn(let i64) -> i64]) -> View[Fn(let i64) -> i64] from ys {
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let xs)
    ret v
}
";
        assert_eq!(
            codes(list),
            [("E402".to_owned(), 6), ("E414".to_owned(), 13)]
        );
        let owned = "fn pass(sink fs: List[Fn(let i64) -> i64]) -> List[Fn(let i64) -> i64] {
    ret fs
}
";
        assert!(codes(owned).is_empty(), "{:?}", codes(owned));
        // A view of a parameter that holds none still borrows it: a returned closure that
        // captures that view, directly or through another closure, needs `from` (E414 at the
        // return, R1416).
        let viewed = |from: &str| {
            format!(
                "fn adder(let xs: List[i64]) -> Fn(let i64) -> i64{from} {{
    let v: View[i64] = std.list.view[i64](let xs)
    let g: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {{
        let a: i64 = v[i]
        ret a
    }}
    let f: Fn(let i64) -> i64 = fn [let g](let i: i64) -> i64 {{
        let a: i64 = g(let i)
        ret a
    }}
    ret f
}}
"
            )
        };
        assert_eq!(codes(&viewed("")), [("E414".to_owned(), 13)]);
        let fine = viewed(" from xs");
        assert!(codes(&fine).is_empty(), "{:?}", codes(&fine));
        // An owned member of an aggregate that also holds a view is not a borrow of storage:
        // taking it back out and returning it needs no `from` naming it.
        // Each binder of a pattern holds only its own field's sources: taking the owned list
        // back out, by `match` or by `let`, and returning it needs no `from` naming the view.
        let pair = "fn pass(sink fs: List[Fn(let i64) -> i64], let s: StrView) -> List[Fn(let i64) -> i64] {
    let pair: Tuple(List[Fn(let i64) -> i64], StrView) = (fs, s)
    match pair {
        (out, t) => {
            ret out
        }
    }
}

fn take(sink fs: List[Fn(let i64) -> i64], let s: StrView) -> List[Fn(let i64) -> i64] {
    let pair: Tuple(List[Fn(let i64) -> i64], StrView) = (fs, s)
    let (out, t): Tuple(List[Fn(let i64) -> i64], StrView) = pair
    ret out
}
";
        assert!(codes(pair).is_empty(), "{:?}", codes(pair));
        // The view beside it is still followed to its own source when it is the one returned.
        let other = "fn pass(sink fs: List[Fn(let i64) -> i64], let s: StrView, let u: StrView) -> StrView from u {
    let pair: Tuple(List[Fn(let i64) -> i64], StrView) = (fs, s)
    match pair {
        (out, t) => {
            ret t
        }
    }
}
";
        assert_eq!(codes(other), [("E414".to_owned(), 7)]);
        // A call's result views the owned storage its `from` arguments hold, however it is
        // bound and whatever views they hold beside it: a returned closure that captures it
        // needs `from` naming that storage's parameter (E414 at the return).
        let destructured = "fn borrow(let xs: List[i64]) -> Tuple(View[i64], i64) from xs {
    let a: View[i64] = std.list.view[i64](let xs)
    let pair: Tuple(View[i64], i64) = (a, 0)
    ret pair
}

fn adder(let xs: List[i64]) -> Fn(let i64) -> i64 {
    let (w, _): Tuple(View[i64], i64) = borrow(let xs)
    let v: View[i64] = w
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let a: i64 = v[i]
        ret a
    }
    ret f
}
";
        assert_eq!(codes(destructured), [("E414".to_owned(), 16)]);
        let mixed = "fn first(let p: Tuple(List[Fn(let i64) -> i64], StrView)) -> View[Fn(let i64) -> i64] from p {
    let fs: List[Fn(let i64) -> i64] = p._0
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
    ret v
}

fn escape(sink fs: List[Fn(let i64) -> i64], let s: StrView) -> Fn(let i64) -> i64 from s {
    let pair: Tuple(List[Fn(let i64) -> i64], StrView) = (fs, s)
    let v: View[Fn(let i64) -> i64] = first(let pair)
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let n: i64 = std.view.len[Fn(let i64) -> i64](let v)
        ret n
    }
    ret f
}
";
        // `first` views its own copy of the field, a local (E414, as for a `List[i64]`).
        assert_eq!(
            codes(mixed),
            [("E414".to_owned(), 6), ("E414".to_owned(), 16)]
        );
        // A local list of closures has storage of its own beside what its closures carry: a
        // view of it borrows that local (E414), and so does a returned closure that captures
        // the view (E414 at the return).
        let local = "fn bad(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    let fs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
    ret v
}

fn worse(let s: StrView) -> Fn(let i64) -> i64 from s {
    let fs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let n: i64 = std.view.len[Fn(let i64) -> i64](let v)
        ret n
    }
    ret f
}
";
        assert_eq!(
            codes(local),
            [("E414".to_owned(), 6), ("E414".to_owned(), 16)]
        );
        // A local that hides a parameter of its name owns its own storage (E414).
        let hides = "fn bad(let fs: List[Fn(let i64) -> i64], let s: StrView) -> View[Fn(let i64) -> i64] from s {
    let fs: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
    ret v
}
";
        assert_eq!(codes(hides), [("E414".to_owned(), 6)]);
        // A match binder names part of the scrutinee: a view of it borrows the local that holds
        // that part (E414), or the parameter, which `from` may name.
        let part = "fn bad(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let pair: Tuple(List[Fn(let i64) -> i64], i64) = (fresh, 0)
    match pair {
        (fs, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}

fn first(let p: Tuple(List[Fn(let i64) -> i64], i64)) -> View[Fn(let i64) -> i64] from p {
    match p {
        (fs, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}
";
        assert_eq!(codes(part), [("E414".to_owned(), 9)]);
        // A slice pattern's element binder names part of the scrutinee too (E414); a binder that
        // takes the name of the parameter it is bound over still views that parameter.
        let slice = "fn bad(let s: View[Fn(let i64) -> i64]) -> View[Fn(let i64) -> i64] from s {
    let outer: List[List[Fn(let i64) -> i64]] = std.list.new[List[Fn(let i64) -> i64]]()
    match outer {
        [fs, ..] => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
        _ => {
            ret s
        }
    }
}

fn same(let p: Tuple(List[Fn(let i64) -> i64], i64)) -> View[Fn(let i64) -> i64] from p {
    match p {
        (p, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let p)
            ret v
        }
    }
}
";
        assert_eq!(codes(slice), [("E414".to_owned(), 8)]);
        // A binder's type comes from the declaration at the type's whole path, and a scrutinee's
        // from the binding in sight at the `match`, not a sibling arm's binder of its name.
        let scoped = "record a.R { fs: i64 }
record b.R { fs: List[Fn(let i64) -> i64] }

fn qualified(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let r: b.R = b.R { fs: fresh }
    match r {
        b.R { fs: fs } => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}

fn arm(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let pair: Tuple(List[Fn(let i64) -> i64], i64) = (fresh, 0)
    let other: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    match other {
        pair => {}
    }
    match pair {
        (fs, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}
";
        assert_eq!(
            codes(scoped),
            [("E414".to_owned(), 12), ("E414".to_owned(), 27)]
        );
        // What an `unsafe` block binds stays in sight after it, as the checker scopes it.
        let after_unsafe = "fn bad(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    unsafe {
        let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
        let pair: Tuple(List[Fn(let i64) -> i64], i64) = (fresh, 0)
    }
    match pair {
        (fs, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}
";
        assert_eq!(codes(after_unsafe), [("E414".to_owned(), 11)]);
        // A list of closures moved into the result beside a view is passed on, not borrowed.
        let moved = "fn pass(sink fs: List[Fn(let i64) -> i64], let s: StrView) -> Tuple(List[Fn(let i64) -> i64], StrView) from s {
    let t: Tuple(List[Fn(let i64) -> i64], StrView) = (fs, s)
    ret t
}
";
        assert!(codes(moved).is_empty(), "{:?}", codes(moved));
    }

    #[test]
    fn a_declaration_reached_along_many_paths_is_followed_once() {
        // `R40` reaches `R0` along 2^40 paths, none of which holds a view.
        let mut src = String::from("record R0 { n: i64 }\n");
        for i in 1..=40 {
            src.push_str(&format!("record R{i} {{ a: R{p}, b: R{p} }}\n", p = i - 1));
        }
        src.push_str("fn f(let r: R40) -> R40 {\n    ret r\n}\n");
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || tx.send(codes(&src)));
        let got = rx
            .recv_timeout(std::time::Duration::from_secs(60))
            .expect("the check ends");
        assert!(got.is_empty(), "{got:?}");
    }

    #[test]
    fn a_parameter_keeps_its_own_source_where_its_binding_is_in_sight() {
        let e414 = |src: &str| -> usize {
            let got = codes(src);
            assert!(got.iter().all(|(c, _)| c == "E414"), "{got:?}");
            got.len()
        };
        let head = "fn f(inout a: StrView, let b: StrView, let c: bool) -> StrView from b {\n";
        // A copy of `a` made before `a = b` still views what `a` was given.
        assert_eq!(
            e414(&format!(
                "{head}    let r: StrView = a\n    a = b\n    ret r\n}}\n"
            )),
            1
        );
        // After `a = b`, `a` views `b`; an assignment in a branch may not have run.
        assert_eq!(e414(&format!("{head}    a = b\n    ret a\n}}\n")), 0);
        assert_eq!(
            e414(&format!(
                "{head}    if c {{\n        a = b\n    }}\n    ret a\n}}\n"
            )),
            1
        );
        // An arm's binder of the same name is not the parameter outside the arm, and is inside.
        let arm = "fn g(let a: StrView, let b: StrView) -> StrView from b {\n    match b {\n        \
                   a => {\n            RET\n        }\n    }\n    ret a\n}\n";
        assert_eq!(e414(&arm.replace("RET", "let u: StrView = a")), 1);
        // The arm binds anything, so the `ret a` after the match is never reached.
        assert_eq!(e414(&arm.replace("RET", "ret a")), 0);
        assert_eq!(
            e414(
                "fn g(let a: StrView, let b: StrView) -> StrView from b {\n    match b {\n        \
                 a => {\n            ret a\n        }\n    }\n}\n"
            ),
            0
        );
    }

    #[test]
    fn a_name_declared_in_a_nested_body_keeps_its_type_after_it() {
        // The checker keeps what an arm or a branch declares in sight after it, so a later
        // `match` on that name gets its type and the view of its parts is checked.
        let src = "fn bad(let s: StrView) -> View[Fn(let i64) -> i64] from s {
    OPEN
        let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
        let pair: Tuple(List[Fn(let i64) -> i64], i64) = (fresh, 0)
    CLOSE
    match pair {
        (fs, _) => {
            let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
            ret v
        }
    }
}
";
        for (open, close) in [
            ("match 0 {\n        _ => {", "}\n    }"),
            ("if true {", "}"),
            ("if false {\n    } else {", "}"),
            (
                "par {\n        {\n            unsafe {",
                "}\n        }\n    }",
            ),
        ] {
            let got = codes(&src.replace("OPEN", open).replace("CLOSE", close));
            assert!(got.iter().any(|(c, _)| c == "E414"), "{open}: {got:?}");
        }
    }

    #[test]
    fn a_returned_closure_is_checked_where_it_captures() {
        // `f` captures `s` while `s` still views what it was given, so returning it is E414 even
        // though `s` views `t` by the return; a closure made after `s = t` captures `t`.
        let src = "fn f(inout s: View[i64], let t: View[i64]) -> Fn(let i64) -> i64 from t {
    BODY
    ret f
}
";
        let made = "let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {
        let x: i64 = s[i]
        ret x
    }";
        let before = src.replace("BODY", &format!("{made}\n    s = t"));
        assert_eq!(
            codes(&before)
                .iter()
                .map(|(c, _)| c.as_str())
                .collect::<Vec<_>>(),
            ["E414"]
        );
        let after = src.replace("BODY", &format!("s = t\n    {made}"));
        assert!(codes(&after).is_empty(), "{:?}", codes(&after));
    }

    #[test]
    fn a_become_keeps_the_loans_of_the_call_it_ends_with() {
        // `wrap` ends with a call whose result borrows `s`, so its own `from` must name `s`.
        let src = "fn adder(let s: View[i64]) -> Fn(let i64) -> i64 from s {
    let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {
        let x: i64 = s[i]
        ret x
    }
    ret f
}
fn wrap(let s: View[i64]) -> Fn(let i64) -> i64 FROM {
    become adder(let s)
}
";
        let bad = codes(&src.replace(" FROM", ""));
        assert_eq!(bad, [("E414".to_string(), 11)], "{bad:?}");
        let ok = codes(&src.replace("FROM", "from s"));
        assert!(ok.is_empty(), "{ok:?}");
    }

    #[test]
    fn a_become_is_followed_as_a_call_result() {
        // `adder` views the list it is given, so `wrap` lends `xs` too.
        let src = "fn adder(let xs: List[i64]) -> Fn(let i64) -> i64 from xs {
    let v: View[i64] = std.list.view[i64](let xs)
    let f: Fn(let i64) -> i64 = fn [let v](let i: i64) -> i64 {
        let x: i64 = v[i]
        ret x
    }
    ret f
}
fn wrap(let xs: List[i64]) -> Fn(let i64) -> i64 FROM {
    become adder(let xs)
}
";
        let bad = codes(&src.replace(" FROM", ""));
        assert_eq!(bad, [("E414".to_string(), 12)], "{bad:?}");
        let ok = codes(&src.replace("FROM", "from xs"));
        assert!(ok.is_empty(), "{ok:?}");
    }

    #[test]
    fn a_variant_name_in_an_arm_binds_nothing() {
        // `A` in `match tag { A => .. }` tests for the variant, as the checker scopes it, so the
        // inner `match A` reads the local `A`, and the view escapes from that local (#3327).
        let src = "module t

sum Flag { A, B { f: Fn(let i64) -> i64 } }
fn unit(let tag: Flag, let s: View[Fn(let i64) -> i64]) -> View[Fn(let i64) -> i64] from s {
    let fresh: List[Fn(let i64) -> i64] = std.list.new[Fn(let i64) -> i64]()
    let A: Tuple(List[Fn(let i64) -> i64], i64) = (fresh, 0)
    match tag {
        A => {
            match A {
                (fs, _) => {
                    let v: View[Fn(let i64) -> i64] = std.list.view[Fn(let i64) -> i64](let fs)
                    ret v
                }
            }
        }
        B { f: g } => {
            ret s
        }
    }
}
";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let got: Vec<_> = super::super::check("t.yir", src, &m.expect("parses"))
            .into_iter()
            .filter(|d| d.code == "E414")
            .map(|d| d.message)
            .collect();
        assert_eq!(got.len(), 1, "{got:?}");
        // `fresh` moved into the local `A`, which the view points into.
        assert!(got[0].contains("local `A`"), "{got:?}");
    }

    #[test]
    fn a_let_of_a_variant_name_binds_it() {
        // The whole pattern of a `let` binds its name even where a variant has it, as the checker
        // scopes it, so the local `A` hides the parameter and its view escapes (#3327).
        let src = "module t

sum Flag { A, B }
fn f(let A: Str) -> StrView from A {
    let A: Str = \"local\"
    let v: StrView = std.text.view(let A)
    ret v
}
";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty());
        let got: Vec<_> = super::super::check("t.yir", src, &m.expect("parses"))
            .into_iter()
            .filter(|d| d.code == "E414")
            .map(|d| d.message)
            .collect();
        assert_eq!(got.len(), 1, "{got:?}");
        assert!(got[0].contains("local `A`"), "{got:?}");
    }

    #[test]
    fn from_names_borrowable_parameters_and_returns_stay_within_it() {
        let e414 = |src: &str| -> usize {
            let got = codes(src);
            assert!(got.iter().all(|(c, _)| c == "E414"), "{got:?}");
            got.len()
        };
        let ok = "fn whole(let t: Str) -> StrView from t {\n    let v: StrView = std.text.view(let t)\n    ret v\n}\n";
        assert_eq!(e414(ok), 0);
        assert_eq!(
            e414(
                "fn pick(let s: StrView, let u: StrView, let b: bool) -> StrView from s, u {\n    if b { ret s }\n    ret u\n}\n"
            ),
            0
        );
        // No `from` (so the view returned borrows a parameter it does not name), or one naming
        // no parameter, a scalar or a `sink` parameter.
        assert_eq!(e414(&ok.replace(" from t", "")), 2);
        assert_eq!(e414(&ok.replace("from t", "from t, q")), 1);
        assert_eq!(
            e414(
                "fn f(let t: Str, let n: i64) -> StrView from t, n {\n    let v: StrView = std.text.view(let t)\n    ret v\n}\n"
            ),
            1
        );
        assert_eq!(e414(&ok.replace("let t: Str", "sink t: Str")), 1);
        // With no parameter that lends there is nothing for `from` to name: the return is the
        // one finding.
        assert_eq!(
            e414(
                "fn leak() -> StrView {\n    let s: Str = \"x\"\n    let v: StrView = std.text.view(let s)\n    ret v\n}\n"
            ),
            1
        );
        assert_eq!(
            e414(
                "fn leak(let n: i64, sink t: Str) -> StrView {\n    let v: StrView = std.text.view(let t)\n    ret v\n}\n"
            ),
            1
        );
        // A view passed in is a source `from` cannot name, so its function needs a `from`.
        assert_eq!(
            e414("fn leak(sink v: StrView) -> StrView {\n    ret v\n}\n"),
            1
        );
        // A view of a local, and a view of a parameter `from` does not name.
        assert_eq!(
            e414(
                "fn f(let t: Str) -> StrView from t {\n    let s: Str = \"x\"\n    let v: StrView = std.text.view(let s)\n    ret v\n}\n"
            ),
            1
        );
        assert_eq!(
            e414(
                "fn f(let t: Str, let u: Str) -> StrView from t {\n    let v: StrView = std.text.view(let u)\n    ret v\n}\n"
            ),
            1
        );
        // An `inout` parameter lends too (a `MutView`, or a lending iterator's `View`).
        assert_eq!(
            e414(
                "fn f(inout xs: List[i64]) -> MutView[i64] from xs {\n    let v: MutView[i64] = std.list.mut_view[i64](inout xs)\n    ret v\n}\n"
            ),
            0
        );
        assert_eq!(e414(&ok.replace("let t: Str", "inout t: Str")), 0);
    }

    #[test]
    fn a_record_parameter_that_holds_a_closure_is_returned_only_from_it() {
        // #3712: a declared record hides its closure from R1435, so returning the parameter
        // needs `from`, as for a record that holds a view (R1415, R1416).
        let holder = "record Holder { value: Fn(let i64) -> i64 }\n\n";
        let keep = |from: &str| {
            codes(&format!(
                "{holder}fn keep(let h: Holder) -> Holder{from} {{\n    ret h\n}}\n"
            ))
        };
        assert_eq!(keep(""), [("E414".to_string(), 6)]);
        assert_eq!(keep(" from h"), []);
        // The caller then keeps what the closure borrows: here a local, E414 at the return.
        let leak = format!(
            "{holder}fn keep(let h: Holder) -> Holder from h {{\n    ret h\n}}\n\n\
             fn leak() -> Holder {{\n    let t: Str = \"hello\"\n    let s: StrView = std.text.view(let t)\n    \
             let f: Fn(let i64) -> i64 = fn [let s](let i: i64) -> i64 {{\n        \
             let n: i64 = std.str_slices.char_count(let s)\n        ret n\n    }}\n    \
             let h: Holder = Holder {{ value: f }}\n    let k: Holder = keep(let h)\n    ret k\n}}\n"
        );
        assert_eq!(codes(&leak), [("E414".to_string(), 18)]);
        // A bare closure parameter passes its argument's sources on to the caller (R1435).
        assert_eq!(
            codes("fn id(let g: Fn(let i64) -> i64) -> Fn(let i64) -> i64 {\n    ret g\n}\n"),
            []
        );
    }
}
