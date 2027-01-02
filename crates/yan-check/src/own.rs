//! Ownership facts shared by drop elaboration (`yan-opt`) and the post-optimization check (D2, D3).

use std::collections::{HashMap, HashSet};

use yan_core::ast::*;
use yan_core::intrinsics;

/// `StrIndex` is a byte offset (RFC 0175 D1).
pub(crate) const COPY_SCALARS: [&str; 7] =
    ["bool", "char", "Unit", "f32", "f64", "dec128", "StrIndex"];

/// The views (4.5): borrows that own nothing, so copying one copies where it points.
const VIEWS: [&str; 3] = ["View", "MutView", "StrView"];

fn name(a: &Atom) -> Option<&Name> {
    match a {
        Atom::Name(n, _) => Some(n),
        Atom::Lit(..) => None,
    }
}

fn call_sinks(c: &Call) -> impl Iterator<Item = &Name> {
    c.args.iter().filter_map(|a| match a {
        Arg::Value(Conv::Sink, a, _) => name(a),
        _ => None,
    })
}

fn rhs(r: &Rhs) -> Vec<&Name> {
    match r {
        Rhs::Atom(a) => name(a).into_iter().collect(),
        Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => call_sinks(c).collect(),
        Rhs::Ctor(c) => ctor(c),
        Rhs::Move(p)
        | Rhs::Dyn {
            copy: false,
            place: p,
        }
        | Rhs::Widen {
            copy: false,
            place: p,
        } => vec![&p.root],
        Rhs::Closure(c) => c
            .captures
            .iter()
            .filter(|(cv, ..)| *cv == Conv::Sink)
            .map(|(_, n, _)| n)
            .collect(),
        Rhs::Proj(_)
        | Rhs::Copy(_)
        | Rhs::Dyn { copy: true, .. }
        | Rhs::Widen { copy: true, .. } => Vec::new(),
    }
}

fn ctor(c: &Ctor) -> Vec<&Name> {
    match c {
        Ctor::Named { fields, .. } => fields.iter().filter_map(|(_, a)| name(a)).collect(),
        Ctor::Tuple(xs) => xs.iter().filter_map(name).collect(),
    }
}

/// Whether a closure's environment holds a capture taken by `conv` as its own (R1419): the copy
/// a `let` capture makes when the closure is made, or the value a `sink` capture moves in. Its
/// drop thunk drops what it holds and its copy thunk copies it, until the call of a `once`
/// literal takes it ([`entry_captures`]).
pub fn env_owns(conv: Conv) -> bool {
    matches!(conv, Conv::Let | Conv::Sink)
}

/// What the body of the closure literal `c` owns on entry besides its parameters, in capture
/// order, with the types `tys` gives (`yan_core::bindings::capture_types`). A plain literal's body
/// only reads its captures (E327, R816), so its environment keeps them and it owns none. The call
/// of a `once` literal takes the environment by `sink` (4.6, R815): its body owns every capture
/// the environment held ([`env_owns`]), consumes it or drops it (R770), and the native body
/// takes it out of the environment on entry (`env_take`). `Err` names a capture of a `once`
/// literal whose type is not known.
pub fn entry_captures(
    c: &Closure,
    tys: &yan_core::bindings::CaptureTypes,
) -> Result<Vec<(Name, Type)>, Name> {
    if !c.once {
        return Ok(Vec::new());
    }
    let known = tys.get(&std::ptr::from_ref(c));
    let mut out = Vec::new();
    for (k, (conv, n, _)) in c.captures.iter().enumerate() {
        if !env_owns(*conv) {
            continue;
        }
        match known.and_then(|ts| ts.get(k)).cloned().flatten() {
            Some(t) => out.push((n.clone(), t)),
            None => return Err(n.clone()),
        }
    }
    Ok(out)
}

/// The names a statement consumes by itself, not counting its nested blocks. Whether a name is
/// an owned local is the caller's question.
pub fn consumed(k: &StmtKind) -> Vec<&Name> {
    match k {
        // A discard of a place reads it and moves nothing: `let _ = x`, or `x` as a statement
        // (4.2, #2694). A projection already binds a view.
        StmtKind::Let {
            pat: Pat::Wild,
            rhs: Rhs::Atom(_),
            ..
        }
        | StmtKind::Rhs(Rhs::Atom(_)) => Vec::new(),
        StmtKind::Let { rhs: r, .. } | StmtKind::Assign { rhs: r, .. } | StmtKind::Rhs(r) => rhs(r),
        StmtKind::Ret(a) | StmtKind::Fail(a) | StmtKind::Yield(a) => name(a).into_iter().collect(),
        StmtKind::Break { value: Some(a), .. } => name(a).into_iter().collect(),
        StmtKind::Jump { args, .. } => args.iter().filter_map(name).collect(),
        StmtKind::Become(c) => call_sinks(c).collect(),
        StmtKind::With { handler, .. } => name(handler).into_iter().collect(),
        StmtKind::Drop(d) => vec![&d.name],
        // The local it reuses holds no value before it and the new one after.
        StmtKind::Reuse { ctor: c, .. } => ctor(c),
        _ => Vec::new(),
    }
}

/// What a name bound by a projection or a pattern stands for: a field, at `path`, of the owned
/// local `root`. An empty `path` is the whole of `root`.
#[derive(Clone, Debug, PartialEq)]
pub struct View {
    pub root: Name,
    pub path: Vec<Name>,
    /// An element of a list in `root`, or a part of one, which nothing moves out (E413). `path`
    /// is empty then, or leads on from the element.
    pub elem: bool,
}

impl View {
    /// The whole of `root`.
    pub fn of(root: &Name) -> View {
        View {
            root: root.clone(),
            path: Vec::new(),
            elem: false,
        }
    }
}

pub type Views = HashMap<Name, View>;

/// The view `let x = p` binds. An element of a list is not a field: the whole root stands for
/// it, and moving it is E413.
pub fn proj_view(views: &Views, p: &Place) -> View {
    let mut v = scrutinee_view(views, &p.root);
    for pr in &p.projs {
        match pr {
            Proj::Field(f, _) => v.path.push(f.clone()),
            Proj::Index(_) | Proj::Entry(..) => {
                v.path.clear();
                v.elem = true;
                break;
            }
        }
    }
    v
}

/// The names `k` consumes, split by what they stand for: owned locals consumed whole, and parts
/// moved out of owned locals, which own the rest.
#[derive(Default)]
pub struct Consumption {
    pub whole: Vec<Name>,
    pub partial: Vec<(Name, Vec<Name>)>,
}

/// The fields `p` goes through, where it goes through nothing else.
pub fn field_path(p: &Place) -> Option<Vec<Name>> {
    let field = |q: &Proj| match q {
        Proj::Field(f, _) => Some(f.clone()),
        Proj::Index(_) | Proj::Entry(..) => None,
    };
    p.projs.iter().map(field).collect()
}

/// `move p.f`: a part moved out of the local `p`, which leaves the rest of `p` to its owner.
pub fn part_move(k: &StmtKind) -> Option<&Place> {
    match k {
        StmtKind::Let {
            rhs: Rhs::Move(p), ..
        }
        | StmtKind::Assign {
            rhs: Rhs::Move(p), ..
        }
        | StmtKind::Rhs(Rhs::Move(p))
            if !p.projs.is_empty() =>
        {
            Some(p)
        }
        _ => None,
    }
}

pub fn consumption(k: &StmtKind, views: &Views) -> Consumption {
    let mut c = Consumption::default();
    if let Some(p) = part_move(k) {
        let v = proj_view(views, p);
        c.partial.push((v.root, v.path));
        return c;
    }
    for n in consumed(k) {
        match views.get(n) {
            Some(v) if !v.path.is_empty() => {
                c.partial.push((v.root.clone(), v.path.clone()));
            }
            Some(v) => c.whole.push(v.root.clone()),
            None => c.whole.push(n.clone()),
        }
    }
    c
}

/// Names a pattern binds. They view the scrutinee: moving one moves the scrutinee.
pub fn pat_binders(p: &Pat, out: &mut Vec<Name>) {
    match p {
        Pat::Bind(n) => out.push(n.clone()),
        Pat::Ctor {
            fields: Some((fs, _)),
            ..
        } => fs.iter().for_each(|(_, p)| pat_binders(p, out)),
        Pat::Tuple(ps) | Pat::Or(ps) => ps.iter().for_each(|p| pat_binders(p, out)),
        Pat::Slice { elems, rest } => {
            elems.iter().for_each(|p| pat_binders(p, out));
            out.extend(rest.iter().flatten().cloned());
        }
        _ => {}
    }
}

/// What the module's constructors say about patterns and moves.
#[derive(Clone, Default)]
pub struct Ctors {
    /// Constructor and field name pairs whose type is copy in every declaration of that constructor.
    copy: HashSet<(Name, Name)>,
    /// Variants without fields: a name `Leaf` read as a value is that variant.
    units: HashSet<Name>,
    /// Constructors of sums, `Ok`, `Err` and `Some` among them: a bare name among them in a
    /// pattern, with fields or without, tests for that variant and binds nothing
    /// (`yan_core::bindings::variants`, R1558).
    variants: HashSet<Name>,
    /// The type parameters and fields of each variant of a generic sum, by sum and variant.
    generic: HashMap<(Name, Name), (Vec<TParam>, Vec<Field>)>,
    /// The records and sums the module declares. Each hides the built-in type of its name
    /// (17.2): a declared `record Ref[T]` is an ordinary record, not the arena reference.
    declared: HashSet<Name>,
}

impl Ctors {
    /// Whether a `with` that binds a value of type `t` owns it (7.3, R1626): a handler written in
    /// Yan, of a record or sum the module declares. A host handler is a number that the runtime
    /// keeps.
    pub fn with_owns(&self, t: &Type) -> bool {
        matches!(t, Type::Named(n) if self.declared.contains(&n.path.join("."))) && !self.is_copy(t)
    }

    /// The handler of a `with` that owns it, as the local of the body it is once the drop pass
    /// gave it a name (`yan_opt`'s `handlers`): the body drops it where it ends and on every way
    /// out. `ty` is the type of a name.
    pub fn with_local<'t>(
        &self,
        handler: &Atom,
        ty: impl FnOnce(&str) -> Option<&'t Type>,
    ) -> Vec<(Name, Type)> {
        let Atom::Name(n, _) = handler else {
            return Vec::new();
        };
        let owned = ty(n).filter(|t| self.with_owns(t));
        owned.map(|t| (n.clone(), t.clone())).into_iter().collect()
    }

    /// Values of a copy type are never owned resources: nothing consumes or drops them. A view
    /// is one (4.2 rule 2, 4.5), as the elaborator's `Ty::is_copy` says.
    pub fn is_copy(&self, t: &Type) -> bool {
        match t {
            _ if self.is_view(t) => true,
            // A record or sum the module declares by a scalar's name hides it (17.2, #3295).
            Type::Named(n) => matches!(n.path.as_slice(), [b] if !self.declared.contains(b)
                && (intrinsics::is_int(b) || COPY_SCALARS.contains(&b.as_str()))),
            Type::Tuple(ts) => ts.iter().all(|t| self.is_copy(t)),
            Type::Refined { ty, .. } => self.is_copy(ty),
            _ => false,
        }
    }

    /// A view or the built-in arena reference (4.5, 4.7).
    pub fn is_view(&self, t: &Type) -> bool {
        self.is_arena_ref(t) || self.builtin(t, &VIEWS).is_some()
    }

    /// The owned type `copy p` of a place of type `t` makes when `t` is a read-only view (4.2,
    /// 4.5): a `View[T]` gives `List[T]`, a `StrView` gives `Str`. `None` for any other type,
    /// whose copy has its own type: a copy of a `MutView` is a `MutView` that writes where the
    /// original does (R1542), and a view copied as a value of a type parameter copies where it
    /// points (R1534).
    pub fn owned_copy(&self, t: &Type) -> Option<Type> {
        let n = self.builtin(t, &VIEWS)?;
        let path = match (n.path[0].as_str(), n.args.as_slice()) {
            ("View", [TArg::Type(_)]) => "List",
            ("StrView", []) => "Str",
            _ => return None,
        };
        Some(Type::Named(Named {
            path: vec![path.into()],
            args: n.args.clone(),
        }))
    }

    /// The type `copy p` of a place of type `t` makes (4.2): the owned type a read-only view
    /// shows ([`Self::owned_copy`]), and `t` itself for any other type. A `MutView` or an arena
    /// reference copies as itself, pointing where the original does, so it duplicates nothing
    /// (R1534, R1542).
    pub fn copy_ty(&self, t: &Type) -> Type {
        self.owned_copy(t).unwrap_or_else(|| t.clone())
    }

    /// The built-in `MutView[T]` (4.5).
    pub fn is_mut_view(&self, t: &Type) -> bool {
        self.builtin(t, &["MutView"]).is_some()
    }

    /// The built-in `MutexGuard[T]` (6.3).
    pub fn is_guard(&self, t: &Type) -> bool {
        self.builtin(t, &["MutexGuard"]).is_some()
    }

    /// The built-in arena reference `Ref[T]` (4.7), not a record or sum the module declares by
    /// that name, which moves and is dropped like any other.
    pub fn is_arena_ref(&self, t: &Type) -> bool {
        self.builtin(t, &["Ref"])
            .is_some_and(|n| matches!(n.args.as_slice(), [TArg::Type(_)]))
    }

    /// `t` is the built-in type one of `names` spells: written bare, and not declared here.
    fn builtin<'t>(&self, t: &'t Type, names: &[&str]) -> Option<&'t Named> {
        match t {
            Type::Named(n)
                if matches!(n.path.as_slice(), [b] if names.contains(&b.as_str())
                    && !self.declared.contains(b)) =>
            {
                Some(n)
            }
            _ => None,
        }
    }

    /// The variants without fields: a name read as a value that is one of them is that variant.
    pub fn units(&self) -> &HashSet<Name> {
        &self.units
    }

    /// The variants, with fields or without: a bare name in a pattern that is one of them tests
    /// for it and binds nothing (`yan_core::bindings::variants`, R1558).
    pub fn variants(&self) -> &HashSet<Name> {
        &self.variants
    }

    pub fn is_copy_field(&self, ctor: &str, field: &str) -> bool {
        self.copy.contains(&(ctor.to_owned(), field.to_owned()))
    }

    /// The type of field `field` of variant `ctor` in a scrutinee of the generic sum type `ty`.
    fn field_type(&self, ctor: &str, field: &str, ty: Option<&Type>) -> Option<Type> {
        let Some(Type::Named(n)) = ty else {
            return None;
        };
        let (tparams, fs) = self
            .generic
            .get(&(n.path.last()?.clone(), ctor.to_owned()))?;
        let f = fs.iter().find(|f| f.name == field)?;
        Some(yan_core::subst::apply(&f.ty, tparams, &n.args))
    }
}

pub fn ctors(items: &[Item]) -> Ctors {
    let last = |p: &Path| p.last().cloned().unwrap_or_default();
    // Only a bare declaration hides a built-in name: `record other.Ref` leaves `Ref` alone.
    let declared = items
        .iter()
        .filter_map(|it| match &it.kind {
            ItemKind::Record(Record { path, .. }) | ItemKind::Sum(Sum { path, .. }) => {
                match path.as_slice() {
                    [b] => Some(b.clone()),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    let mut c = Ctors {
        declared,
        units: yan_core::bindings::units(items),
        variants: yan_core::bindings::variants(items),
        ..Ctors::default()
    };
    let mut other = HashSet::new();
    let mut add = |c: &mut Ctors, ctor: Name, fs: &[Field]| {
        for f in fs {
            let key = (ctor.clone(), f.name.clone());
            if c.is_copy(&f.ty) {
                c.copy.insert(key);
            } else {
                other.insert(key);
            }
        }
    };
    for it in yan_core::prelude::items().iter().chain(items) {
        match &it.kind {
            ItemKind::Record(r) => add(&mut c, last(&r.path), &r.fields),
            ItemKind::Sum(s) => {
                for v in &s.variants {
                    if !s.tparams.is_empty() {
                        let fs = v.fields.clone().unwrap_or_default();
                        c.generic
                            .insert((last(&s.path), v.name.clone()), (s.tparams.clone(), fs));
                    }
                    add(&mut c, v.name.clone(), v.fields.as_deref().unwrap_or(&[]));
                }
            }
            _ => {}
        }
    }
    c.copy.retain(|k| !other.contains(k));
    c
}

/// The names a pattern binds that view the scrutinee, each with the path of the field it binds:
/// not the names bound to a copy field, which are values, so passing one on does not move the
/// scrutinee. A path through a sum starts with the variant. Names bound under an alternative or
/// a slice stand for the whole scrutinee.
pub fn view_paths(
    p: &Pat,
    ctors: &Ctors,
    ty: Option<&Type>,
    at: &mut Vec<Name>,
    out: &mut Vec<(Name, Vec<Name>)>,
) {
    match p {
        Pat::Bind(n) if ctors.variants.contains(n) => {}
        Pat::Bind(n) => out.push((n.clone(), at.clone())),
        Pat::Ctor {
            path,
            fields: Some((fs, _)),
        } => {
            let ctor = path.last().cloned().unwrap_or_default();
            for (f, sub) in fs {
                let field_ty = ctors.field_type(&ctor, f, ty);
                if matches!(sub, Pat::Bind(_))
                    && (ctors.is_copy_field(&ctor, f)
                        || field_ty.as_ref().is_some_and(|t| ctors.is_copy(t)))
                {
                    continue;
                }
                let depth = at.len();
                if ctors.variants.contains(&ctor) {
                    at.push(ctor.clone());
                }
                at.push(f.clone());
                view_paths(sub, ctors, field_ty.as_ref(), at, out);
                at.truncate(depth);
            }
        }
        Pat::Tuple(ps) => {
            for (i, sub) in ps.iter().enumerate() {
                let elem = match ty {
                    Some(Type::Tuple(ts)) if ts.len() == ps.len() => Some(&ts[i]),
                    _ => None,
                };
                // A name bound to a copy element is a value, as a copy field is above.
                if matches!(sub, Pat::Bind(_)) && elem.is_some_and(|t| ctors.is_copy(t)) {
                    continue;
                }
                at.push(format!("_{i}"));
                view_paths(sub, ctors, elem, at, out);
                at.pop();
            }
        }
        _ => {
            let mut names = Vec::new();
            pat_binders(p, &mut names);
            out.extend(names.into_iter().map(|n| (n, Vec::new())));
        }
    }
}

/// The views an arm's pattern binds when the scrutinee, of type `ty` if known, is `base`.
pub fn pat_views(p: &Pat, ctors: &Ctors, ty: Option<&Type>, base: &View) -> Vec<(Name, View)> {
    let mut out = Vec::new();
    view_paths(p, ctors, ty, &mut Vec::new(), &mut out);
    out.into_iter()
        .map(|(n, path)| {
            let mut v = base.clone();
            v.path.extend(path);
            (n, v)
        })
        .collect()
}

/// Whether a value that matched `p` has no part at `path`, because the path goes through another
/// variant than the one `p` tests for.
pub fn rules_out(p: &Pat, ctors: &Ctors, path: &[Name]) -> bool {
    let Some((first, rest)) = path.split_first() else {
        return false;
    };
    let under = |fields: &Option<(Vec<(Name, Pat)>, bool)>, path: &[Name]| {
        path.split_first().is_some_and(|(f, rest)| {
            let mut fields = fields.iter().flat_map(|(fs, _)| fs);
            fields.any(|(n, p)| n == f && rules_out(p, ctors, rest))
        })
    };
    match p {
        Pat::Or(ps) => ps.iter().all(|p| rules_out(p, ctors, path)),
        Pat::Bind(n) => ctors.variants.contains(n) && n != first,
        Pat::Ctor { path: c, fields } => {
            let c = c.last().expect("named");
            match ctors.variants.contains(c) {
                true => c != first || under(fields, rest),
                false => under(fields, path),
            }
        }
        Pat::Tuple(ps) => {
            let at = first
                .strip_prefix('_')
                .and_then(|i| i.parse::<usize>().ok());
            at.and_then(|i| ps.get(i))
                .is_some_and(|p| rules_out(p, ctors, rest))
        }
        _ => false,
    }
}

/// What the scrutinee `x` of a `match` stands for.
pub fn scrutinee_view(views: &Views, x: &Name) -> View {
    views.get(x).cloned().unwrap_or_else(|| View::of(x))
}

/// The types of `m` whose drop runs a `drop` body: those with a custom `Drop` and any that holds one.
pub struct RunsDrop(HashSet<String>);

impl RunsDrop {
    pub fn new(m: &Module) -> Self {
        let custom = Observable::new(m).2;
        RunsDrop(match custom.is_empty() {
            true => custom,
            false => holders(m, custom),
        })
    }

    pub fn of(&self, t: &Type) -> bool {
        !self.0.is_empty() && mentions(t, &self.0)
    }

    /// The module has no such type.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// `set` and every type of `m` that holds one of its types, in a field, a payload or a type argument.
pub fn holders(m: &Module, mut set: HashSet<String>) -> HashSet<String> {
    let last = |p: &Path| p.last().cloned().unwrap_or_default();
    loop {
        let before = set.len();
        for it in &m.items {
            let (name, tys): (String, Vec<&Type>) = match &it.kind {
                ItemKind::Record(r) => (last(&r.path), r.fields.iter().map(|f| &f.ty).collect()),
                ItemKind::Sum(s) => (
                    last(&s.path),
                    s.variants
                        .iter()
                        .flat_map(|v| v.fields.iter().flatten().map(|f| &f.ty))
                        .collect(),
                ),
                ItemKind::Newtype(n) => (last(&n.path), vec![&n.ty]),
                _ => continue,
            };
            if tys.iter().any(|t| mentions(t, &set)) {
                set.insert(name);
            }
        }
        if set.len() == before {
            return set;
        }
    }
}

/// Types whose drop can be seen: custom `Drop`, `@linear`, extern handles, and anything holding one.
pub struct Observable(HashSet<String>, HashSet<String>, HashSet<String>);

impl Observable {
    pub fn new(m: &Module) -> Self {
        let last = |p: &Path| p.last().cloned().unwrap_or_default();
        let mut set = HashSet::new();
        let mut custom = HashSet::new();
        for it in &m.items {
            if it.attrs.iter().any(|a| a.name == "linear") {
                match &it.kind {
                    ItemKind::Record(r) => drop(set.insert(last(&r.path))),
                    ItemKind::Sum(s) => drop(set.insert(last(&s.path))),
                    _ => {}
                }
            }
            match &it.kind {
                ItemKind::Impl(i) if i.trait_.path.last().is_some_and(|n| n == "Drop") => {
                    if let Type::Named(n) = &i.for_ty {
                        set.insert(last(&n.path));
                        custom.insert(last(&n.path));
                    }
                }
                ItemKind::Extern(x) => {
                    for xi in &x.items {
                        if let XItem::Type { name, .. } = xi {
                            set.insert(name.clone());
                        }
                    }
                    // `Owned[T, free]` drops by calling `free` (12.5), and only C makes one.
                    if yan_core::facts::owned(x).next().is_some() {
                        set.insert("Owned".into());
                        custom.insert("Owned".into());
                    }
                }
                _ => {}
            }
        }
        // Fields may not be moved out of these themselves (4.2), though they may out of a holder.
        let own_drop = set.clone();
        Observable(holders(m, set), own_drop, custom)
    }

    pub fn of(&self, t: &Type) -> bool {
        mentions(t, &self.0)
    }

    /// `t` itself, not something it holds, has a custom `Drop`, is `@linear` or is an extern handle.
    pub fn is_drop(&self, t: &Type) -> bool {
        named_in(t, &self.1)
    }

    /// `t` itself has a custom `Drop`.
    pub fn is_custom_drop(&self, t: &Type) -> bool {
        named_in(t, &self.2)
    }

    /// A type with a custom `Drop` or `@linear`, or an extern handle.
    pub fn has_drop(&self, t: &Type) -> bool {
        mentions(t, &self.1)
    }
}

fn named_in(t: &Type, set: &HashSet<String>) -> bool {
    match t {
        Type::Named(n) => n.path.last().is_some_and(|b| set.contains(b)),
        Type::Refined { ty, .. } => named_in(ty, set),
        _ => false,
    }
}

pub fn mentions(t: &Type, set: &HashSet<String>) -> bool {
    match t {
        Type::Named(n) => {
            n.path.last().is_some_and(|b| set.contains(b))
                || n.args
                    .iter()
                    .any(|a| matches!(a, TArg::Type(t) if mentions(t, set)))
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| mentions(t, set)),
        Type::Refined { ty, .. } => mentions(ty, set),
        Type::Dyn(_) => true,
        Type::Fn(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(name: &str, args: Vec<Type>) -> Type {
        Type::Named(Named {
            path: vec![name.into()],
            args: args.into_iter().map(TArg::Type).collect(),
        })
    }

    #[test]
    fn option_and_result_variants_come_from_the_prelude() {
        let c = ctors(&[]);
        assert!(c.units.contains("None"));
        for v in ["Some", "None", "Ok", "Err"] {
            assert!(c.variants.contains(v), "{v}");
        }
        let int = named("i64", vec![]);
        let res = named("Result", vec![named("Str", vec![]), int.clone()]);
        assert_eq!(c.field_type("Err", "error", Some(&res)), Some(int));
        assert_eq!(c.field_type("Ok", "error", Some(&res)), None);
    }

    #[test]
    fn a_declared_ref_record_is_not_the_copy_arena_reference() {
        let str_ = named("Str", vec![]);
        let r = named("Ref", vec![str_.clone()]);
        let v = named("View", vec![str_]);
        let builtin = ctors(&[]);
        assert!(builtin.is_arena_ref(&r) && builtin.is_copy(&r));
        assert!(builtin.is_view(&v) && builtin.is_copy(&v));
        let src = "module t\nrecord Ref[T: Type] { value: T }\nrecord View[T: Type] { value: T }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let declared = ctors(&m.expect("parses").items);
        for t in [&r, &v] {
            assert!(!declared.is_view(t) && !declared.is_copy(t), "{t:?}");
        }
        assert!(!declared.is_arena_ref(&r));
        assert!(!declared.is_copy(&Type::Tuple(vec![r.clone(), named("i64", vec![])])));
        // A qualified declaration does not hide the bare built-in name.
        let src = "module t\nrecord other.Ref[T: Type] { value: T }\nsum other.View { A }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let qualified = ctors(&m.expect("parses").items);
        assert!(qualified.is_arena_ref(&r) && qualified.is_copy(&r));
        assert!(qualified.is_view(&v) && qualified.is_copy(&v));
    }

    #[test]
    fn a_declared_record_named_like_a_scalar_is_not_copy() {
        let idx = named("StrIndex", vec![]);
        assert!(ctors(&[]).is_copy(&idx));
        let src = "module t\nrecord StrIndex { name: Str }\n";
        let (m, d) = yan_core::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let declared = ctors(&m.expect("parses").items);
        assert!(!declared.is_copy(&idx));
        assert!(declared.is_copy(&named("i64", vec![])));
    }
}
