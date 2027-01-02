//! Item identity (3.6): each item's hash is BLAKE3 over its canonical Yan Core text, with locals,
//! closure parameters, labels and join points named by binding order (R519), references to
//! other items of the module replaced by their hashes, and recursive groups hashed as one with
//! in-group references as indices (SQ5). The salted hash keys caches; the identity hash, the same
//! without the toolchain salt, keys provenance, patch bases and spec freeze (R348).
//!
//! SPEC-Q: 3.6 does not say how references outside the module are hashed. Assumed until the
//! query database hashes std: a path that names no item of the module is kept as written.

use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::ast::*;
use crate::bindings::Site;
use crate::printer;

/// The version of the default layouts (RFC 0083 D2), raised when `yan-mir`'s `layout` module
/// changes its algorithm. [`SALT`] names every version but the first.
pub const LAYOUT_VERSION: u32 = 2;

/// The toolchain salt of the salted hash.
pub const SALT: &str = concat!("yan ", env!("CARGO_PKG_VERSION"), " layout 2");

const _: () = assert!(LAYOUT_VERSION == 2, "change the layout version in SALT");

/// `H(group)` for an item alone; `H(group).index` for a member of a recursive group.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ItemHash {
    pub group: blake3::Hash,
    pub index: Option<usize>,
}

impl fmt::Display for ItemHash {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}", self.group.to_hex())?;
        match self.index {
            Some(i) => write!(f, ".{i}"),
            None => Ok(()),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Hashed {
    /// The item's name, or a description for an `impl` or `extern` block.
    pub key: String,
    namespace: Option<Namespace>,
    pub salted: ItemHash,
    pub identity: ItemHash,
    /// The name table (R519): `names[k]` is the written name of `%k`.
    pub names: Vec<Name>,
    /// Indices of the module's items this item references directly.
    pub refs: Vec<usize>,
}

impl Hashed {
    /// A stable review key, including the namespace when it shares the callable
    /// spelling space. The prefix also distinguishes additions across revisions.
    pub fn review_key(&self) -> String {
        let prefix = match self.namespace {
            Some(Namespace::Type) => "type ",
            Some(Namespace::Value) => "value ",
            _ if ["type ", "value ", "\""]
                .iter()
                .any(|p| self.key.starts_with(p)) =>
            {
                "\""
            }
            _ => "",
        };
        format!("{prefix}{}", self.key)
    }
}

/// The item that is too deeply nested to canonicalize safely.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NestingLimit(pub yan_diag::Span);

impl fmt::Display for NestingLimit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Core item is too deeply nested to hash at {}:{}",
            self.0.line, self.0.col
        )
    }
}

impl std::error::Error for NestingLimit {}

/// Whether `item` has a clause checked at run time whose failure names the item by its hash:
/// `requires`, `ensures`, `decreases`, `cost`, or a loop `invariant` or `decreases` (RFC 0195).
pub fn checked_at_run_time(item: &Item) -> bool {
    let mut any = false;
    crate::path::walk(item, &mut |_, n| {
        any |= match n {
            crate::path::Node::Contract(c) => !matches!(c, Contract::Example(..)),
            crate::path::Node::Stmt(s) => {
                matches!(&s.kind, StmtKind::Loop { invariants, decreases, .. } if !invariants.is_empty() || !decreases.is_empty())
            }
            _ => false,
        }
    });
    any
}

/// The identity hashes a failing check names its item by (R796), taken from the checked module
/// and found again for a rewritten copy of an item (#3673): the backends run a module after
/// drop elaboration, place-argument rewriting and monomorphization, which change its text but
/// keep each item's span.
#[derive(Clone, Debug, Default)]
pub struct Identities(HashMap<yan_diag::Span, Vec<(String, ItemHash)>>);

impl Identities {
    /// Empty when no item of `m` is checked at run time.
    pub fn of(m: &Module) -> Result<Self, NestingLimit> {
        let mut by_span = HashMap::<_, Vec<_>>::new();
        if m.items.iter().any(checked_at_run_time) {
            for (it, h) in m.items.iter().zip(hash_module(m)?) {
                by_span
                    .entry(it.span)
                    .or_default()
                    .push((origin(it), h.identity));
            }
        }
        Ok(Self(by_span))
    }

    /// The hash of the item `it` was rewritten from: the one item at its span, or, where items
    /// share a span, the one of its name. An instance is found as its generic function.
    pub fn get(&self, it: &Item) -> Option<ItemHash> {
        let at = self.0.get(&it.span)?;
        let named = |k: &str| at.iter().find(|(n, _)| n == k);
        match at.as_slice() {
            [(_, h)] => Some(h),
            _ => named(&origin(it))
                .or_else(|| match &it.kind {
                    ItemKind::Inst(i) => named(&i.def.path.join(".")),
                    _ => None,
                })
                .map(|(_, h)| h),
        }
        .copied()
    }
}

/// `key`, with an instance keyed by its arguments, as the interpreter names it.
fn origin(it: &Item) -> String {
    match &it.kind {
        ItemKind::Inst(i) => {
            let args: Vec<String> = (i.args.iter())
                .map(|a| match a {
                    TArg::Type(t) => printer::ty(t),
                    TArg::Nat(n) => n.clone(),
                })
                .collect();
            format!("{}[{}]", i.def.path.join("."), args.join(", "))
        }
        _ => key(it),
    }
}

/// The hashes of `m`'s items, in item order.
pub fn hash_module(m: &Module) -> Result<Vec<Hashed>, NestingLimit> {
    hash_module_salted(m, SALT)
}

pub fn hash_module_salted(m: &Module, salt: &str) -> Result<Vec<Hashed>, NestingLimit> {
    hash_items(m, salt, &crate::bindings::variants(&m.items))
}

/// [`hash_module`] of a module built from items taken out of another, such as a probe holding
/// one function: `variants` is the other module's variants ([`crate::bindings::variants`]), so a
/// pattern naming one reads as it does there, as that variant.
pub fn hash_module_within(
    m: &Module,
    variants: &HashSet<Name>,
) -> Result<Vec<Hashed>, NestingLimit> {
    hash_items(m, SALT, variants)
}

fn hash_items(
    m: &Module,
    salt: &str,
    variants: &HashSet<Name>,
) -> Result<Vec<Hashed>, NestingLimit> {
    if let Some(item) = m
        .items
        .iter()
        .find(|item| !crate::depth::within_limit(*item))
    {
        return Err(NestingLimit(item.span));
    }
    let mut keys = HashMap::new();
    for (i, it) in m.items.iter().enumerate() {
        for (name, space) in defines(it) {
            keys.entry(name)
                .or_insert_with(Declarations::default)
                .insert(space, i);
        }
    }
    let canon: Vec<Canon> = m
        .items
        .iter()
        .map(|it| canonical(it, &keys, &m.path, variants))
        .collect();
    let mut salted: Vec<Option<ItemHash>> = vec![None; canon.len()];
    let mut identity: Vec<Option<ItemHash>> = vec![None; canon.len()];
    for scc in sccs(&canon) {
        let recursive = scc.len() > 1 || canon[scc[0]].refs.contains(&scc[0]);
        if !recursive {
            let i = scc[0];
            salted[i] = Some(single(&canon[i].text, Some(salt), &salted));
            identity[i] = Some(single(&canon[i].text, None, &identity));
            continue;
        }
        // Members are ordered by their text with in-group references blanked, so the group's
        // hash does not depend on item order (law 4).
        let mut order = scc.clone();
        let mut positions: HashMap<usize, usize> = scc.iter().map(|&i| (i, 0)).collect();
        let blank = |i: usize| {
            subst(&canon[i].text, |j| {
                (!positions.contains_key(&j)).then(|| "?".into())
            })
        };
        order.sort_by_cached_key(|&i| (blank(i), defines(&m.items[i])));
        for (p, &i) in order.iter().enumerate() {
            positions.insert(i, p);
        }
        for (table, salt) in [(&mut salted, Some(salt)), (&mut identity, None)] {
            let texts: Vec<String> = order
                .iter()
                .map(|&i| {
                    subst(&canon[i].text, |j| {
                        Some(match positions.get(&j) {
                            Some(p) => format!("@{p}"),
                            None => table[j].expect("dependencies first").to_string(),
                        })
                    })
                })
                .collect();
            let group = digest(&texts.join("\n\0\n"), salt);
            for (p, &i) in order.iter().enumerate() {
                table[i] = Some(ItemHash {
                    group,
                    index: Some(p),
                });
            }
        }
    }
    Ok(m.items
        .iter()
        .zip(canon)
        .enumerate()
        .map(|(i, (it, c))| Hashed {
            key: key(it),
            // Extern members share the hash of their block, whose review key is
            // the library name. Other multi-item forms do not declare a path.
            namespace: match it.kind {
                ItemKind::Extern(_) | ItemKind::Test(_) => None,
                _ => defines(it).first().map(|(_, space)| *space),
            },
            salted: salted[i].expect("every item hashed"),
            identity: identity[i].expect("every item hashed"),
            names: c.names,
            refs: c.refs,
        })
        .collect())
}

fn single(text: &str, salt: Option<&str>, table: &[Option<ItemHash>]) -> ItemHash {
    let text = subst(text, |j| {
        Some(table[j].expect("dependencies first").to_string())
    });
    ItemHash {
        group: digest(&text, salt),
        index: None,
    }
}

fn digest(text: &str, salt: Option<&str>) -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    if let Some(s) = salt {
        h.update(s.as_bytes());
        h.update(b"\0");
    }
    h.update(text.as_bytes());
    h.finalize()
}

const ITEM_MARKER: (&str, &str) = ("\u{1}", "\u{2}");
// A quoted identifier cannot span lines. These delimiters also cannot be
// emitted by the Core printer's ordinary layout or by an escaped literal.
const WRITTEN_MARKER: (&str, &str) = ("\n%written:", ":written%\n");

fn marker((open, close): (&str, &str), i: usize) -> String {
    format!("{open}{i}{close}")
}

/// `text` with each reference marker replaced by `f(item)`, or kept when `f` declines.
fn subst(text: &str, f: impl Fn(usize) -> Option<String>) -> String {
    replace_markers(text, ITEM_MARKER, f)
}

/// Marker delimiters cannot occur in a written identifier or a printed literal.
fn replace_markers(
    text: &str,
    (open, close): (&str, &str),
    f: impl Fn(usize) -> Option<String>,
) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(a) = rest.find(open) {
        out.push_str(&rest[..a]);
        let start = a + open.len();
        let b = rest[start..].find(close).expect("markers close") + start;
        let end = b + close.len();
        let i: usize = rest[start..b].parse().expect("marker index");
        match f(i) {
            Some(s) => out.push_str(&s),
            None => out.push_str(&rest[a..end]),
        }
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// The names an item makes visible to the rest of its module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Namespace {
    Callable,
    Type,
    Value,
}

#[derive(Default)]
struct Declarations {
    callable: Option<usize>,
    ty: Option<usize>,
    value: Option<usize>,
}

impl Declarations {
    fn insert(&mut self, space: Namespace, item: usize) {
        *match space {
            Namespace::Callable => &mut self.callable,
            Namespace::Type => &mut self.ty,
            Namespace::Value => &mut self.value,
        } = Some(item);
    }

    fn resolve(&self, priorities: &[Namespace]) -> Option<usize> {
        let entries = [self.callable, self.ty, self.value];
        let mut declared = entries.into_iter().flatten();
        let first = declared.next()?;
        // Preserve the historical hash text for an unambiguous spelling. Core has
        // historically used the same lookup for item paths and their member prefixes.
        if declared.next().is_none() {
            return Some(first);
        }
        priorities.iter().find_map(|space| match space {
            Namespace::Callable => self.callable,
            Namespace::Type => self.ty,
            Namespace::Value => self.value,
        })
    }
}

fn defines(it: &Item) -> Vec<(String, Namespace)> {
    use Namespace::{Callable, Type, Value};
    match &it.kind {
        ItemKind::Fn(f) | ItemKind::Gen(f) => vec![(f.path.join("."), Callable)],
        ItemKind::Record(r) => vec![(r.path.join("."), Type)],
        ItemKind::Sum(s) => vec![(s.path.join("."), Type)],
        ItemKind::Newtype(n) => vec![(n.path.join("."), Type)],
        ItemKind::Trait(t) => vec![(t.path.join("."), Type)],
        ItemKind::Const(c) => vec![(c.path.join("."), Value)],
        ItemKind::Lazy(l) => vec![(l.path.join("."), Callable)],
        ItemKind::Test(t) => vec![(t.path.join("."), Value)],
        ItemKind::Impl(_) | ItemKind::Inst(_) => vec![],
        ItemKind::Extern(e) => e
            .items
            .iter()
            .map(|x| match x {
                XItem::Fn { name, .. } => (name.clone(), Callable),
                XItem::Type { name, .. } => (name.clone(), Type),
                XItem::Static { name, .. } => (name.clone(), Value),
            })
            .collect(),
    }
}

fn key(it: &Item) -> String {
    match &it.kind {
        ItemKind::Impl(i) => format!(
            "impl {} for {}",
            printer::ty(&Type::Named(i.trait_.clone())),
            printer::ty(&i.for_ty)
        ),
        ItemKind::Extern(e) => format!("extern {}", e.lib),
        _ => defines(it)
            .into_iter()
            .map(|(name, _)| name)
            .collect::<Vec<_>>()
            .join(","),
    }
}

/// Tarjan's algorithm; components come out dependencies first.
fn sccs(canon: &[Canon]) -> Vec<Vec<usize>> {
    let n = canon.len();
    let mut index = vec![None; n];
    let mut low = vec![0; n];
    let mut on = vec![false; n];
    let mut stack = Vec::new();
    let mut frames = Vec::new();
    let mut next = 0;
    let mut out = Vec::new();
    for root in 0..n {
        if index[root].is_some() {
            continue;
        }
        frames.push((root, 0));
        while let Some((v, edge)) = frames.last_mut() {
            let v = *v;
            if index[v].is_none() {
                index[v] = Some(next);
                low[v] = next;
                next += 1;
                stack.push(v);
                on[v] = true;
            }
            if let Some(&w) = canon[v].refs.get(*edge) {
                *edge += 1;
                match index[w] {
                    None => frames.push((w, 0)),
                    Some(iw) if on[w] => low[v] = low[v].min(iw),
                    Some(_) => {}
                }
                continue;
            }
            if Some(low[v]) == index[v] {
                let mut component = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on[w] = false;
                    component.push(w);
                    if w == v {
                        break;
                    }
                }
                out.push(component);
            }
            frames.pop();
            if let Some(&(parent, _)) = frames.last() {
                low[parent] = low[parent].min(low[v]);
            }
        }
    }
    out
}

struct Canon {
    text: String,
    refs: Vec<usize>,
    names: Vec<Name>,
}

/// `variants` holds the variants the module can name, with fields or without
/// ([`crate::bindings::variants`]): a pattern that names one tests for that variant, which keeps
/// its name (R519), and binds nothing.
fn canonical(
    it: &Item,
    keys: &HashMap<String, Declarations>,
    module: &[Name],
    variants: &HashSet<Name>,
) -> Canon {
    let mut it = it.clone();
    // Docstrings are trivia (16.5).
    it.attrs.retain(|a| a.name != "doc");
    let mut cx = Cx {
        keys,
        module,
        scopes: vec![HashMap::new()],
        labels: vec![HashMap::new()],
        names: Vec::new(),
        refs: Vec::new(),
        keep_locals: false,
        variants,
        renames: &HashMap::new(),
    };
    cx.item(&mut it);
    let mut refs = cx.refs;
    refs.sort_unstable();
    refs.dedup();
    let text = printer::item(&it);
    let text = if text.contains(WRITTEN_MARKER.0) {
        // The walk has now assigned all positional identities. Keep a written
        // reference tagged only when its spelling is also a positional index.
        replace_markers(&text, WRITTEN_MARKER, |i| {
            (i >= cx.names.len()).then(|| format!("%{i}"))
        })
    } else {
        text
    };
    Canon {
        text,
        refs,
        names: cx.names,
    }
}

/// Rename the bindings a closure captures and their uses, respecting inner shadowing. `variants`
/// holds the module's variants ([`crate::bindings::variants`]): a pattern that names one binds
/// nothing, so it hides no capture.
pub fn rename_captures(c: &mut Closure, names: HashMap<Name, Name>, variants: &HashSet<Name>) {
    let mut cx = Cx {
        keys: &HashMap::new(),
        module: &[],
        scopes: vec![
            names
                .into_iter()
                .map(|(from, to)| (from, Binding::Renamed(to)))
                .collect(),
        ],
        labels: vec![HashMap::new()],
        names: Vec::new(),
        refs: Vec::new(),
        keep_locals: true,
        variants,
        renames: &HashMap::new(),
    };
    cx.closure(c);
}

/// Renames the binders of `body` at the addresses `renames` keys to the names it gives, with each
/// use of one in its scope, respecting inner shadowing; every other name keeps its spelling.
/// `params` are the parameters the body sees, which keep theirs. `variants` holds the module's
/// variants ([`crate::bindings::variants`]): a `match` pattern that names one, where it is not a
/// binder `renames` names, binds nothing and so hides nothing.
pub fn rename_binders(
    params: &[Param],
    body: &mut Block,
    renames: &HashMap<*const Name, Name>,
    variants: &HashSet<Name>,
) {
    let kept = params.iter().map(|p| {
        let (Param::Value { name, .. } | Param::Cap { name, .. }) = p;
        (name.clone(), Binding::Written)
    });
    let mut cx = Cx {
        keys: &HashMap::new(),
        module: &[],
        scopes: vec![kept.collect()],
        labels: vec![HashMap::new()],
        names: Vec::new(),
        refs: Vec::new(),
        keep_locals: true,
        variants,
        renames,
    };
    cx.block(body);
}

#[derive(Clone)]
enum Binding {
    Written,
    Local(usize),
    /// A capture renamed by [`rename_captures`].
    Renamed(Name),
}

impl Binding {
    fn spelling(self, written: &str) -> String {
        match self {
            Self::Local(index) => format!("%{index}"),
            Self::Renamed(to) => to,
            // Keep the declaration's original spelling. For a reference, defer
            // the choice to escape until we know all the item's local identities.
            Self::Written => positional_index(written)
                .map_or_else(|| written.to_owned(), |i| marker(WRITTEN_MARKER, i)),
        }
    }
}

fn positional_index(name: &str) -> Option<usize> {
    let digits = name.strip_prefix('%')?;
    let i: usize = digits.parse().ok()?;
    // Rust parsing also accepts leading zeroes and a leading plus.
    (i.to_string() == digits).then_some(i)
}

/// Renames locals by binding order and marks references to items of the module.
struct Cx<'a> {
    keys: &'a HashMap<String, Declarations>,
    module: &'a [Name],
    /// Written name to binding identity; named declarations retain their spelling.
    scopes: Vec<HashMap<Name, Binding>>,
    labels: Vec<HashMap<Name, Name>>,
    names: Vec<Name>,
    refs: Vec<usize>,
    /// Rename only the bindings in `scopes` and keep every other name as written
    /// ([`rename_captures`]).
    keep_locals: bool,
    /// The variants, which a pattern names without binding them
    /// ([`crate::bindings::variants`]).
    variants: &'a HashSet<Name>,
    /// The binders to rename, by address, with their new names ([`rename_binders`]).
    renames: &'a HashMap<*const Name, Name>,
}

impl Cx<'_> {
    fn fresh(&mut self, written: &Name) -> Binding {
        let n = Binding::Local(self.names.len());
        self.names.push(written.clone());
        n
    }

    fn bind(&mut self, n: &mut Name) {
        if let Some(to) = self.renames.get(&std::ptr::from_ref(n)).cloned() {
            let scope = self.scopes.last_mut().expect("a scope");
            scope.insert(n.clone(), Binding::Renamed(to.clone()));
            *n = to;
            return;
        }
        if self.keep_locals {
            return self.keep(n);
        }
        let new = self.fresh(n);
        self.scopes
            .last_mut()
            .expect("a scope")
            .insert(n.clone(), new.clone());
        *n = new.spelling(n);
    }

    /// Whether `n`, a binder, is one [`rename_binders`] renames.
    fn renamed(&self, n: &Name) -> bool {
        self.renames.contains_key(&std::ptr::from_ref(n))
    }

    fn keep(&mut self, n: &Name) {
        self.scopes
            .last_mut()
            .expect("a scope")
            .insert(n.clone(), Binding::Written);
    }

    fn local(&self, n: &str) -> Option<Binding> {
        self.scopes.iter().rev().find_map(|s| s.get(n).cloned())
    }

    fn scoped<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        self.scopes.push(HashMap::new());
        self.labels.push(HashMap::new());
        let r = f(self);
        self.scopes.pop();
        self.labels.pop();
        r
    }

    /// A name used as a value: a local, or a reference to an item.
    fn name(&mut self, n: &mut Name) {
        if let Some(l) = self.local(n) {
            if !(self.keep_locals && matches!(l, Binding::Written)) {
                *n = l.spelling(n);
            }
        } else if let Some(i) = self
            .keys
            .get(n.as_str())
            .and_then(|d| d.resolve(&[Namespace::Value, Namespace::Callable]))
        {
            self.refs.push(i);
            *n = marker(ITEM_MARKER, i);
        }
    }

    /// A path to an item, a variant or a member of one; the longest prefix naming an item of
    /// this module is replaced by its marker.
    fn path(&mut self, p: &mut Path, space: Namespace) {
        if self.keep_locals && matches!(space, Namespace::Type) {
            return;
        }
        if p.len() == 1 && self.local(&p[0]).is_some() {
            return self.name(&mut p[0]);
        }
        if p.len() > self.module.len() && p.starts_with(self.module) {
            p.drain(..self.module.len());
        }
        for k in (1..=p.len()).rev() {
            let priorities: &[Namespace] = match (space, k < p.len()) {
                (Namespace::Callable, true) => &[Namespace::Type, Namespace::Callable],
                (Namespace::Value, true) => &[Namespace::Type, Namespace::Value],
                (Namespace::Callable, false) => &[Namespace::Callable],
                (Namespace::Type, _) => &[Namespace::Type],
                (Namespace::Value, false) => &[Namespace::Value],
            };
            if let Some(i) = self
                .keys
                .get(&p[..k].join("."))
                .and_then(|d| d.resolve(priorities))
            {
                self.refs.push(i);
                p.splice(..k, [marker(ITEM_MARKER, i)]);
                return;
            }
        }
    }

    fn item(&mut self, it: &mut Item) {
        for a in &mut it.attrs {
            for arg in a.args.iter_mut().flatten() {
                self.const_val(&mut arg.value);
            }
        }
        match &mut it.kind {
            ItemKind::Fn(f) | ItemKind::Gen(f) => self.func(f),
            ItemKind::Inst(i) => self.func(&mut i.def),
            ItemKind::Record(r) => self.scoped(|cx| {
                cx.tparams(&mut r.tparams);
                cx.fields(&mut r.fields);
            }),
            ItemKind::Sum(s) => self.scoped(|cx| {
                cx.tparams(&mut s.tparams);
                for v in &mut s.variants {
                    cx.fields(v.fields.iter_mut().flatten());
                }
            }),
            ItemKind::Newtype(n) => self.scoped(|cx| {
                cx.tparams(&mut n.tparams);
                cx.ty(&mut n.ty);
                if let Some(e) = &mut n.pred {
                    cx.expr(e);
                }
            }),
            ItemKind::Trait(t) => self.scoped(|cx| {
                cx.tparams(&mut t.tparams);
                t.supers.iter_mut().for_each(|b| cx.named(b));
                for a in &t.assoc {
                    cx.keep(a);
                }
                cx.keep(&"Self".to_owned());
                t.sigs.iter_mut().for_each(|f| cx.func(f));
                t.derived.iter_mut().flatten().for_each(|f| cx.func(f));
            }),
            ItemKind::Impl(i) => self.scoped(|cx| {
                cx.tparams(&mut i.tparams);
                cx.path(&mut i.trait_.path, Namespace::Type);
                cx.targs(&mut i.trait_.args);
                cx.ty(&mut i.for_ty);
                for (n, t) in &mut i.assoc {
                    cx.keep(n);
                    cx.ty(t);
                }
                i.fns.iter_mut().for_each(|f| cx.func(f));
            }),
            ItemKind::Const(c) => {
                self.ty(&mut c.ty);
                self.const_val(&mut c.value);
            }
            ItemKind::Lazy(l) => {
                self.ty(&mut l.ty);
                self.path(&mut l.init, Namespace::Callable);
            }
            ItemKind::Test(t) => self.scoped(|cx| cx.block(&mut t.body)),
            ItemKind::Extern(e) => {
                for x in &mut e.items {
                    match x {
                        XItem::Fn { params, ret, .. } => {
                            for p in params {
                                match p {
                                    XParam::Value { ty, .. } | XParam::Count { ty, .. } => {
                                        self.ty(ty)
                                    }
                                    XParam::Callback { ty, .. } => self.fn_type(ty),
                                }
                            }
                            self.ty(ret);
                        }
                        XItem::Type { drop, .. } => self.path(drop, Namespace::Callable),
                        XItem::Static { ty, .. } => self.ty(ty),
                    }
                }
            }
        }
    }

    fn func(&mut self, f: &mut FnDef) {
        self.scoped(|cx| {
            cx.tparams(&mut f.tparams);
            for p in &mut f.params {
                match p {
                    Param::Value { name, ty, .. } => {
                        cx.ty(ty);
                        cx.keep(name);
                    }
                    Param::Cap { name, ty } => {
                        cx.named(ty);
                        cx.keep(name);
                    }
                }
            }
            cx.ty(&mut f.ret);
            for n in &mut f.from {
                cx.name(n);
            }
            if let Some(t) = &mut f.fail {
                cx.ty(t);
            }
            for c in &mut f.contracts {
                match c {
                    Contract::Requires(e) | Contract::Ensures(e) | Contract::Example(e, _) => {
                        cx.expr(e)
                    }
                    Contract::Decreases(es) => es.iter_mut().for_each(|e| cx.expr(e)),
                    Contract::Cost { steps, alloc } => {
                        steps.iter_mut().chain(alloc).for_each(|e| cx.expr(e))
                    }
                }
            }
            if let Some(b) = &mut f.body {
                cx.block(b);
            }
        })
    }

    fn tparams(&mut self, ps: &mut [TParam]) {
        for p in ps.iter() {
            self.keep(&p.name);
        }
        for p in ps {
            p.bounds.iter_mut().for_each(|b| self.named(b));
        }
    }

    fn fields<'f>(&mut self, fs: impl IntoIterator<Item = &'f mut Field>) {
        for f in fs {
            self.ty(&mut f.ty);
            if let Some(v) = &mut f.default {
                self.const_val(v);
            }
        }
    }

    fn const_val(&mut self, c: &mut ConstVal) {
        match c {
            ConstVal::Lit(_) => {}
            ConstVal::Path { path, fields } => {
                let space = if fields.is_some() {
                    Namespace::Type
                } else {
                    Namespace::Value
                };
                self.path(path, space);
                for (_, v) in fields.iter_mut().flatten() {
                    self.const_val(v);
                }
            }
            ConstVal::List(vs) | ConstVal::Tuple(vs) => {
                vs.iter_mut().for_each(|v| self.const_val(v))
            }
            ConstVal::Call(path, args) => {
                self.path(path, Namespace::Callable);
                args.iter_mut().for_each(|a| self.const_val(&mut a.value))
            }
        }
    }

    fn named(&mut self, n: &mut Named) {
        self.path(&mut n.path, Namespace::Type);
        self.targs(&mut n.args);
    }

    fn targs(&mut self, args: &mut [TArg]) {
        for a in args {
            if let TArg::Type(t) = a {
                self.ty(t);
            }
        }
    }

    fn fn_type(&mut self, f: &mut FnType) {
        f.params.iter_mut().for_each(|(_, t)| self.ty(t));
        self.ty(&mut f.ret);
        if let Some(t) = &mut f.fail {
            self.ty(t);
        }
    }

    fn ty(&mut self, t: &mut Type) {
        match t {
            Type::Named(n) | Type::Dyn(n) => self.named(n),
            Type::Tuple(ts) | Type::Union(ts) => ts.iter_mut().for_each(|t| self.ty(t)),
            Type::Fn(f) => self.fn_type(f),
            Type::Refined { name, ty, pred } => {
                self.ty(ty);
                self.scoped(|cx| {
                    cx.bind(name);
                    cx.expr(pred);
                });
            }
        }
    }

    fn atom(&mut self, a: &mut Atom) {
        if let Atom::Name(n, _) = a {
            self.name(n);
        }
    }

    fn expr(&mut self, e: &mut Expr) {
        match e {
            Expr::Atom(a) => self.atom(a),
            Expr::Call(c) => self.call(c),
        }
    }

    fn call(&mut self, c: &mut Call) {
        self.path(&mut c.path, Namespace::Callable);
        self.targs(&mut c.targs);
        for a in &mut c.args {
            match a {
                Arg::Value(_, a, _) => self.atom(a),
                Arg::Place(p, _) => self.place(p),
                Arg::Cap(n, _) if n.starts_with('%') => {
                    if let Some(binding) = self.local(n)
                        && !(self.keep_locals && matches!(binding, Binding::Written))
                    {
                        *n = binding.spelling(n);
                    }
                }
                Arg::Cap(..) => {}
            }
        }
    }

    fn place(&mut self, p: &mut Place) {
        self.name(&mut p.root);
        for pr in &mut p.projs {
            if let Some(a) = pr.operand_mut() {
                self.atom(a);
            }
            if let Proj::Entry(_, t) = pr {
                self.ty(t);
            }
        }
    }

    fn ctor(&mut self, c: &mut Ctor) {
        match c {
            Ctor::Named {
                path,
                targs,
                fields,
            } => {
                self.path(path, Namespace::Type);
                self.targs(targs);
                fields.iter_mut().for_each(|(_, a)| self.atom(a));
            }
            Ctor::Tuple(atoms) => atoms.iter_mut().for_each(|a| self.atom(a)),
        }
    }

    fn rhs(&mut self, r: &mut Rhs) {
        match r {
            Rhs::Atom(a) => self.atom(a),
            Rhs::Call(c) | Rhs::Try(c) => self.call(c),
            Rhs::Propagate { call, via, drops } => {
                self.call(call);
                if let Some(p) = via {
                    self.path(p, Namespace::Callable);
                }
                drops.iter_mut().for_each(|d| self.dropped(d));
            }
            Rhs::Ctor(c) => self.ctor(c),
            Rhs::Proj(p)
            | Rhs::Copy(p)
            | Rhs::Move(p)
            | Rhs::Dyn { place: p, .. }
            | Rhs::Widen { place: p, .. } => self.place(p),
            Rhs::Closure(c) => self.closure(c),
        }
    }

    fn dropped(&mut self, d: &mut Dropped) {
        self.name(&mut d.name);
        self.parts(&mut d.except);
    }

    fn parts(&mut self, ps: &mut [Part]) {
        let flags = ps.iter_mut().filter_map(|p| p.flag.as_mut());
        flags.for_each(|f| self.name(f));
    }

    fn closure(&mut self, c: &mut Closure) {
        for (_, n, _) in &mut c.captures {
            self.name(n);
        }
        self.scoped(|cx| {
            for p in &mut c.params {
                cx.param(p);
            }
            cx.ty(&mut c.ret);
            if let Some(t) = &mut c.fail {
                cx.ty(t);
            }
            cx.block(&mut c.body);
        });
    }

    /// A closure or join-point parameter: a local.
    fn param(&mut self, p: &mut Param) {
        match p {
            Param::Value { name, ty, .. } => {
                self.ty(ty);
                self.bind(name);
            }
            Param::Cap { name, ty } => {
                self.named(ty);
                self.keep(name);
            }
        }
    }

    /// Binds the names of pattern `p`, which stands at `site`. A name of a variant, with fields or
    /// without, binds nothing where [`Site::binds`] says so: it names the variant and keeps its
    /// spelling.
    fn pat(&mut self, p: &mut Pat, site: Site) {
        let part = Site::Test;
        match p {
            Pat::Wild | Pat::Lit(_) | Pat::Range(..) => {}
            Pat::Bind(n) if !self.renamed(n) && !site.binds(|| self.variants.contains(n)) => {}
            Pat::Bind(n) => self.bind(n),
            Pat::Ctor { path, fields } => {
                self.path(path, Namespace::Type);
                for (_, p) in fields.iter_mut().flat_map(|(fs, _)| fs.iter_mut()) {
                    self.pat(p, part);
                }
            }
            Pat::Tuple(ps) => ps.iter_mut().for_each(|p| self.pat(p, part)),
            // Every alternative binds the same names; they get the first alternative's numbers.
            Pat::Or(ps) => {
                let Some((first, rest)) = ps.split_first_mut() else {
                    return;
                };
                self.pat(first, part);
                for p in rest {
                    self.rename_bound(p);
                }
            }
            Pat::Slice { elems, rest } => {
                elems.iter_mut().for_each(|p| self.pat(p, part));
                if let Some(Some(n)) = rest {
                    self.bind(n);
                }
            }
        }
    }

    /// Renames the bindings of a later or-pattern alternative to the numbers already given.
    fn rename_bound(&mut self, p: &mut Pat) {
        match p {
            Pat::Bind(n) if self.renamed(n) => self.bind(n),
            Pat::Bind(n) if !Site::Test.binds(|| self.variants.contains(n)) => {}
            Pat::Bind(n) => self.name(n),
            Pat::Ctor { path, fields } => {
                self.path(path, Namespace::Type);
                for (_, p) in fields.iter_mut().flat_map(|(fs, _)| fs.iter_mut()) {
                    self.rename_bound(p);
                }
            }
            Pat::Tuple(ps) | Pat::Or(ps) => ps.iter_mut().for_each(|p| self.rename_bound(p)),
            Pat::Slice { elems, rest } => {
                elems.iter_mut().for_each(|p| self.rename_bound(p));
                if let Some(Some(n)) = rest {
                    self.name(n);
                }
            }
            Pat::Wild | Pat::Lit(_) | Pat::Range(..) => {}
        }
    }

    fn label(&mut self, n: &mut Name) {
        if let Some(l) = self.labels.iter().rev().find_map(|s| s.get(n.as_str())) {
            *n = l.clone();
        }
    }

    fn block(&mut self, b: &mut Block) {
        let outer = self.scopes.len();
        let mut block = b;
        loop {
            self.scopes.push(HashMap::new());
            self.labels.push(HashMap::new());
            let Some((last, prefix)) = block.stmts.split_last_mut() else {
                break;
            };
            prefix.iter_mut().for_each(|s| self.stmt(s));
            if !matches!(last.kind, StmtKind::If { els: Some(_), .. }) {
                self.stmt(last);
                break;
            }
            let StmtKind::If {
                cond,
                then,
                els: Some(next),
            } = &mut last.kind
            else {
                unreachable!("checked for a tail if with an else block");
            };
            self.atom(cond);
            self.block(then);
            block = next;
        }
        self.scopes.truncate(outer);
        self.labels.truncate(outer);
    }

    fn stmt(&mut self, s: &mut Stmt) {
        match &mut s.kind {
            StmtKind::Let { pat, ty, rhs, .. } => {
                self.ty(ty);
                self.rhs(rhs);
                self.pat(pat, Site::Let);
            }
            StmtKind::Assign {
                place, moved, rhs, ..
            } => {
                self.rhs(rhs);
                self.place(place);
                self.parts(moved);
            }
            StmtKind::If { cond, then, els } | StmtKind::ComptimeIf { cond, then, els } => {
                self.atom(cond);
                self.block(then);
                if let Some(b) = els {
                    self.block(b);
                }
            }
            StmtKind::Match { scrutinee, arms } => {
                self.atom(scrutinee);
                for (p, b) in arms {
                    self.scoped(|cx| {
                        cx.pat(p, Site::Test);
                        cx.block(b);
                    });
                }
            }
            StmtKind::Loop {
                label,
                invariants,
                decreases,
                body,
            } => self.scoped(|cx| {
                let new = if cx.keep_locals {
                    label.clone()
                } else {
                    cx.fresh(label).spelling(label)
                };
                cx.labels
                    .last_mut()
                    .expect("a scope")
                    .insert(label.clone(), new.clone());
                *label = new;
                invariants.iter_mut().for_each(|e| cx.expr(e));
                decreases.iter_mut().for_each(|e| cx.expr(e));
                cx.block(body);
            }),
            StmtKind::Break { label, value } => {
                self.label(label);
                if let Some(a) = value {
                    self.atom(a);
                }
            }
            StmtKind::Continue { label } => self.label(label),
            StmtKind::Jp { name, params, body } => {
                self.bind(name);
                self.scoped(|cx| {
                    params.iter_mut().for_each(|p| cx.param(p));
                    cx.block(body);
                });
            }
            StmtKind::Jump { name, args } => {
                self.name(name);
                args.iter_mut().for_each(|a| self.atom(a));
            }
            StmtKind::Ret(a) | StmtKind::Fail(a) | StmtKind::Yield(a) => self.atom(a),
            StmtKind::Become(c) => self.call(c),
            StmtKind::With {
                name,
                handler,
                body,
                ..
            } => {
                self.atom(handler);
                self.scoped(|cx| {
                    cx.keep(name);
                    cx.block(body);
                });
            }
            StmtKind::Deadline { at, body, .. } => {
                self.atom(at);
                self.block(body);
            }
            StmtKind::Par { blocks, .. } => blocks.iter_mut().for_each(|b| self.block(b)),
            StmtKind::ComptimeFor {
                name,
                ty,
                iter,
                body,
            } => {
                self.ty(ty);
                self.atom(iter);
                self.scoped(|cx| {
                    cx.bind(name);
                    cx.block(body);
                });
            }
            StmtKind::Assert(e) => self.expr(e),
            StmtKind::Unreachable => {}
            StmtKind::Unsafe(b) => self.block(b),
            StmtKind::Asm { operands, .. } => {
                for o in operands {
                    if let AsmOperand::Reg { value, .. } = o {
                        self.atom(value);
                    }
                }
            }
            StmtKind::Drop(d) => self.dropped(d),
            StmtKind::Reuse { name, ctor } => {
                self.name(name);
                self.ctor(ctor);
            }
            StmtKind::Rhs(r) => self.rhs(r),
        }
    }
}

#[cfg(test)]
mod selftest {
    use super::*;

    fn hashes(src: &str) -> Vec<(String, String, String)> {
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        hash_module(&m.unwrap())
            .unwrap()
            .into_iter()
            .map(|h| (h.key, h.salted.to_string(), h.identity.to_string()))
            .collect()
    }

    fn sorted(src: &str) -> Vec<(String, String, String)> {
        let mut h = hashes(src);
        h.sort();
        h
    }

    const BASE: &str = "module m

fn sq(let x: i64) -> i64 {
    let y: i64 = mul_i64(let x, let x)
    ret y
}

fn main(cap io: Io) -> Unit {
    let a: i64 = sq(let 3)
    ret ()
}
";

    #[test]
    fn long_else_spine_preserves_canonical_hash() {
        let src = "module m\nfn f() -> Unit {\n    ret ()\n}\n";
        let mut module = crate::parse("m.yir", src).0.unwrap();
        let item = &mut module.items[0];
        let span = item.span;
        let ItemKind::Fn(f) = &mut item.kind else {
            unreachable!()
        };
        let mut body = f.body.take().unwrap();
        let arms = 64;
        for _ in 0..arms {
            body = Block {
                stmts: vec![Stmt {
                    kind: StmtKind::If {
                        cond: Atom::Lit(Literal::Bool(true), span),
                        then: Block { stmts: Vec::new() },
                        els: Some(body),
                    },
                    span,
                }],
            };
        }
        f.body = Some(body);
        let mut expected = String::from("fn f() -> Unit {\n");
        for i in 1..=arms {
            let indent = "    ".repeat(i);
            expected.push_str(&format!("{indent}if true {{\n{indent}}} else {{\n"));
        }
        expected.push_str(&format!("{}ret ()\n", "    ".repeat(arms + 1)));
        for i in (0..=arms).rev() {
            expected.push_str(&format!("{}}}\n", "    ".repeat(i)));
        }
        let hashed = hash_module(&module).unwrap();
        assert_eq!(hashed[0].identity.group, digest(&expected, None));
    }

    #[test]
    fn an_examples_panic_kind_and_text_are_in_the_hash() {
        // RFC 0128 D1: the kind and the text are part of the item's hash.
        let f = |end: &str| {
            let src = format!(
                "module m\n\nfn f(let x: i64) -> i64\n    example f(let 0){end}\n{{\n    ret x\n}}\n"
            );
            hashes(&src)
        };
        let (plain, kind, text) = (f(""), f(" panics contract"), f(" panics contract \"x\""));
        assert_ne!(plain, kind);
        assert_ne!(kind, text);
        assert_ne!(kind, f(" panics bounds"));
    }

    #[test]
    fn local_names_do_not_change_hashes() {
        let renamed = BASE
            .replace("let y", "let total")
            .replace("ret y", "ret total");
        assert_eq!(hashes(BASE), hashes(&renamed));
    }

    #[test]
    fn a_binder_renamed_with_its_uses_reads_one_way() {
        let src = "module m

sum S { A, B }

fn f(let o: Option[i64], let s: S) -> i64 {
    let A: i64 = 1
    match s {
        A => {
            ret A
        }
        B => {}
    }
    match o {
        Some { value: A } => {
            ret A
        }
        None => {}
    }
    ret A
}
";
        let mut m = crate::parse("t.yir", src).0.unwrap();
        let ItemKind::Fn(f) = &m.items[1].kind else {
            unreachable!()
        };
        let body = f.body.as_ref().unwrap();
        // The `let` and the `Some` field bind `A`; the arm on `S` names the variant.
        let found = crate::bindings::binders(&m, &f.params, body);
        let renames: HashMap<*const Name, Name> = (found.into_iter())
            .filter(|(_, n)| n == "A")
            .map(|(at, _)| (at, "_A".to_owned()))
            .collect();
        assert_eq!(renames.len(), 2);
        let units = HashSet::from(["A".to_owned(), "B".to_owned()]);
        let ItemKind::Fn(f) = &mut m.items[1].kind else {
            unreachable!()
        };
        let body = f.body.as_mut().unwrap();
        rename_binders(&f.params, body, &renames, &units);
        let text = printer::item(&m.items[1]);
        for line in [
            "let _A: i64 = 1",
            "        A => {\n            ret _A",
            "Some { value: _A } => {\n            ret _A",
            "    ret _A\n}",
        ] {
            assert!(text.contains(line), "{line:?} in {text}");
        }
        // Locals are hashed by binding order, so the new name is no part of the hash: the same
        // body written with `_A` from the start hashes the same.
        let after = hash_module(&m).unwrap();
        let written = src
            .replace("let A:", "let _A:")
            .replace("ret A", "ret _A")
            .replace("value: A", "value: _A");
        let written = hash_module(&crate::parse("t.yir", &written).0.unwrap()).unwrap();
        assert_eq!(after[1].identity, written[1].identity);
        assert_eq!(after[1].names[0], "_A");
    }

    #[test]
    fn parameter_names_change_hashes() {
        let renamed = BASE.replace("let x: i64) -> i64", "let z: i64) -> i64");
        let renamed = renamed.replace("let x, let x", "let z, let z");
        assert_ne!(hashes(BASE)[0], hashes(&renamed)[0]);
    }

    #[test]
    fn item_order_and_comments_do_not_change_hashes() {
        let (head, rest) = BASE.split_once("\n\n").unwrap();
        let (sq, main) = rest.split_once("\n\n").unwrap();
        let swapped = format!("{head}\n\n{main}\n-- a comment\n\n{sq}");
        assert_eq!(sorted(BASE), sorted(&swapped));
    }

    #[test]
    fn a_body_change_reaches_its_callers() {
        let changed = BASE.replace("mul_i64", "add_i64");
        let (a, b) = (hashes(BASE), hashes(&changed));
        assert_ne!(a[0], b[0]);
        assert_ne!(a[1], b[1], "main names sq by its hash");
    }

    #[test]
    fn callable_and_type_declarations_keep_separate_identities() {
        let src = "module m

fn Entry() -> i64 {
    ret 1
}

record Entry { value: i64 }

fn read() -> i64 {
    let result: i64 = Entry()
    ret result
}

fn field(let entry: Entry) -> i64 {
    ret 0
}
";
        let (m, diags) = crate::parse("t.yir", src);
        assert!(diags.is_empty(), "{diags:?}");
        let mut m = m.unwrap();
        let before = hash_module(&m).unwrap();
        assert_ne!(before[0].review_key(), before[1].review_key());
        assert_eq!(before[2].refs, [0]);
        assert_eq!(before[3].refs, [1]);
        m.items.swap(0, 1);
        let reordered = hash_module(&m).unwrap();
        assert_eq!(before[2].identity, reordered[2].identity);
        assert_eq!(before[3].identity, reordered[3].identity);
        let edited = hashes(&src.replace("ret 1", "ret 2"));
        assert_ne!(before[2].identity.to_string(), edited[2].2);
        assert_eq!(before[3].identity.to_string(), edited[3].2);
    }

    #[test]
    fn written_binding_and_local_identities_are_distinct() {
        let src = "module m

fn sample(let input: i64) -> i64 {
    let result: i64 = 42
    ret result
}
";
        let (m, diags) = crate::parse("t.yir", src);
        assert!(diags.is_empty(), "{diags:?}");
        let mut m = m.unwrap();
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            panic!("expected a function");
        };
        // Lowered Yan can carry quoted names that the Core text reader cannot spell.
        let Param::Value { name, .. } = &mut f.params[0] else {
            panic!("expected a value parameter");
        };
        *name = "%0".into();
        let st = f.body.as_mut().unwrap().stmts.last_mut().unwrap();
        let StmtKind::Ret(Atom::Name(name, _)) = &mut st.kind else {
            panic!("expected a reference");
        };
        *name = "%0".into();
        let from_parameter = hash_module(&m).unwrap();
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            unreachable!();
        };
        let StmtKind::Ret(Atom::Name(name, _)) = &mut f.body.as_mut().unwrap().stmts[1].kind else {
            unreachable!();
        };
        *name = "result".into();
        let from_local = hash_module(&m).unwrap();
        assert_eq!(from_parameter[0].names, from_local[0].names);
        assert_ne!(from_parameter[0].identity, from_local[0].identity);

        // No positional identity shares this written name.
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            unreachable!();
        };
        let Param::Value { name, .. } = &mut f.params[0] else {
            unreachable!();
        };
        *name = "%7".into();
        let StmtKind::Ret(Atom::Name(name, _)) = &mut f.body.as_mut().unwrap().stmts[1].kind else {
            unreachable!();
        };
        *name = "%7".into();
        let expected = "fn sample(let %7: i64) -> i64 {\n    let %0: i64 = 42\n    ret %7\n}\n";
        assert_eq!(
            hash_module(&m).unwrap()[0].identity.group,
            digest(expected, None)
        );
    }

    #[test]
    fn ordinary_canonical_hash_text_is_unchanged() {
        let m = crate::parse("t.yir", BASE).0.unwrap();
        let h = hash_module(&m).unwrap();
        let sq = "fn sq(let x: i64) -> i64 {
    let %0: i64 = mul_i64(let x, let x)
    ret %0
}
";
        let main = |sq_hash| {
            format!(
                "fn main(cap io: Io) -> Unit {{\n    let %0: i64 = {sq_hash}(let 3)\n    ret ()\n}}\n"
            )
        };
        for (salt, sq_hash, main_hash) in [
            (None, h[0].identity, h[1].identity),
            (Some(SALT), h[0].salted, h[1].salted),
        ] {
            assert_eq!(sq_hash.group, digest(sq, salt));
            assert_eq!(main_hash.group, digest(&main(sq_hash), salt));
        }
    }

    #[test]
    fn salted_and_identity_hashes_differ() {
        let h = &hashes(BASE)[0];
        assert_ne!(h.1, h.2);
        let m = crate::parse("t.yir", BASE).0.unwrap();
        let other = hash_module_salted(&m, "yan 99.0.0").unwrap();
        assert_eq!(other[0].identity.to_string(), h.2);
        assert_ne!(other[0].salted.to_string(), h.1);
    }

    const MUTUAL: &str = "module m

fn even(let n: i64) -> bool {
    let z: bool = eq_i64(let n, let 0)
    if z {
        ret true
    }
    let k: i64 = sub_i64(let n, let 1)
    let r: bool = odd(let k)
    ret r
}

fn odd(let n: i64) -> bool {
    let z: bool = eq_i64(let n, let 0)
    if z {
        ret false
    }
    let k: i64 = sub_i64(let n, let 1)
    let r: bool = even(let k)
    ret r
}
";

    #[test]
    fn recursive_items_hash_as_one_group() {
        let h = hashes(MUTUAL);
        let (g0, i0) = h[0].1.split_once('.').unwrap();
        let (g1, i1) = h[1].1.split_once('.').unwrap();
        assert_eq!(g0, g1);
        assert_ne!(i0, i1);
        let (head, rest) = MUTUAL.split_once("\n\n").unwrap();
        let (even, odd) = rest.split_once("\n\n").unwrap();
        assert_eq!(sorted(MUTUAL), sorted(&format!("{head}\n\n{odd}\n{even}")));
    }

    #[test]
    fn the_name_table_keeps_written_names() {
        let (m, _) = crate::parse("t.yir", BASE);
        let h = hash_module(&m.unwrap()).unwrap();
        assert_eq!(h[0].names, ["y"]);
        assert_eq!(h[1].names, ["a"]);
    }
}

#[cfg(test)]
mod resource_tests {
    use super::*;

    #[test]
    fn dependency_walk_keeps_dependency_order_on_a_long_chain() {
        let n = 10_000;
        let canon: Vec<_> = (0..n)
            .map(|i| Canon {
                text: String::new(),
                refs: (i + 1..n.min(i + 2)).collect(),
                names: Vec::new(),
            })
            .collect();
        assert!(
            sccs(&canon)
                .iter()
                .eq((0..n).rev().map(|i| vec![i]).collect::<Vec<_>>().iter())
        );
    }

    #[test]
    fn recursive_group_uses_sorted_positions_in_both_digests() {
        let src = "module m
fn b() -> i64 {
    let v: i64 = a()
    ret v
}
fn a() -> i64 {
    let v: i64 = b()
    ret v
}
";
        let (module, errors) = crate::parser::parse("m.yir", src);
        assert!(errors.is_empty(), "{errors:?}");
        let hashes = hash_module_salted(&module.unwrap(), "test").unwrap();
        assert_eq!(hashes[0].identity.index, Some(1));
        assert_eq!(hashes[1].identity.index, Some(0));
        assert_eq!(hashes[0].identity.group, hashes[1].identity.group);
        assert_eq!(hashes[0].salted.group, hashes[1].salted.group);
        assert_eq!(
            hashes[0].identity.group.to_hex().as_str(),
            "a4477d39804138be3172e1d7a541a84e814f7e38417535f7ccabd3ba6b0e0c7d"
        );
        assert_eq!(
            hashes[0].salted.group.to_hex().as_str(),
            "3061803f5e258418d4628009b99700351ed8c232622fca7b6567af36009fa647"
        );
    }
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[test]
    fn a_variant_pattern_does_not_hide_a_renamed_capture() {
        let src = "module t\nsum S { A, B }\nfn g(let s: S, let A: bool) -> Unit {\n    \
            let f: Fn() -> i64 = fn [let A let s]() -> i64 {\n        match s {\n            \
            A => {\n                if A { ret 1 }\n                ret 2\n            }\n            \
            B => {\n                ret 0\n            }\n        }\n    }\n    ret ()\n}\n";
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let ItemKind::Fn(f) = &m.items[1].kind else {
            unreachable!("the second item is `g`")
        };
        let StmtKind::Let {
            rhs: Rhs::Closure(c),
            ..
        } = &f.body.as_ref().expect("a body").stmts[0].kind
        else {
            unreachable!("`g` binds a closure first")
        };
        let mut c = c.clone();
        let names = HashMap::from([("A".to_owned(), "_capture0".to_owned())]);
        rename_captures(
            &mut c,
            names,
            &HashSet::from(["A".to_owned(), "B".to_owned()]),
        );
        let StmtKind::Match { arms, .. } = &c.body.stmts[0].kind else {
            unreachable!("the closure matches first")
        };
        assert_eq!(arms[0].0, Pat::Bind("A".into()));
        let StmtKind::If { cond, .. } = &arms[0].1.stmts[0].kind else {
            unreachable!("the arm tests first")
        };
        assert!(
            matches!(cond, Atom::Name(n, _) if n == "_capture0"),
            "{cond:?}"
        );
    }
}

#[cfg(test)]
mod let_capture_tests {
    use super::*;

    /// A `let` binds its name even where a variant without fields has it, so it hides the
    /// capture of that name from the statements after it.
    #[test]
    fn a_let_of_a_variant_name_hides_the_renamed_capture() {
        let src = "module t\nsum S { A, B }\nfn g(let A: i64) -> Unit {\n    \
            let f: Fn() -> i64 = fn [let A]() -> i64 {\n        let x: i64 = A\n        \
            let A: i64 = 2\n        ret A\n    }\n    ret ()\n}\n";
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        let ItemKind::Fn(f) = &m.items[1].kind else {
            unreachable!("the second item is `g`")
        };
        let StmtKind::Let {
            rhs: Rhs::Closure(c),
            ..
        } = &f.body.as_ref().expect("a body").stmts[0].kind
        else {
            unreachable!("`g` binds a closure first")
        };
        let mut c = c.clone();
        let names = HashMap::from([("A".to_owned(), "_capture0".to_owned())]);
        rename_captures(
            &mut c,
            names,
            &HashSet::from(["A".to_owned(), "B".to_owned()]),
        );
        let stmts = &c.body.stmts;
        // Before the `let`, `A` is the capture.
        let StmtKind::Let {
            rhs: Rhs::Atom(Atom::Name(before, _)),
            ..
        } = &stmts[0].kind
        else {
            unreachable!("the closure reads `A` first: {:?}", stmts[0].kind)
        };
        assert_eq!(before, "_capture0");
        let StmtKind::Let { pat, .. } = &stmts[1].kind else {
            unreachable!("then binds `A`")
        };
        assert_eq!(*pat, Pat::Bind("A".into()));
        let StmtKind::Ret(Atom::Name(after, _)) = &stmts[2].kind else {
            unreachable!("then returns")
        };
        assert_eq!(after, "A");
    }
}

#[cfg(test)]
mod depth_tests {
    use super::*;

    #[test]
    fn both_hash_entrypoints_check_recursive_ast_families_before_cloning() {
        fn nested<T>(leaf: T, wrap: impl Fn(T) -> T) -> T {
            (0..crate::depth::MAX_DEPTH).fold(leaf, |node, _| wrap(node))
        }
        let (m, _) = crate::parse("m.yir", "module m\nfn f() -> i64 {\n    ret 0\n}\n");
        let original = m.unwrap();
        let span = original.items[0].span;
        let mut fixtures = Vec::new();

        let mut m = original.clone();
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            unreachable!()
        };
        f.ret = nested(f.ret.clone(), |t| Type::Tuple(vec![t]));
        fixtures.push(m);

        let mut m = original.clone();
        m.items[0].attrs.push(Attr {
            name: "test".into(),
            args: Some(vec![AttrArg {
                name: None,
                value: nested(ConstVal::Lit(Literal::Unit), |v| ConstVal::List(vec![v])),
            }]),
        });
        fixtures.push(m);

        let mut m = original.clone();
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            unreachable!()
        };
        f.body = Some(nested(f.body.take().unwrap(), |body| Block {
            stmts: vec![Stmt {
                kind: StmtKind::Unsafe(body),
                span,
            }],
        }));
        fixtures.push(m);

        let mut m = original;
        let ItemKind::Fn(f) = &mut m.items[0].kind else {
            unreachable!()
        };
        let body = f.body.take().unwrap();
        f.body = Some(Block {
            stmts: vec![Stmt {
                kind: StmtKind::Match {
                    scrutinee: Atom::Lit(Literal::Unit, span),
                    arms: vec![(nested(Pat::Wild, |p| Pat::Tuple(vec![p])), body)],
                },
                span,
            }],
        });
        fixtures.push(m);

        for module in fixtures {
            assert_eq!(hash_module(&module), Err(NestingLimit(span)));
            assert_eq!(hash_module_salted(&module, "salt"), Err(NestingLimit(span)));
        }
    }
}

/// Unit variants in patterns (#4512).
#[cfg(test)]
mod unit_variant_tests {
    use super::*;

    /// `f`'s identity hash in the module `src` declares, after `sum S { A, B, C }`.
    fn identity_of_f(arms: &str) -> ItemHash {
        let src = format!(
            "module m\n\nsum S {{ A, B, C }}\n\nrecord W {{ s: S, n: i64 }}\n\n\
             fn f(let s: S, let w: W, let o: Option[i64]) -> i64 {{\n{arms}}}\n"
        );
        let (m, d) = crate::parse("t.yir", &src);
        assert!(d.is_empty(), "{d:?}");
        let h = hash_module(&m.unwrap()).unwrap();
        h.into_iter().find(|h| h.key == "f").expect("f").identity
    }

    /// A bare name of a variant without fields in a `match` pattern is that variant (R1558),
    /// which keeps its name (R519), not a binder renamed by order: functions that differ only in
    /// which arm returns what hashed alike (#4512).
    #[test]
    fn a_unit_variant_in_a_pattern_is_that_variant() {
        let arms = |p: &str, q: &str, on: &str| {
            format!(
                "    match {on} {{\n        {p} => {{ ret 1 }}\n        {q} => {{ ret 2 }}\n        \
                 _ => {{ ret 3 }}\n    }}\n"
            )
        };
        let differ = |a: String, b: String| assert_ne!(identity_of_f(&a), identity_of_f(&b));
        differ(arms("A", "B", "s"), arms("B", "A", "s"));
        // A variant against a binder that matches anything.
        differ(arms("A", "B", "s"), arms("x", "B", "s"));
        // A std variant without fields.
        differ(arms("None", "y", "o"), arms("z", "y", "o"));
        // Nested in a field, and in an alternative.
        let nested = |p: &str, q: &str| {
            arms(
                &format!("W {{ s: {p}, n: x }}"),
                &format!("W {{ s: {q}, n: y }}"),
                "w",
            )
        };
        differ(nested("A", "B"), nested("B", "A"));
        differ(arms("A | B", "C", "s"), arms("A | C", "B", "s"));
        // A binder is still named by order, wherever it stands.
        assert_eq!(
            identity_of_f(&nested("A", "B")),
            identity_of_f(&nested("A", "B").replace("x", "p").replace("y", "q")),
        );
        // A variant in a later alternative is not taken for a local of its name.
        let outer = |n: &str| {
            format!(
                "    let {n}: i64 = 0\n    match s {{\n        A | B => {{ ret {n} }}\n        \
                 _ => {{ ret 3 }}\n    }}\n"
            )
        };
        assert_eq!(identity_of_f(&outer("B")), identity_of_f(&outer("k")));
        // A `let` pattern binds its name (`Site::Let`).
        let bound = |n: &str| {
            format!("    let {n}: S = s\n    match {n} {{\n        _ => {{ ret 3 }}\n    }}\n")
        };
        assert_eq!(identity_of_f(&bound("A")), identity_of_f(&bound("k")));
    }

    /// A bare name of a variant with fields in a pattern is that variant too (R1558), and keeps
    /// its name (R519): it is no binder renamed by order (#4522).
    #[test]
    fn a_variant_with_fields_in_a_pattern_is_that_variant() {
        let f = |p: &str, q: &str| {
            let src = format!(
                "module m\n\nsum S {{ A, B {{ x: i64 }} }}\n\n\
                 fn f(let s: S, let o: Option[i64]) -> i64 {{\n    match s {{\n        \
                 {p} => {{ ret 1 }}\n        _ => {{ ret 2 }}\n    }}\n    match o {{\n        \
                 {q} => {{ ret 3 }}\n        _ => {{ ret 4 }}\n    }}\n}}\n"
            );
            let (m, d) = crate::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            let h = hash_module(&m.unwrap()).unwrap();
            h.into_iter().find(|h| h.key == "f").expect("f").identity
        };
        assert_ne!(f("B", "Some"), f("x", "Some"));
        assert_ne!(f("B", "Some"), f("B", "y"));
        assert_ne!(f("B", "Some"), f("A", "Some"));
        // A binder is still named by order.
        assert_eq!(f("x", "y"), f("p", "q"));
    }

    /// A module built from one item of another reads its patterns with the other's variants.
    #[test]
    fn a_probe_reads_patterns_with_its_modules_variants() {
        let probe = |p: &str, q: &str| {
            let src = format!(
                "module m\n\nfn f(let s: S) -> i64 {{\n    match s {{\n        {p} => {{ ret 1 }}\n        \
                 {q} => {{ ret 2 }}\n    }}\n}}\n"
            );
            let (m, d) = crate::parse("t.yir", &src);
            assert!(d.is_empty(), "{d:?}");
            let (ctx, d) = crate::parse("c.yir", "module m\n\nsum S { A, B }\n");
            assert!(d.is_empty(), "{d:?}");
            let variants = crate::bindings::variants(&ctx.unwrap().items);
            hash_module_within(&m.unwrap(), &variants).unwrap()[0].identity
        };
        assert_ne!(probe("A", "B"), probe("B", "A"));
    }
}
