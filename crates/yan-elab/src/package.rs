//! Names across the modules of one package (RFC 0084 D4, slice 2a). The module environment is the
//! package's top-level modules; a path whose first segments name one resolves to that module's item.
//! The referenced items, and the items they reference, are copied into the module being elaborated
//! under their qualified names (`fees.bps`), as std items are pulled into their callers, so check,
//! MIR, the interpreter and native see one module. Variant names stay bare: they are wire tags.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use yan_diag::Span;
use yan_hir as j;

/// A diagnostic about a copied item, which its own module's check already reported, is told apart
/// from the module's own by its span being `PULLED` lines down, and dropped.
pub use yan_diag::PULLED;

mod cap_traits;
mod modinfo;

/// The package as one module sees it: its sibling modules by dotted path, and their HIR on demand.
pub struct PackageEnv<'a> {
    /// The module being elaborated, so an item that names it resolves to the module's own names.
    pub this: String,
    /// The package's own modules and, for each dependency, its modules under the local name:
    /// `http` for the dependency's `lib`, `http.client` for its `client` (RFC 0084 D4).
    pub modules: Vec<String>,
    /// The own options of each of `modules`: a copy is elaborated with its own module's, as its
    /// own module elaborates it (RFC 0187 D2), so an `ffi` module's items are ffi code wherever
    /// they are copied (12).
    pub options: Vec<(String, ModuleOptions)>,
    /// The dependencies, so a name written inside one of their modules resolves against its own.
    pub deps: Vec<DepScope>,
    pub load: &'a dyn Fn(&str) -> Option<j::Module>,
}

/// A dependency as the package sees it: its local root name and its module paths relative to its
/// own source root (`lib` is its root facade).
pub struct DepScope {
    pub local: String,
    pub modules: Vec<String>,
    /// The local names of the package's other dependencies that this one depends on, directly or
    /// through others: the only packages besides its own whose types its modules can name.
    pub sees: Vec<String>,
    /// The `lib` names of the dependency's extern blocks and of those of the packages in its
    /// normal-dependency closure (R1031): its ffi modules are never visible (R1064), so the
    /// linker reads its libraries from here (`cap_traits`).
    pub libraries: Vec<String>,
}

impl DepScope {
    /// The name under which the package reaches the dependency module `rel`.
    fn global(&self, rel: &str) -> String {
        if rel == "lib" {
            self.local.clone()
        } else {
            format!("{}.{rel}", self.local)
        }
    }
}

/// Where a thing is declared or named: a module of a package. The package is "" for the one being
/// elaborated, a dependency's local name, or `std`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Home {
    pub package: String,
    pub module: String,
}

/// An item the linker saw, by the name it has in the linked module: where it is declared and with
/// which visibility, which the copy no longer carries.
#[derive(Clone, Debug, Default)]
pub(crate) struct Declared {
    pub home: Home,
    pub vis: j::Vis,
    /// A newtype, whose `value` takes the newtype's visibility (RFC 0103 D1.4).
    pub newtype: bool,
}

impl Declared {
    /// Of a generated function: nothing names it.
    pub(crate) fn private(home: Home) -> Self {
        Self {
            home,
            vis: j::Vis::Private,
            newtype: false,
        }
    }
}

pub(crate) type Homes = HashMap<String, Declared>;

/// Whether a thing declared `vis` in `decl` may be named from `from` (R1069). The one visibility
/// predicate: item paths, field naming and reflection all ask it (RFC 0103 D2).
pub(crate) fn visible(vis: j::Vis, decl: &Home, from: &Home) -> bool {
    match vis {
        j::Vis::Pub => true,
        j::Vis::Pkg => decl.package == from.package,
        j::Vis::Private => decl == from,
    }
}

/// The module the item `item` was written in; `std` tells a std function from one of the package.
pub(crate) fn written_in(homes: &Homes, item: &str, std: bool) -> Home {
    declaring_home(homes, item, std).unwrap_or_default()
}

/// The module of a diagnostic about a std item or a dependency's, which its own package reports.
pub(crate) const NOT_OURS: &str = "\0";

/// Where a diagnostic about the copied item `item` belongs (RFC 0187 D2): `Some(Some(module))`
/// for a module of this package, which reports it on its file; `Some(None)` for a std item or one
/// of a dependency, which its own package's check reports; `None` when no copied item has that
/// name or one of its module's prefixes.
pub(crate) fn copied_home(homes: &Homes, item: &str) -> Option<Option<String>> {
    let of = |h: &Home| (h.package.is_empty() && !h.module.is_empty()).then(|| h.module.clone());
    if let Some(d) = homes.get(item).filter(|d| d.home != Home::default()) {
        return Some(of(&d.home));
    }
    // A diagnostic may name a method, a field or a generated item under its module's prefix.
    homes
        .values()
        .map(|d| &d.home)
        .filter(|h| {
            h.package.is_empty()
                && item
                    .strip_prefix(h.module.as_str())
                    .is_some_and(|r| r.starts_with('.'))
        })
        .max_by_key(|h| h.module.len())
        .map(|h| Some(h.module.clone()))
}

pub(crate) fn declaring_home(homes: &Homes, item: &str, std: bool) -> Option<Home> {
    if let Some(d) = homes.get(item) {
        return Some(d.home.clone());
    }
    let d = std
        .then(|| {
            crate::stdlib::decl(item)
                .or_else(|| crate::stdlib::decl(&format!("std.prelude.{item}")))
        })
        .flatten();
    d.map(|d| Home {
        package: "std".into(),
        module: d.module.to_owned(),
    })
}

/// Where record `r` is declared, and its own visibility; `std` tells a std class from a record of
/// the package. A record no source declares (a generated one) belongs to the module being
/// elaborated.
pub(crate) fn declared(homes: &Homes, r: &str, std: bool) -> Declared {
    if let Some(d) = homes.get(r) {
        return d.clone();
    }
    let module = std.then(|| crate::stdlib::class_module(r)).flatten();
    Declared {
        home: module.map_or_else(Home::default, |m| Home {
            package: "std".into(),
            module: m.to_owned(),
        }),
        vis: j::Vis::Pub,
        newtype: false,
    }
}

/// The visibility a field declared `own` has in the record `d`: capped by the record's, and a
/// newtype's `value` takes the newtype's (RFC 0103 D1.4).
pub(crate) fn field_vis(own: j::Vis, d: &Declared) -> j::Vis {
    if d.newtype { d.vis } else { own.min(d.vis) }
}

/// What reflection may see (RFC 0103 D3, D4): the answer to `yan_interp::Access`, from the one
/// predicate. `std_fn` and `std_record` tell std's items from the package's.
pub(crate) fn reflects<'a>(
    homes: &'a Homes,
    std_fn: &'a (dyn Fn(&str) -> bool + Sync),
    std_record: &'a (dyn Fn(&str) -> bool + Sync),
) -> impl Fn(&str, &str, Option<&str>, j::Vis) -> bool + Sync + 'a {
    move |item, record, reified_in, own| {
        let d = match reified_in {
            Some(by) => {
                let Some(home) = declaring_home(homes, by, std_fn(by)) else {
                    return false;
                };
                Declared {
                    home,
                    vis: j::Vis::Pub,
                    newtype: false,
                }
            }
            None => declared(homes, record, std_record(record)),
        };
        let Some(from) = declaring_home(homes, item, std_fn(item)) else {
            return false;
        };
        visible(field_vis(own, &d), &d.home, &from)
    }
}

/// What linking leaves for the attribute pass (RFC 0104 D4): an item an application adds has the
/// visibility of its declaration, which only the run of the application can tell.
#[derive(Clone, Default)]
pub(crate) struct Linked {
    /// The module being elaborated, when it is one of a package.
    pub this: Option<String>,
    /// Qualified names the module wrote that no written item of their module has, with the
    /// module that wrote each: the default for the module being elaborated.
    pub unwritten: Vec<(String, Span, Home)>,
    /// Where each record and function of the linked module is declared.
    pub homes: Homes,
    /// A method body may share its short name with an unrelated module function.
    pub body_home: Option<(String, Home)>,
    /// The reflected modules whose items wait for the attribute pass (RFC 0105 D4).
    pub reflected: Vec<Reflected>,
    /// Each module's own options, from [`PackageEnv::options`].
    pub options: HashMap<String, ModuleOptions>,
    /// The search for impls could not load a module, so a method found on no receiver may be
    /// one of its impls: the miss stops the module but is not reported (#3862).
    pub impls_unknown: bool,
    /// The modules of a unit (RFC 0187 D3), each with the lines its items take in the unit's
    /// text; empty when one module is elaborated.
    pub unit: Vec<UnitLines>,
    /// Each bare name an item copied from a module, or one of a unit's, writes that names no
    /// item of that module and no local, by module.
    pub bare: HashSet<(String, String)>,
    /// Of those, the ones an attribute application of the module adds, found as the module is
    /// elaborated: its own root names them bare, so the link is made again with them as the
    /// module's own ([`link_unit`], [`link_pkg_with`]).
    pub added: Rc<RefCell<UnitNames>>,
    /// The capability traits that `uses` names of the linked items mean a foreign library's
    /// capability, as the linker resolved them in the packages of the items' homes: a
    /// dependency's ffi modules never reach a dependent (R1064), so no extern block in the
    /// module says so (`cap_traits`, `cap_names`).
    pub cap_libraries: BTreeSet<String>,
}

/// Names by module, of the modules a link copies from (RFC 0187 D2, D3).
pub type UnitNames = BTreeMap<String, BTreeSet<String>>;

/// A module of a unit (RFC 0187 D3): its items are copied in at their own lines plus `offset`,
/// in the unit's text, which holds the module's `lines` lines there.
#[derive(Clone, Debug)]
pub struct UnitLines {
    pub offset: u32,
    pub lines: u32,
}

impl UnitLines {
    /// Whether the unit line `line` is in this module's text.
    pub fn holds(&self, line: u32) -> bool {
        line > self.offset && line <= self.offset + self.lines
    }
}

/// The options a module has as its own, from its file and package: the rest of
/// [`crate::Options`] is the command's. A copied item is elaborated with its own module's
/// (RFC 0187 D2), so it lowers the same from every root.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ModuleOptions {
    /// Written in Yan (14.4, 15.3).
    pub yn: bool,
    /// The lenient reader is off.
    pub strict: bool,
    /// Under the package's `ffi/` directory (12).
    pub ffi: bool,
    /// In a library package (W834).
    pub library: bool,
}

/// Give source declarations a home even in a standalone module.
pub(crate) fn declare_local(homes: &mut Homes, m: &j::Module) {
    for it in m.items.iter().filter(|it| !it.span.is_pulled()) {
        homes.entry(match &it.kind {
                j::ItemKind::Impl(i) => impl_key(i),
                k => k.name().to_owned(),
            }).or_insert_with(|| Declared {
                home: Home::default(),
                vis: it.vis,
                newtype: matches!(&it.kind, j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Newtype(_))),
            });
    }
}

impl Linked {
    /// Access of the lexical function or method being lowered.
    pub(crate) fn body_home(&self, item: &str, std: bool) -> Home {
        self.body_home
            .as_ref()
            .filter(|(name, _)| name == item)
            .map_or_else(
                || written_in(&self.homes, item, std),
                |(_, home)| home.clone(),
            )
    }

    /// Where the item `it` of the linked module is declared: an impl by its key, an extern block
    /// by its first item.
    pub(crate) fn item_home(&self, it: &j::Item) -> Option<&Declared> {
        match &it.kind {
            j::ItemKind::Extern(x) => x
                .items
                .first()
                .and_then(|xi| self.homes.get(xitem_name(xi))),
            j::ItemKind::Impl(i) => self.homes.get(&impl_key(i)),
            k => self.homes.get(k.name()),
        }
    }

    /// Give the module of this package whose copied item `it` is to each of `diags`, found while
    /// lowering it, that names no copied item itself (RFC 0187 D2); [`NOT_OURS`] for a std item
    /// or a dependency's.
    pub(crate) fn place_copied(&self, it: &j::Item, diags: &mut [yan_diag::Diagnostic]) {
        if !it.span.is_pulled() {
            return;
        }
        let Some(d) = self.item_home(it) else {
            return;
        };
        let module = match (d.home.package.as_str(), d.home.module.as_str()) {
            ("", "") => return,
            ("", m) => m,
            _ => NOT_OURS,
        };
        for x in diags.iter_mut().filter(|x| {
            x.span.is_pulled() && x.module.is_empty() && copied_home(&self.homes, &x.item).is_none()
        }) {
            x.module = module.to_owned();
        }
    }

    /// The module of a unit whose text holds the unit line `line` (RFC 0187 D3).
    pub(crate) fn unit_module(&self, line: u32) -> Option<&UnitLines> {
        self.unit.iter().find(|u| u.holds(line))
    }

    /// Whether `span` is in an item of another module than `at`, the place being lowered: a
    /// copied item's, or in a unit another module's text (RFC 0187 D3).
    pub(crate) fn elsewhere(&self, span: Span, at: Span) -> bool {
        if span.is_pulled() || at.is_pulled() {
            return span.is_pulled() && !at.is_pulled();
        }
        let module = |s: Span| self.unit_module(s.line).map(|u| u.offset);
        module(span) != module(at)
    }

    /// The line of `span` in its own module's text.
    pub(crate) fn own_line(&self, span: Span) -> u32 {
        if span.is_pulled() {
            return span.line - PULLED;
        }
        span.line - self.unit_module(span.line).map_or(0, |u| u.offset)
    }

    /// Whether `item`, by its name in the linked module, is a std item copied in (`stdsrc`).
    pub(crate) fn is_std(&self, item: &str) -> bool {
        self.homes
            .get(item)
            .is_some_and(|d| d.home.package == "std")
    }

    /// The options to elaborate `it` with, where `own` are the linked module's: a copy has its
    /// own module's (RFC 0187 D2), and a std item written in Yan (`stdsrc`) is ffi code, which
    /// may hold `unsafe`, C types and extern declarations (E901, E902).
    pub(crate) fn item_options(&self, it: &j::Item, own: ModuleOptions) -> ModuleOptions {
        self.item_home(it)
            .map_or(own, |d| self.home_options(&d.home, own))
    }

    /// The options of the code written in `home`, as [`Linked::item_options`] gives them.
    fn home_options(&self, home: &Home, own: ModuleOptions) -> ModuleOptions {
        if home.package == "std" {
            ModuleOptions { ffi: true, ..own }
        } else if home.module.is_empty() {
            own
        } else {
            self.options.get(&home.module).copied().unwrap_or(own)
        }
    }

    /// The options the module being elaborated has as its own; `current` when no package gives
    /// them (a lone file, or a unit, whose items are all copies).
    fn own_options(&self, current: ModuleOptions) -> ModuleOptions {
        self.this
            .as_ref()
            .and_then(|m| self.options.get(m))
            .copied()
            .unwrap_or(current)
    }
}

/// The name a function has in its own module: `main` for the copy `app.main`, as a unit holds
/// every item of its modules (RFC 0187 D3).
pub(crate) fn own_name(name: &str) -> &str {
    name.rsplit_once('.').map_or(name, |(_, n)| n)
}

/// The declaration key of an impl, invariant as its default methods are added.
pub(crate) fn impl_key(i: &j::Impl) -> String {
    format!("\0impl:{:?}:{:?}:{:?}", i.trait_, i.for_ty, i.args)
}

pub(crate) fn inherit_method(homes: &mut Homes, imp: &j::Impl, method: &str, trait_: &str) {
    if let Some(owner) = homes.get(trait_).cloned() {
        homes.insert(format!("{}:{method}", impl_key(imp)), owner);
    }
}

/// Lower a method with its declaring module, even when its executable name is synthetic.
pub(crate) fn method_body<T>(
    cx: &mut crate::Cx,
    imp: &j::Impl,
    f: &j::FuncDef,
    core_name: String,
    lower: impl FnOnce(&mut crate::Cx) -> crate::R<T>,
) -> crate::R<T> {
    let key = impl_key(imp);
    let mut home = cx
        .links
        .homes
        .get(&format!("{key}:{}", f.name))
        .or_else(|| cx.site.as_ref().and_then(|(_, ty)| cx.links.homes.get(ty)))
        .or_else(|| cx.links.homes.get(&key))
        .cloned()
        .ok_or_else(|| crate::Unsupported {
            what: "a method body without a declaring module".into(),
            at: Some(f.name_span),
            code: None,
        })?;
    // A body written in this module is its own: a copied impl for a type of this module and
    // one trait has the same key as its own impl, and whichever came last would name the home.
    if !f.name_span.is_pulled() && cx.links.unit.is_empty() {
        home.home = Home::default();
    }
    cx.links.homes.insert(core_name, home.clone());
    // A default body a trait of another module gives the impl is that module's code, and lowers
    // with its options (RFC 0187 D2); the impl's own bodies keep the impl's.
    let current = cx.module_options();
    let written = cx.links.homes.get(&key).map(|d| &d.home);
    if written != Some(&home.home) {
        let own = cx.links.own_options(current);
        cx.set_module_options(cx.links.home_options(&home.home, own));
    }
    let old = cx.links.body_home.replace((f.name.clone(), home.home));
    let result = lower(cx);
    cx.links.body_home = old;
    cx.set_module_options(current);
    result
}

pub(crate) fn xitem_name(xi: &j::XItem) -> &str {
    match xi {
        j::XItem::Fn { name, .. } | j::XItem::Static { name, .. } | j::XItem::Type { name, .. } => {
            name
        }
    }
}

/// The extern function or static `item` of `items`, as a block of its own that keeps the
/// declaring block's ABI, library and link name.
fn extern_item(items: &[j::Item], item: &str) -> Option<j::Item> {
    items.iter().find_map(|it| {
        let j::ItemKind::Extern(x) = &it.kind else {
            return None;
        };
        let xi = x.items.iter().find(|xi| {
            matches!(xi, j::XItem::Fn { .. } | j::XItem::Static { .. }) && xitem_name(xi) == item
        })?;
        let mut one = it.clone();
        if let j::ItemKind::Extern(y) = &mut one.kind {
            y.items = vec![xi.clone()];
        }
        Some(one)
    })
}

/// The extern items copied from one module's block into one block, as the module declared them:
/// one block per module, library and link name.
fn merge_externs(items: &mut Vec<j::Item>, homes: &Homes) {
    let key = |it: &j::Item| match &it.kind {
        j::ItemKind::Extern(x) => {
            let home = x.items.first().and_then(|xi| homes.get(xitem_name(xi)));
            Some((
                home.map(|d| d.home.module.clone()),
                x.abi.clone(),
                x.lib.clone(),
                x.link.clone(),
            ))
        }
        _ => None,
    };
    let mut out: Vec<j::Item> = Vec::with_capacity(items.len());
    for it in items.drain(..) {
        let k = key(&it);
        let into = k
            .as_ref()
            .and_then(|k| out.iter().position(|o| key(o).as_ref() == Some(k)));
        match (into, it.kind) {
            (Some(i), j::ItemKind::Extern(x)) => {
                if let j::ItemKind::Extern(y) = &mut out[i].kind {
                    y.items.extend(x.items);
                }
            }
            (_, kind) => out.push(j::Item { kind, ..it }),
        }
    }
    *items = out;
}

/// `meta.info` of a module in which attribute functions are applied: the call reads its items
/// from the function `lister`, which exists once those applications ran.
#[derive(Clone)]
pub(crate) struct Reflected {
    pub lister: String,
    pub module: String,
    /// The module reflected and the module holding the call, for the visibility of an added item.
    pub decl: Home,
    pub from: Home,
    /// The `DeclInfo` of each written declaration the call may name, by name.
    pub written: Vec<(String, j::Expr)>,
    pub span: Span,
}

pub(crate) struct LinkError {
    pub what: String,
    pub code: Option<&'static str>,
    pub at: Option<Span>,
}

/// The modules a link of `m` reads: those it copies items or impls from, those it names in a
/// path, and those it could not load, whose impls it could not search: the modules whose errors
/// a build of `m` reports (#2785).
pub fn linked(m: &j::Module, env: &PackageEnv) -> Vec<String> {
    link_from(&mut m.clone(), env, &UnitNames::new(), &[])
        .1
        .read
}

/// Copy into `m` the items of the sibling modules it references.
#[cfg(test)]
pub(crate) fn link(m: &mut j::Module, env: &PackageEnv) -> Result<Linked, LinkError> {
    link_from(m, env, &UnitNames::new(), &[]).0
}

/// A module linked with the items of the modules it references, and what the link could not
/// read (#2785).
pub struct Linking {
    /// The modules the link needs an item, impl or alias of and could not load, because their
    /// front end stopped: the linked module stops with their errors rather than with follow-on
    /// errors at its uses of them.
    pub unread: Vec<String>,
    /// The modules the link read ([`linked`]).
    pub reads: Vec<String>,
    pub(crate) linked: Result<(j::Module, Linked), LinkError>,
}

impl Linking {
    /// The names an attribute application of a module adds that its copied items write bare,
    /// filled in when the linked module is elaborated ([`Linked::added`]).
    pub fn added(&self) -> Rc<RefCell<UnitNames>> {
        self.linked
            .as_ref()
            .map_or_else(|_| Rc::default(), |(_, l)| l.added.clone())
    }
}

/// Link `m` with the modules it references, for [`crate::elaborate_linking`].
pub fn link_pkg(m: &j::Module, env: &PackageEnv) -> Linking {
    link_pkg_with(m, env, &UnitNames::new(), &[])
}

/// [`link_pkg`], where `added` names, by module, what its attribute applications add that its
/// copied items name bare: names of the module, as they are where it is the root. The functions
/// `exports`, each by its module and name, come in too, since C may call one that no item names
/// (12.7).
pub fn link_pkg_with(
    m: &j::Module,
    env: &PackageEnv,
    added: &UnitNames,
    exports: &[(String, String)],
) -> Linking {
    let mut copy = m.clone();
    let (linked, reads) = link_from(&mut copy, env, added, exports);
    Linking {
        unread: reads.unread,
        reads: reads.read,
        linked: linked.map(|l| (copy, l)),
    }
}

/// The names of the items a link of `m` alone, as its own root, copies in from other modules;
/// none when the link stops.
pub fn copied(m: &j::Module, env: &PackageEnv) -> Vec<String> {
    let mut copy = m.clone();
    match link_from(&mut copy, env, &UnitNames::new(), &[]).0 {
        Ok(_) => copy
            .items
            .iter()
            .filter(|it| it.span.is_pulled())
            .map(|it| it.kind.name().to_owned())
            .collect(),
        Err(_) => Vec::new(),
    }
}

/// The modules a link read, and those it needed and could not load.
struct Reads {
    read: Vec<String>,
    unread: Vec<String>,
}

/// [`link`], with the modules it read.
fn link_from(
    m: &mut j::Module,
    env: &PackageEnv,
    added: &UnitNames,
    exports: &[(String, String)],
) -> (Result<Linked, LinkError>, Reads) {
    let mut l = Linker::new(env);
    l.added = added.clone();
    adopt(&mut l, m);
    l.items(&mut m.items);
    for (module, name) in exports {
        l.need(module, name);
    }
    finish(l, m, env, Vec::new())
}

/// Take `m` as the module being elaborated: its variants, items and aliases are its own.
fn adopt(l: &mut Linker, m: &j::Module) {
    let own: HashSet<&str> = m
        .items
        .iter()
        .filter_map(|it| match &it.kind {
            j::ItemKind::Type(t) => Some(t),
            _ => None,
        })
        .flat_map(|t| match &t.rhs {
            j::TypeRhs::Sum(vs) => vs.iter().map(|v| v.name.as_str()).collect(),
            _ => Vec::new(),
        })
        .collect();
    l.variants = own
        .into_iter()
        .map(|v| (v.to_owned(), String::new()))
        .collect();
    l.own_items = m.items.clone();
    l.own_reexports = m.reexports.clone();
    declare_local(&mut l.homes, m);
}

/// Copy what the queue and the impls due name, put the copies before `m`'s own items, and say
/// what the link read; `unit` is the unit's modules, when `m` is a unit's root.
fn finish(
    mut l: Linker,
    m: &mut j::Module,
    env: &PackageEnv,
    unit: Vec<UnitLines>,
) -> (Result<Linked, LinkError>, Reads) {
    let mut pulled = Vec::new();
    // An impl has no name to pull it by: it comes in with its type, or with its trait when its
    // type is not the package's (10.2, 17.2), and what it names may bring in more items and
    // impls, so the two alternate until neither adds one. The trait of a user capability the
    // module uses and does not declare comes in with the items that use it (`cap_traits`).
    'link: loop {
        while let Some((module, name)) = l.queue.pop() {
            match l.pull(&module, &name) {
                Ok(Some(it)) => {
                    l.copied_from.push(module);
                    pulled.push(it);
                }
                Ok(None) => {}
                Err(e) => {
                    l.error = Some(e);
                    break 'link;
                }
            }
        }
        if l.need_cap_traits(&m.items, &pulled) {
            continue;
        }
        let due = l.impls_due();
        if due.is_empty() {
            break;
        }
        for (module, it) in due {
            pulled.push(l.pull_impl(&module, it));
            l.copied_from.push(module);
        }
    }
    let modules = Reads {
        read: l
            .used
            .iter()
            .chain(&l.pulled_from)
            .chain(&l.unread)
            .chain(&l.unscanned)
            .filter(|n| **n != env.this)
            .cloned()
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .collect(),
        unread: l.unread.iter().cloned().collect(),
    };
    if let Some(e) = l.error {
        return (Err(e), modules);
    }
    merge_externs(&mut pulled, &l.homes);
    pulled.append(&mut m.items);
    m.items = pulled;
    let linked = Linked {
        this: Some(env.this.clone()),
        unwritten: l.unwritten,
        homes: l.homes,
        body_home: None,
        reflected: l.reflected,
        options: env.options.iter().cloned().collect(),
        impls_unknown: !l.unscanned.is_empty(),
        unit,
        bare: l.bare,
        added: Rc::default(),
        cap_libraries: l.cap_libraries,
    };
    (Ok(linked), modules)
}

/// The name of a unit's root, which no module of a package has (RFC 0187 D3).
pub const UNIT: &str = "\0unit";

/// Whether a link of `m` alone, as its own root, stops with an error at a reference its own items
/// write (E287, E336, E337, a module reflected wrongly): a unit that holds `m` stops then too,
/// since its copies are linked from their own modules' names (RFC 0187 D4).
pub fn own_link_stops(m: &j::Module, env: &PackageEnv) -> bool {
    let mut l = Linker::new(env);
    let mut copy = m.clone();
    adopt(&mut l, &copy);
    l.items(&mut copy.items);
    l.error.is_some()
}

/// Link the unit of the modules `starts` (RFC 0187 D3): each item of each module copied into one
/// root, `env.this` being [`UNIT`], at its own lines plus its module's offset in the unit's text,
/// in its module's order. `lines` is each module's line count. `added` names, by module, what
/// its attribute applications add that its items name bare: names of the module, as they are
/// where it is the root.
pub fn link_unit(env: &PackageEnv, starts: &[(String, u32, u32)], added: &UnitNames) -> Linking {
    let mut l = Linker::new(env);
    l.unit = starts.iter().map(|(m, k, _)| (m.clone(), *k)).collect();
    l.added = added.clone();
    // The queue is a stack: the last item pushed is copied first.
    for (module, _, _) in starts.iter().rev() {
        l.pulled_from.insert(module.clone());
        let names: Vec<String> = l
            .module(module)
            .map(|m| m.items.iter().flat_map(seeds).collect())
            .unwrap_or_default();
        for n in names.into_iter().rev() {
            l.need(module, &n);
        }
    }
    let mut root = j::Module {
        header: Vec::new(),
        attrs: Vec::new(),
        doc: None,
        items: Vec::new(),
        reexports: Vec::new(),
    };
    let lines = starts
        .iter()
        .map(|(_, offset, lines)| UnitLines {
            offset: *offset,
            lines: *lines,
        })
        .collect();
    let (linked, reads) = finish(l, &mut root, env, lines);
    // A unit's items are in their modules' order and each module's own (RFC 0187 D3).
    root.items.sort_by_key(|it| it.span.line);
    Linking {
        unread: reads.unread,
        reads: reads.read,
        linked: linked.map(|l| (root, l)),
    }
}

/// The names an item of a module is copied by into a unit: none for an impl, which comes with its
/// type or trait.
fn seeds(it: &j::Item) -> Vec<String> {
    match &it.kind {
        j::ItemKind::Func(_)
        | j::ItemKind::Lemma(_)
        | j::ItemKind::Sub(_)
        | j::ItemKind::Record(_)
        | j::ItemKind::Type(_)
        | j::ItemKind::Const { .. }
        | j::ItemKind::Trait(_) => vec![it.kind.name().to_owned()],
        j::ItemKind::Extern(x) => x.items.iter().map(|xi| xitem_name(xi).to_owned()).collect(),
        _ => Vec::new(),
    }
}

/// The visibility of the type, record, function or constant `item` (or sum variant) of `items`.
fn item_vis(items: &[j::Item], item: &str) -> Option<j::Vis> {
    items.iter().find_map(|it| match &it.kind {
        j::ItemKind::Type(t) => match &t.rhs {
            j::TypeRhs::Sum(vs) if t.name == item || vs.iter().any(|v| v.name == item) => {
                Some(it.vis)
            }
            _ => (t.name == item).then_some(it.vis),
        },
        j::ItemKind::Func(_)
        | j::ItemKind::Record(_)
        | j::ItemKind::Const { .. }
        | j::ItemKind::Trait(_)
            if it.kind.name() == item =>
        {
            Some(it.vis)
        }
        // An extern function or static has its block's visibility.
        j::ItemKind::Extern(_) => extern_item(std::slice::from_ref(it), item).map(|_| it.vis),
        _ => None,
    })
}

/// A function marked `@attribute` (10.4).
pub(crate) fn is_attribute(it: &j::Item) -> bool {
    matches!(it.kind, j::ItemKind::Func(_)) && it.decorators.iter().any(|d| d.path == ["attribute"])
}

fn ty_name(t: &j::Type) -> String {
    match t {
        j::Type::Named { path, .. } => path.join("."),
        _ => "_".into(),
    }
}

/// A module's own value names and type names, shared by every item copied from it.
type OwnNames = (
    Rc<HashSet<String>>,
    Rc<HashSet<String>>,
    Rc<HashSet<String>>,
    Rc<HashSet<String>>,
);

struct Linker<'a> {
    env: &'a PackageEnv<'a>,
    /// The module paths a name may start with, as written, to the module they stand for.
    names: HashMap<String, String>,
    heads: HashSet<String>,
    mods: HashMap<String, Option<j::Module>>,
    /// Modules named by a path.
    used: std::collections::BTreeSet<String>,
    queue: Vec<(String, String)>,
    done: HashSet<(String, String)>,
    /// The modules items were copied from, whose impls may be due (10.2 coherence).
    pulled_from: std::collections::BTreeSet<String>,
    /// The impls copied in, by module and position among its items.
    impls_done: HashSet<(String, usize)>,
    /// The modules the link needed an item, impl or alias of and could not load (#2785).
    unread: std::collections::BTreeSet<String>,
    /// The modules the search for impls could not load: which impls they hold is unknown.
    unscanned: std::collections::BTreeSet<String>,
    /// Set while the impls due are searched for, so a module it cannot load is `unscanned`.
    scanning: bool,
    /// The module whose item is being rewritten; its bare names are its own.
    at: Option<String>,
    own: Rc<HashSet<String>>,
    own_types: Rc<HashSet<String>>,
    /// The sums with a variant of their own name, which a value or a pattern of it means.
    own_heads: Rc<HashSet<String>>,
    /// The free subscripts (R1006) of the module an item is copied from: a use `x.at(k)` names
    /// no item, so the copy is told which `at` is its module's.
    own_subs: Rc<HashSet<String>>,
    /// The own value names, type names and free subscripts of each loaded module, computed
    /// once per module.
    owns: HashMap<String, OwnNames>,
    /// The module being elaborated, for the visibility of its own items.
    own_items: Vec<j::Item>,
    own_reexports: Vec<j::Reexport>,
    reflected: Vec<Reflected>,
    /// Set while the signature of a `pub` item is walked, with the item's name (E336).
    exported: Option<String>,
    locals: HashSet<String>,
    tparams: HashSet<String>,
    /// Variant name to the module that declares it ("" for the module being elaborated).
    variants: BTreeMap<String, String>,
    shift: bool,
    /// How far down a copied item's spans move: [`PULLED`], or a unit module's offset.
    offset: u32,
    /// The modules of a unit, by dotted path, to the offset of their lines (RFC 0187 D3): their
    /// items are its own, copied in at those lines and with their own visibility and examples.
    unit: HashMap<String, u32>,
    /// Names a module adds by an attribute application, its own as its written ones.
    added: UnitNames,
    /// [`Linked::bare`].
    bare: HashSet<(String, String)>,
    /// Whether each module an item is copied from carries an attribute application.
    applying: HashMap<String, bool>,
    error: Option<LinkError>,
    /// The statement or item being walked, where a type or pattern has no span of its own.
    site: Span,
    unwritten: Vec<(String, Span, Home)>,
    homes: Homes,
    /// The dependencies, by local name, that a linked type comes from: the only ones whose
    /// types another dependency's impl can be for (#3818).
    typed_deps: HashSet<String>,
    /// The module each copy so far comes from, in the order of the copies.
    copied_from: Vec<String>,
    /// [`Linked::cap_libraries`].
    cap_libraries: BTreeSet<String>,
}

impl<'a> Linker<'a> {
    fn new(env: &'a PackageEnv<'a>) -> Self {
        Linker {
            names: env.modules.iter().map(|m| (m.clone(), m.clone())).collect(),
            heads: env
                .modules
                .iter()
                .filter_map(|m| m.split('.').next().map(str::to_owned))
                .collect(),
            ..Linker::bare(env)
        }
    }

    /// A linker that resolves no module path: the probe that collects a function's locals.
    fn bare(env: &'a PackageEnv<'a>) -> Self {
        Linker {
            env,
            names: HashMap::new(),
            heads: HashSet::new(),
            mods: HashMap::new(),
            used: Default::default(),
            queue: Vec::new(),
            done: HashSet::new(),
            pulled_from: Default::default(),
            impls_done: HashSet::new(),
            unread: Default::default(),
            unscanned: Default::default(),
            scanning: false,
            at: None,
            own: Rc::default(),
            own_types: Rc::default(),
            own_heads: Rc::default(),
            own_subs: Rc::default(),
            owns: HashMap::new(),
            own_items: Vec::new(),
            own_reexports: Vec::new(),
            reflected: Vec::new(),
            exported: None,
            locals: HashSet::new(),
            tparams: HashSet::new(),
            variants: BTreeMap::new(),
            shift: false,
            offset: PULLED,
            unit: HashMap::new(),
            added: UnitNames::new(),
            bare: HashSet::new(),
            applying: HashMap::new(),
            error: None,
            site: Span::default(),
            unwritten: Vec::new(),
            homes: Homes::new(),
            typed_deps: HashSet::new(),
            copied_from: Vec::new(),
            cap_libraries: BTreeSet::new(),
        }
    }

    fn home(&self, module: &str) -> Home {
        Home {
            package: self
                .dep_of(module)
                .map(|d| d.local.clone())
                .unwrap_or_default(),
            module: if module == self.env.this {
                String::new()
            } else {
                module.to_owned()
            },
        }
    }

    /// The HIR of `name`; a module of the environment that does not load is recorded as one the
    /// link could not read.
    fn module(&mut self, name: &str) -> Option<&j::Module> {
        if !self.mods.contains_key(name) {
            let m = (self.env.load)(name);
            self.mods.insert(name.to_owned(), m);
        }
        if self.mods[name].is_none() && self.env.modules.iter().any(|m| m == name) {
            if self.scanning {
                self.unscanned.insert(name.to_owned());
            } else {
                self.unread.insert(name.to_owned());
            }
        }
        self.mods[name].as_ref()
    }

    /// The own value and type names of `module`, a module an item is copied from. Computed once
    /// per module, not once per copied item, so linking is linear in what it copies.
    fn own_names_of(&mut self, module: &str) -> OwnNames {
        if let Some(o) = self.owns.get(module) {
            return o.clone();
        }
        let m = self
            .module(module)
            .expect("a module an item is copied from is loaded");
        let (mut own, mut own_types) = modinfo::own_names(&m.items);
        let subs = m
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                j::ItemKind::Sub(f) => Some(f.name.clone()),
                _ => None,
            })
            .collect();
        let heads = m
            .items
            .iter()
            .filter_map(|it| match &it.kind {
                j::ItemKind::Type(t) => Some(t),
                _ => None,
            })
            .filter(
                |t| matches!(&t.rhs, j::TypeRhs::Sum(vs) if vs.iter().any(|v| v.name == t.name)),
            )
            .map(|t| t.name.clone())
            .collect();
        if let Some(added) = self.added.get(module) {
            own.extend(added.iter().cloned());
            own_types.extend(added.iter().cloned());
        }
        let o = (
            Rc::new(own),
            Rc::new(own_types),
            Rc::new(subs),
            Rc::new(heads),
        );
        self.owns.insert(module.to_owned(), o.clone());
        o
    }

    fn fail(&mut self, what: String) {
        self.error.get_or_insert(LinkError {
            what,
            code: None,
            at: None,
        });
    }

    /// E287 when the module being elaborated names a private item of another module (RFC 0084 D3).
    /// A copied item's own module reports its own references.
    fn check_visible(&mut self, module: &str, item: &str, at: Span) {
        if self.at.is_some() || module == self.env.this {
            return;
        }
        let Some(vis) = self.module(module).and_then(|m| item_vis(&m.items, item)) else {
            return;
        };
        let (decl, from) = (self.home(module), Home::default());
        if visible(vis, &decl, &from) {
            return;
        }
        let what = if decl.package == from.package {
            yan_diag::message(
                "package.private_module_declare",
                &[("module", module), ("item", item)],
            )
        } else {
            yan_diag::message(
                "package.pub_package_pub",
                &[("module", module), ("item", item)],
            )
        };
        self.error.get_or_insert(LinkError {
            what,
            code: Some("E287"),
            at: Some(at),
        });
    }

    /// E336 when a `pub` item's signature names an item that is not `pub` (RFC 0084 D3): a
    /// dependent could not name the type.
    fn check_exported(&mut self, module: &str, item: &str) {
        let Some(owner) = self.exported.clone() else {
            return;
        };
        let vis = if module == self.env.this {
            item_vis(&self.own_items, item)
        } else {
            self.module(module).and_then(|m| item_vis(&m.items, item))
        };
        let how = match vis {
            Some(j::Vis::Pkg) => "`pkg`",
            Some(j::Vis::Private) => "private",
            _ => return,
        };
        self.error.get_or_insert(LinkError {
            what: yan_diag::message(
                "package.but_signature_pub",
                &[("item", item), ("how", how), ("owner", &owner.to_string())],
            ),
            code: Some("E336"),
            at: Some(self.site),
        });
    }

    /// The module and item a path of 2 or more names stands for, when its head is not a local.
    /// A `pub use` of a module (RFC 0084 D5) is followed to that module, so `lib.m.item` reaches
    /// `a.b.item`.
    fn split<'p>(&mut self, path: &'p [String]) -> Option<(String, &'p [String])> {
        if path.len() < 2 || !self.heads.contains(&path[0]) || self.locals.contains(&path[0]) {
            return None;
        }
        let (mut module, mut rest) = (1..path.len())
            .rev()
            .map(|k| (path[..k].join("."), &path[k..]))
            .find_map(|(m, rest)| Some((self.names.get(&m)?.clone(), rest)))?;
        // The hop limit stops a cycle of module aliases.
        for _ in 0..16 {
            let Some((head, tail)) = rest.split_first() else {
                break;
            };
            match self.module_alias(&module, head) {
                Some(target) => (module, rest) = (target, tail),
                None => break,
            }
        }
        Some((module, rest))
    }

    /// The module that `pub use` in `module` makes `name` an alias of, when its path names a module.
    fn module_alias(&mut self, module: &str, name: &str) -> Option<String> {
        let path = self
            .module(module)?
            .reexports
            .iter()
            .find(|r| r.name == name)?
            .path
            .join(".");
        match self.dep_of(module) {
            Some(dep) => dep.modules.contains(&path).then(|| dep.global(&path)),
            None => self.env.modules.contains(&path).then_some(path),
        }
    }

    /// The module and item that `pub use` in `module` makes of `item` (RFC 0084 D5), in the
    /// namespace of the package being elaborated. A re-export is an alias: the target is the item.
    fn reexported(&mut self, module: &str, name: &str, at: Span) -> Option<(String, String)> {
        match self.follow_reexport(module, name)? {
            Ok(t) => Some(t),
            Err(shown) => {
                self.error.get_or_insert(LinkError {
                    what: yan_diag::message(
                        "package.pub_use_names",
                        &[("shown", &shown), ("module", module)],
                    ),
                    code: Some("E337"),
                    at: Some(at),
                });
                None
            }
        }
    }

    /// One hop of `pub use`: `None` when `module` re-exports no `name`, the target when it does,
    /// and the path as written when that names no item (E337 where it is used).
    fn follow_reexport(
        &mut self,
        module: &str,
        name: &str,
    ) -> Option<Result<(String, String), String>> {
        let path = self
            .module(module)?
            .reexports
            .iter()
            .find(|r| r.name == name)?
            .path
            .clone();
        let (item, parent) = path.split_last()?;
        let rel = parent.join(".");
        let target = match self.dep_of(module) {
            Some(dep) => dep.modules.contains(&rel).then(|| dep.global(&rel)),
            None => self.env.modules.contains(&rel).then_some(rel),
        };
        let found = target.filter(|t| {
            let items = if *t == self.env.this {
                Some(&self.own_items[..])
            } else {
                self.module(t).map(|m| &m.items[..])
            };
            items.is_some_and(|i| item_vis(i, item).is_some())
        });
        Some(
            found
                .map(|t| (t, item.clone()))
                .ok_or_else(|| path.join(".")),
        )
    }

    /// The expression for `item` of `module`: a bare variant, or the qualified name.
    fn resolve(&mut self, module: &str, item: &str, at: Span) -> String {
        let (mut module, mut item) = (module.to_owned(), item.to_owned());
        // A chain of re-exports is followed to its item; the hop limit stops a cycle.
        for _ in 0..16 {
            match self.reexported(&module, &item, at) {
                Some(t) => (module, item) = t,
                None => break,
            }
        }
        let (module, item) = (module.as_str(), item.as_str());
        if module == self.env.this {
            return item.to_owned();
        }
        self.check_visible(module, item, at);
        self.used.insert(module.to_owned());
        let sum = self.module(module).and_then(|m| {
            m.items.iter().find_map(|it| match &it.kind {
                j::ItemKind::Type(t) => match &t.rhs {
                    j::TypeRhs::Sum(vs) if vs.iter().any(|v| v.name == item) => {
                        Some(t.name.clone())
                    }
                    _ => None,
                },
                _ => None,
            })
        });
        if let Some(sum) = sum {
            self.declare(item, module);
            self.need(module, &sum);
            return item.to_owned();
        }
        let from = match &self.at {
            None => Some(Home::default()),
            Some(m) if self.unit.contains_key(m) => Some(self.home(m)),
            Some(_) => None,
        };
        if let Some(from) = from
            && self
                .module(module)
                .is_some_and(|m| item_vis(&m.items, item).is_none())
        {
            self.unwritten.push((format!("{module}.{item}"), at, from));
        }
        self.need(module, item);
        format!("{module}.{item}")
    }

    fn declare(&mut self, variant: &str, module: &str) {
        match self.variants.get(variant) {
            Some(m) if m != module => {
                let first = if m.is_empty() { "this module" } else { m };
                let what = yan_diag::message(
                    "package.variant_name_declared",
                    &[("variant", variant), ("first", first), ("module", module)],
                );
                self.fail(what);
            }
            _ => {
                self.variants.insert(variant.to_owned(), module.to_owned());
            }
        }
    }

    fn need(&mut self, module: &str, item: &str) {
        if self.done.insert((module.to_owned(), item.to_owned())) {
            self.queue.push((module.to_owned(), item.to_owned()));
        }
    }

    /// The dependency that holds `module`, by its local name.
    fn dep_of(&self, module: &str) -> Option<&'a DepScope> {
        let env: &'a PackageEnv<'a> = self.env;
        env.deps.iter().find(|d| {
            module == d.local
                || module
                    .strip_prefix(d.local.as_str())
                    .is_some_and(|r| r.starts_with('.'))
        })
    }

    /// Inside a dependency's module a path starts at the dependency's own modules. Returns the
    /// scope to restore.
    fn enter(&mut self, module: &str) -> Option<(HashMap<String, String>, HashSet<String>)> {
        let dep = self.dep_of(module)?;
        let names = dep
            .modules
            .iter()
            .map(|m| (m.clone(), dep.global(m)))
            .collect();
        let heads = dep
            .modules
            .iter()
            .filter_map(|m| m.split('.').next().map(str::to_owned))
            .collect();
        Some((
            std::mem::replace(&mut self.names, names),
            std::mem::replace(&mut self.heads, heads),
        ))
    }

    /// The copy of `item` of `module`, rewritten to qualified names.
    fn pull(&mut self, module: &str, item: &str) -> Result<Option<j::Item>, LinkError> {
        // A unit holds its modules' lemmas too (RFC 0187 D3).
        let lemmas = self.unit.contains_key(module);
        let Some(m) = self.module(module) else {
            return Ok(None);
        };
        let Some(found) = m
            .items
            .iter()
            .find(|it| {
                (matches!(
                    &it.kind,
                    j::ItemKind::Func(_)
                        | j::ItemKind::Sub(_)
                        | j::ItemKind::Record(_)
                        | j::ItemKind::Type(_)
                        | j::ItemKind::Const { .. }
                        | j::ItemKind::Trait(_)
                ) || lemmas && matches!(it.kind, j::ItemKind::Lemma(_)))
                    && it.kind.name() == item
            })
            .cloned()
            .or_else(|| extern_item(&m.items, item))
        else {
            // A name no written item has may be one an attribute application adds (RFC 0104 D4):
            // the declarations that carry one are copied, and their applications run here.
            let fns: HashSet<&str> = m
                .items
                .iter()
                .filter(|it| is_attribute(it))
                .map(|it| it.kind.name())
                .collect();
            let applied: Vec<String> = m
                .items
                .iter()
                .filter(|it| {
                    it.decorators.iter().any(|d| match d.path.as_slice() {
                        [f] => fns.contains(f.as_str()),
                        _ => true,
                    })
                })
                .map(|it| it.kind.name().to_owned())
                .collect();
            for name in applied {
                self.need(module, &name);
            }
            return Ok(None);
        };
        let mut it = found;
        self.homes.insert(
            format!("{module}.{item}"),
            Declared {
                home: self.home(module),
                vis: it.vis,
                newtype: matches!(&it.kind, j::ItemKind::Type(t) if matches!(t.rhs, j::TypeRhs::Newtype(_))),
            },
        );
        if matches!(it.kind, j::ItemKind::Type(_) | j::ItemKind::Record(_))
            && let Some(d) = self.dep_of(module)
        {
            self.typed_deps.insert(d.local.clone());
        }
        self.rewrite_in(module, &mut it);
        let q = format!("{module}.{item}");
        match &mut it.kind {
            j::ItemKind::Func(f) | j::ItemKind::Sub(f) | j::ItemKind::Lemma(f) => {
                f.name = q;
                if let Some(b) = &mut f.body
                    && !self.unit.contains_key(module)
                {
                    b.contracts.retain(|c| !matches!(c, j::Contract::Ex { .. }));
                }
            }
            j::ItemKind::Record(r) => r.name = q,
            j::ItemKind::Type(t) => {
                if let j::TypeRhs::Sum(vs) = &t.rhs {
                    for v in vs {
                        self.declare(&v.name, module);
                    }
                }
                t.name = q
            }
            j::ItemKind::Const { name, .. } => *name = q,
            j::ItemKind::Trait(t) => t.name = q,
            // The copy is named `ffi.c.abs`; its C symbol stays the declared name.
            j::ItemKind::Extern(x) => {
                for xi in &mut x.items {
                    if let j::XItem::Fn { name, .. } | j::XItem::Static { name, .. } = xi {
                        *name = q.clone();
                    }
                }
            }
            _ => {}
        }
        if !self.unit.contains_key(module) {
            it.vis = j::Vis::Private;
        }
        Ok(Some(it))
    }

    /// Rewrite `it`, an item of `module`, to the names it has in the linked module.
    fn rewrite_in(&mut self, module: &str, it: &mut j::Item) {
        self.pulled_from.insert(module.to_owned());
        let (own, own_types, own_subs, own_heads) = self.own_names_of(module);
        self.at = Some(module.to_owned());
        self.own = own;
        self.own_types = own_types;
        self.own_heads = own_heads;
        self.own_subs = own_subs;
        self.shift = true;
        self.offset = self.unit.get(module).copied().unwrap_or(PULLED);
        let outer = self.enter(module);
        self.items(std::slice::from_mut(it));
        if let Some((names, heads)) = outer {
            self.names = names;
            self.heads = heads;
        }
        self.shift = false;
        self.at = None;
    }

    /// The impls the linked module now needs, by module and position: of the modules items were
    /// copied from, each one whose type of the package is linked, and each one for a std or
    /// built-in type whose trait is; of any other module, each impl of its own trait for a linked
    /// type, since a type has the methods of all its impls (R1342) wherever its trait lives.
    /// Coherence puts an impl in the module of its trait or of its type (10.2).
    fn impls_due(&mut self) -> Vec<(String, usize)> {
        self.scanning = true;
        let due = self.search_impls();
        self.scanning = false;
        due
    }

    /// [`Self::impls_due`], while a module that does not load is recorded as unscanned.
    fn search_impls(&mut self) -> Vec<(String, usize)> {
        let mut due = Vec::new();
        for module in self.pulled_from.clone() {
            for (k, tr, for_path) in self.impl_heads(&module) {
                if self.impls_done.contains(&(module.clone(), k)) {
                    continue;
                }
                // The impls of a type of the package come with the type (17.2); one for a std
                // or built-in type comes with its trait.
                let needed = match self.package_name(&module, &for_path) {
                    Some(ty) => self.homes.contains_key(&ty),
                    None => self
                        .package_name(&module, &tr)
                        .is_none_or(|t| self.homes.contains_key(&t)),
                };
                if needed {
                    self.impls_done.insert((module.clone(), k));
                    due.push((module.clone(), k));
                }
            }
        }
        // A dependency's module names only its own package and the dependencies it sees, so it
        // can write an impl only for a linked type of one of those (10.2): the search reads no
        // other dependency's modules (#3818).
        let linked = &self.typed_deps;
        let others: Vec<String> = self
            .env
            .modules
            .iter()
            .filter(|m| **m != self.env.this && !self.pulled_from.contains(*m))
            .filter(|m| {
                self.dep_of(m).is_none_or(|d| {
                    linked.contains(&d.local) || d.sees.iter().any(|s| linked.contains(s))
                })
            })
            .cloned()
            .collect();
        for module in others {
            for (k, tr, for_path) in self.impl_heads(&module) {
                if self.impls_done.contains(&(module.clone(), k)) {
                    continue;
                }
                let own_trait = self
                    .package_name(&module, &tr)
                    .is_some_and(|t| t.rsplit_once('.').is_some_and(|(m, _)| m == module));
                let linked_type = self
                    .package_name(&module, &for_path)
                    .is_some_and(|ty| self.homes.contains_key(&ty));
                if own_trait && linked_type {
                    self.impls_done.insert((module.clone(), k));
                    due.push((module.clone(), k));
                }
            }
        }
        due
    }

    /// The impls of `module`, by position, with the trait and the path of the type as written.
    fn impl_heads(&mut self, module: &str) -> Vec<(usize, j::Path, j::Path)> {
        let Some(m) = self.module(module) else {
            return Vec::new();
        };
        m.items
            .iter()
            .enumerate()
            .filter_map(|(k, it)| match &it.kind {
                j::ItemKind::Impl(i) => Some((
                    k,
                    i.trait_.clone(),
                    match &i.for_ty {
                        j::Type::Named { path, .. } => path.clone(),
                        _ => Vec::new(),
                    },
                )),
                _ => None,
            })
            .collect()
    }

    /// The name in the linked module of the trait or type `path` as `module` writes it, when it
    /// is an item of the package or a dependency, the key of `homes` once it is linked; `None`
    /// for std's and built-in ones.
    fn package_name(&mut self, module: &str, path: &[String]) -> Option<String> {
        match path {
            [] => None,
            [n] => {
                let (own, own_types, ..) = self.own_names_of(module);
                (own.contains(n) || own_types.contains(n)).then(|| format!("{module}.{n}"))
            }
            _ => {
                let outer = self.enter(module);
                let (locals, tparams) = (
                    std::mem::take(&mut self.locals),
                    std::mem::take(&mut self.tparams),
                );
                let found = self
                    .split(path)
                    .and_then(|(m, rest)| Some((m, rest.first()?.clone())));
                (self.locals, self.tparams) = (locals, tparams);
                if let Some((names, heads)) = outer {
                    self.names = names;
                    self.heads = heads;
                }
                found.map(|(mut m, mut item)| {
                    for _ in 0..16 {
                        match self.follow_reexport(&m, &item) {
                            Some(Ok(t)) => (m, item) = t,
                            _ => break,
                        }
                    }
                    if m == self.env.this {
                        item
                    } else {
                        format!("{m}.{item}")
                    }
                })
            }
        }
    }

    /// The copy of the impl at position `k` among the items of `module`.
    fn pull_impl(&mut self, module: &str, k: usize) -> j::Item {
        let mut it = self
            .module(module)
            .expect("a module an item is copied from is loaded")
            .items[k]
            .clone();
        self.rewrite_in(module, &mut it);
        if let j::ItemKind::Impl(i) = &it.kind {
            self.homes.insert(
                impl_key(i),
                Declared {
                    home: self.home(module),
                    vis: it.vis,
                    newtype: false,
                },
            );
        }
        if !self.unit.contains_key(module) {
            it.vis = j::Vis::Private;
        }
        it
    }

    // ---- the walk -------------------------------------------------------------------------

    fn sp(&self, s: &mut Span) {
        if self.shift {
            s.line += self.offset;
            s.end_line += self.offset;
        }
    }

    fn items(&mut self, items: &mut [j::Item]) {
        for it in items {
            self.sp(&mut it.span);
            self.sp(&mut it.name_span);
            self.site = it.name_span;
            self.locals.clear();
            self.tparams.clear();
            self.exported = None;
            for k in 0..it.decorators.len() {
                self.site = crate::decorators::decorator_span(it, k);
                self.decorator(&mut it.decorators[k]);
            }
            self.site = it.name_span;
            self.exported = (it.vis == j::Vis::Pub
                && self.at.is_none()
                && matches!(
                    it.kind,
                    j::ItemKind::Func(_)
                        | j::ItemKind::Record(_)
                        | j::ItemKind::Const { .. }
                        | j::ItemKind::Type(_)
                        | j::ItemKind::Trait(_)
                ))
            .then(|| it.kind.name().to_owned());
            let owner = self.exported.clone();
            match &mut it.kind {
                j::ItemKind::Func(f) => self.func(f),
                j::ItemKind::Record(r) => {
                    self.tps(&mut r.tparams);
                    for f in &mut r.fields {
                        self.record_field(f);
                    }
                }
                j::ItemKind::Type(t) => {
                    self.tps(&mut t.tparams);
                    match &mut t.rhs {
                        j::TypeRhs::Sum(vs) => {
                            for v in vs {
                                for f in &mut v.fields {
                                    self.field(f);
                                }
                            }
                        }
                        j::TypeRhs::Alias(ts) => ts.iter_mut().for_each(|t| self.ty(t)),
                        j::TypeRhs::Newtype(t) => self.ty(t),
                        j::TypeRhs::Caps(_) => {}
                    }
                    if let Some(w) = &mut t.where_ {
                        self.exported = None;
                        self.expr(w);
                    }
                }
                j::ItemKind::Const { ty, value, .. } => {
                    self.ty(ty);
                    self.exported = None;
                    self.expr(value);
                }
                j::ItemKind::Trait(t) => {
                    self.tps(&mut t.tparams);
                    t.supers.iter_mut().for_each(|b| self.bound(b));
                    for (_, f) in &mut t.sigs {
                        self.exported = owner.clone();
                        self.locals.clear();
                        self.func(f);
                    }
                    // A `derived` body is not part of the trait's interface.
                    for (_, f) in t.derived.iter_mut().flatten() {
                        self.exported = None;
                        self.locals.clear();
                        self.func(f);
                    }
                }
                j::ItemKind::Impl(i) => {
                    // A method inherits the visibility of its trait or type (RFC 0084 D3).
                    self.tps(&mut i.tparams);
                    let public = self.at.is_none() && self.impl_is_pub(i);
                    let owner = public
                        .then(|| format!("{} for {}", i.trait_.join("."), ty_name(&i.for_ty)));
                    self.ty(&mut i.for_ty);
                    i.args.iter_mut().for_each(|t| self.ty(t));
                    i.assoc.iter_mut().for_each(|(_, t)| self.ty(t));
                    // `impl m.Tr for T` names a trait of module `m`, copied in as a derive's is;
                    // a copied impl's bare `Tr` is one of its own module's.
                    let path = i.trait_.clone();
                    if let Some((module, [tr])) = self.split(&path) {
                        i.trait_ = vec![self.resolve(&module, tr, self.site)];
                    } else {
                        self.own_ref(&mut i.trait_);
                    }
                    for (_, f) in i.fns.iter_mut().chain(&mut i.subs) {
                        self.exported = owner.clone();
                        self.locals.clear();
                        self.func(f);
                    }
                }
                j::ItemKind::Extern(x) => {
                    for xi in &mut x.items {
                        self.xitem(xi);
                    }
                }
                _ => {}
            }
        }
    }

    /// The types an extern declaration names.
    fn xitem(&mut self, xi: &mut j::XItem) {
        match xi {
            j::XItem::Fn {
                name_span,
                params,
                ret,
                ..
            } => {
                self.sp(name_span);
                for p in params {
                    self.sp(&mut p.ty_span);
                    self.ty(&mut p.ty);
                }
                if let Some((t, at)) = ret {
                    self.sp(at);
                    self.ty(t);
                }
            }
            j::XItem::Static { ty, ty_span, .. } => {
                self.sp(ty_span);
                self.ty(ty);
            }
            j::XItem::Type { .. } => {}
        }
    }

    /// An application of an attribute function (RFC 0104 D6): `@m.f` names the function `f` of
    /// module `m`, and a bare `@f` on a copied item names one of the item's own module. The path
    /// becomes the one qualified name the function is copied in under. Other decorators stay.
    fn decorator(&mut self, d: &mut j::Decorator) {
        // `@derive(m.Tr)` names a trait of module `m`, whose `derived` block comes with it.
        if d.path == ["derive"] {
            for a in d.args.iter_mut().flatten() {
                self.arg(a);
            }
            return;
        }
        let target = match self.split(&d.path) {
            Some((module, [item])) => Some((module, item.clone())),
            Some(_) => None,
            None => match (&self.at, d.path.as_slice()) {
                (Some(m), [f]) => Some((m.clone(), f.clone())),
                _ => None,
            },
        };
        let Some((module, item)) = target else { return };
        let Some((module, item)) = self.attribute_fn(&module, &item) else {
            return;
        };
        d.path = if module == self.env.this {
            vec![item]
        } else {
            self.check_visible(&module, &item, self.site);
            self.used.insert(module.clone());
            self.need(&module, &item);
            vec![format!("{module}.{item}")]
        };
        for a in d.args.iter_mut().flatten() {
            self.arg(a);
        }
    }

    /// The module and name of the `@attribute` function that `item` of `module` is, through any
    /// `pub use`.
    fn attribute_fn(&mut self, module: &str, item: &str) -> Option<(String, String)> {
        let (mut module, mut item) = (module.to_owned(), item.to_owned());
        for _ in 0..16 {
            match self.reexported(&module, &item, self.site) {
                Some(t) => (module, item) = t,
                None => break,
            }
        }
        let items = if module == self.env.this {
            &self.own_items[..]
        } else {
            &self.module(&module)?.items[..]
        };
        items
            .iter()
            .any(|it| it.kind.name() == item && is_attribute(it))
            .then_some((module, item))
    }

    /// Whether the trait or the type of an `impl` in the module being elaborated is `pub`.
    fn impl_is_pub(&mut self, i: &j::Impl) -> bool {
        let for_path = match &i.for_ty {
            j::Type::Named { path, .. } => Some(path.clone()),
            _ => None,
        };
        [Some(i.trait_.clone()), for_path]
            .into_iter()
            .flatten()
            .any(|p| self.path_vis(&p) == Some(j::Vis::Pub))
    }

    fn path_vis(&mut self, path: &[String]) -> Option<j::Vis> {
        match self.split(path) {
            Some((module, [item])) if module == self.env.this => item_vis(&self.own_items, item),
            Some((module, [item])) => self.module(&module).and_then(|m| item_vis(&m.items, item)),
            Some(_) => None,
            None => match path {
                [item] => item_vis(&self.own_items, item),
                _ => None,
            },
        }
    }

    fn tps(&mut self, ps: &mut [j::TParam]) {
        for p in ps.iter() {
            let (j::TParam::Type { name, .. } | j::TParam::Value { name, .. }) = p;
            self.tparams.insert(name.clone());
        }
        for p in ps {
            let j::TParam::Type { bounds, .. } = p else {
                continue;
            };
            bounds.iter_mut().for_each(|b| self.bound(b));
        }
    }

    fn bound(&mut self, b: &mut j::Bound) {
        if let j::Bound::Path { path, args } = b {
            self.trait_path(path);
            args.iter_mut().for_each(|t| self.ty(t));
        }
    }

    /// A trait a bound or a supertrait list names resolves as a type's path does.
    fn trait_path(&mut self, p: &mut j::Path) {
        let mut named = j::Type::Named {
            path: std::mem::take(p),
            args: Vec::new(),
        };
        self.ty(&mut named);
        if let j::Type::Named { path, .. } = named {
            *p = path;
        }
    }

    /// A record field that is not `pub` is outside the exported API, so R1134 does not bind its
    /// type (RFC 0103 D1.5); a variant field has its sum's visibility.
    fn record_field(&mut self, f: &mut j::Field) {
        let exported = self.exported.take_if(|_| f.vis != j::Vis::Pub);
        self.field(f);
        if exported.is_some() {
            self.exported = exported;
        }
    }

    fn field(&mut self, f: &mut j::Field) {
        self.sp(&mut f.ty_span);
        self.ty(&mut f.ty);
        if let Some(d) = &mut f.default {
            let exported = self.exported.take();
            self.expr(d);
            self.exported = exported;
        }
    }

    fn func(&mut self, f: &mut j::FuncDef) {
        self.sp(&mut f.name_span);
        if self.exported.is_some() {
            self.site = f.name_span;
        }
        self.tps(&mut f.tparams);
        // A name bound anywhere in the function is a local throughout: bare names are resolved
        // flow-insensitively, so a local that shares a module item's name wins.
        let mut probe = Linker::bare(self.env);
        probe.collect(&mut f.clone());
        self.locals = probe.locals;
        for p in &mut f.params {
            if let j::Param::Value {
                span, ty, default, ..
            } = p
            {
                self.sp(span);
                self.ty(ty);
                if let Some(d) = default {
                    self.expr(d);
                }
            } else if let j::Param::Pack { ty, .. } = p {
                self.ty(ty);
            }
        }
        if let Some(r) = &mut f.ret {
            if let Some(t) = &mut r.ty {
                self.ty(t);
            }
            r.fail.iter_mut().for_each(|t| self.ty(t));
        }
        self.exported = None;
        if let Some(b) = &mut f.body {
            for c in &mut b.contracts {
                match c {
                    j::Contract::Pre(e) | j::Contract::Post(e) | j::Contract::Decreases(e) => {
                        self.expr(e)
                    }
                    j::Contract::Cost { steps, alloc } => {
                        for e in steps.iter_mut().chain(alloc) {
                            self.expr(e);
                        }
                    }
                    j::Contract::Ex { expr, with, .. } => {
                        self.expr(expr);
                        for (_, e) in with {
                            self.expr(e);
                        }
                    }
                }
            }
            self.stmts(&mut b.stmts);
        }
    }

    /// The names a function binds, into `locals`; nothing is rewritten.
    fn collect(&mut self, f: &mut j::FuncDef) {
        for p in &f.params {
            match p {
                j::Param::Value { name, .. } | j::Param::Pack { name, .. } => {
                    self.locals.insert(name.clone());
                }
                j::Param::Slash => {}
            }
        }
        if let Some(b) = &mut f.body {
            self.stmts(&mut b.stmts);
        }
    }

    fn bind(&mut self, n: &str) {
        self.locals.insert(n.to_owned());
    }

    fn block(&mut self, b: &mut j::Block) {
        self.stmts(&mut b.stmts);
    }

    fn stmts(&mut self, ss: &mut [j::Stmt]) {
        for s in ss {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &mut j::Stmt) {
        use j::StmtKind as K;
        self.sp(&mut s.span);
        self.site = s.span;
        match &mut s.kind {
            K::Expr(e) | K::Yield(e) | K::Become(e) | K::Fail(e) | K::Assert(e) => self.expr(e),
            K::Assign { target, ty, value } => {
                if let j::ExprKind::Name(n) = &target.kind {
                    self.bind(&n.clone());
                }
                self.target(target);
                if let Some(t) = ty {
                    self.ty(t);
                }
                self.expr(value);
            }
            K::AugAssign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            K::Ghost { name, ty, value } => {
                self.bind(&name.clone());
                if let Some(t) = ty {
                    self.ty(t);
                }
                self.expr(value);
            }
            K::Bind {
                target,
                target_span,
                ty,
                value,
                ..
            } => {
                self.bind(&target.clone());
                self.sp(target_span);
                if let Some(t) = ty {
                    self.ty(t);
                }
                self.expr(value);
            }
            K::Return(e) => {
                if let Some(e) = e {
                    self.expr(e);
                }
            }
            K::Unsafe(b) => self.stmts(b),
            K::StageIf { cond, then, els } => {
                self.expr(cond);
                self.stmts(then);
                if let Some(e) = els {
                    self.stmts(e);
                }
            }
            K::StageFor { target, iter, body } => {
                self.bind(&target.clone());
                self.expr(iter);
                self.stmts(body);
            }
            K::If { arms, els } => {
                for (c, b) in arms {
                    self.expr(c);
                    self.block(b);
                }
                if let Some(b) = els {
                    self.block(b);
                }
            }
            K::While {
                cond,
                contracts,
                body,
                ..
            } => {
                self.expr(cond);
                self.loop_contracts(contracts);
                self.stmts(body);
            }
            K::For {
                target,
                iter,
                contracts,
                body,
                ..
            } => {
                for t in target.iter() {
                    self.bind(t);
                }
                self.expr(iter);
                self.loop_contracts(contracts);
                self.stmts(body);
            }
            K::Match { scrutinee, cases } => {
                self.expr(scrutinee);
                for c in cases {
                    self.sp(&mut c.span);
                    self.site = c.span;
                    self.pat(&mut c.pat);
                    if let Some(g) = &mut c.guard {
                        self.expr(g);
                    }
                    self.block(c.body_mut());
                }
            }
            K::With { kind, body } => {
                match kind {
                    j::WithKind::Bind(n, e) => {
                        self.bind(&n.clone());
                        self.expr(e);
                    }
                    j::WithKind::Deadline(e)
                    | j::WithKind::Timeout(e)
                    | j::WithKind::Shield(e)
                    | j::WithKind::Supervisor(e) => self.expr(e),
                }
                self.block(body);
            }
            K::Par { limit, body, .. } => {
                if let Some(l) = limit {
                    self.expr(l);
                }
                match body {
                    j::ParBody::Block(b) => self.stmts(b),
                    j::ParBody::For {
                        target,
                        iter,
                        contracts,
                        body,
                    } => {
                        for t in target.iter() {
                            self.bind(t);
                        }
                        self.expr(iter);
                        self.loop_contracts(contracts);
                        self.stmts(body);
                    }
                }
            }
            K::Select(arms) => {
                for a in arms {
                    self.sp(&mut a.span);
                    self.expr(&mut a.op);
                    if let Some(p) = &mut a.pat {
                        self.pat(p);
                    }
                    self.block(&mut a.body);
                }
            }
            K::Reveal(_)
            | K::Break
            | K::Continue
            | K::BreakTo(_)
            | K::ContinueTo(_)
            | K::Pass
            | K::Unreachable
            | K::Asm { .. } => {}
        }
    }

    fn loop_contracts(&mut self, cs: &mut [j::LoopContract]) {
        for c in cs {
            let (j::LoopContract::Invariant(e) | j::LoopContract::Decreases(e)) = c;
            self.expr(e);
        }
    }

    /// An assignment target: a bare name is a binding, not a reference.
    fn target(&mut self, e: &mut j::Expr) {
        match &mut e.kind {
            j::ExprKind::Name(_) => self.sp(&mut e.span),
            j::ExprKind::Tuple(es) => {
                for x in es {
                    if let j::ExprKind::Name(n) = &x.kind {
                        self.bind(&n.clone());
                    }
                    self.target(x);
                }
            }
            _ => self.expr(e),
        }
    }

    fn pat(&mut self, p: &mut j::Pat) {
        match p {
            j::Pat::Wild => {}
            j::Pat::Lit(e) => self.expr(e),
            j::Pat::Tuple(ps) => ps.iter_mut().for_each(|p| self.pat(p)),
            j::Pat::As(p, n) => {
                self.bind(&n.clone());
                self.pat(p);
            }
            j::Pat::Path { path, args } => {
                if let Some((module, item)) = self.split(path)
                    && let [item] = item
                {
                    let r = self.resolve(&module, item, self.site);
                    *path = vec![r];
                } else if path.len() == 1 && args.is_none() {
                    // A bare name is a binding unless it is a variant or constant.
                    let n = path[0].clone();
                    if self.variants.contains_key(&n) || self.own.contains(&n) {
                        self.own_value(path);
                    } else {
                        self.bind(&n);
                    }
                } else if path.len() == 1 {
                    self.own_value(path);
                }
                for (_, p) in args.iter_mut().flatten() {
                    self.pat(p);
                }
            }
        }
    }

    /// [`Self::own_ref`] where a value or a pattern is written: a variant that has its sum's name
    /// keeps it, as every variant does.
    fn own_value(&mut self, path: &mut Vec<String>) {
        if let (Some(m), [n]) = (self.at.clone(), path.as_slice())
            && !self.locals.contains(n)
            && self.own_heads.contains(n)
        {
            self.need(&m, &n.clone());
        } else {
            self.own_ref(path);
        }
    }

    /// A bare name written inside a sibling module: qualified when it names one of its items.
    fn own_ref(&mut self, path: &mut Vec<String>) {
        let (Some(m), [n]) = (self.at.clone(), path.as_slice()) else {
            return;
        };
        if self.locals.contains(n) {
            return;
        }
        if self.own.contains(n) || self.own_types.contains(n) {
            let n = n.clone();
            self.need(&m, &n);
            *path = vec![format!("{m}.{n}")];
        } else {
            self.bare.insert((m.clone(), n.clone()));
            // It may be a name an application of the module adds: the applications are copied
            // (RFC 0104 D4), as a unit holds them already.
            if !self.unit.contains_key(&m) && self.applies(&m) {
                let n = n.clone();
                self.need(&m, &n);
            }
        }
    }

    /// Whether an item of `module` carries an application of an attribute function.
    fn applies(&mut self, module: &str) -> bool {
        if let Some(&a) = self.applying.get(module) {
            return a;
        }
        let a = self.module(module).is_some_and(|m| {
            let fns: HashSet<&str> = m
                .items
                .iter()
                .filter(|it| is_attribute(it))
                .map(|it| it.kind.name())
                .collect();
            m.items.iter().any(|it| {
                it.decorators.iter().any(|d| match d.path.as_slice() {
                    [f] => fns.contains(f.as_str()),
                    _ => true,
                })
            })
        });
        self.applying.insert(module.to_owned(), a);
        a
    }

    /// `x.at(...)` in a copy, where `at` is a free subscript of the copy's module: the copied
    /// subscript, by its copied name.
    fn own_sub(&mut self, f: &mut j::Expr) {
        let Some(m) = self.at.clone() else {
            return;
        };
        if Self::spelled(f).is_some_and(|p| self.split(&p).is_some()) {
            return;
        }
        if let j::ExprKind::Attr(_, n, _) = &mut f.kind
            && self.own_subs.contains(n.as_str())
        {
            let sub = std::mem::take(n);
            self.need(&m, &sub);
            *n = format!("{m}.{sub}");
        }
    }

    fn ty(&mut self, t: &mut j::Type) {
        match t {
            j::Type::Named { path, args } => {
                if let Some((module, item)) = self.split(path)
                    && let [item] = item
                    && !self.tparams.contains(&path[0])
                {
                    *path = if module == self.env.this {
                        self.check_exported(&module, item);
                        vec![item.clone()]
                    } else {
                        self.check_visible(&module, item, self.site);
                        self.check_exported(&module, item);
                        self.used.insert(module.clone());
                        self.need(&module, item);
                        vec![format!("{module}.{item}")]
                    };
                } else if path.len() == 1 && !self.tparams.contains(&path[0]) {
                    let this = self.env.this.clone();
                    self.check_exported(&this, &path[0]);
                    self.own_ref(path);
                }
                self.targs(args);
            }
            j::Type::Callable {
                params, ret, fail, ..
            } => {
                params.iter_mut().for_each(|t| self.ty(t));
                self.ty(ret);
                fail.iter_mut().for_each(|t| self.ty(t));
            }
            j::Type::Dyn { args, .. } => self.targs(args),
            j::Type::Call { path, args } => {
                // `m.f(args)` applies the type function `f` of module `m`, copied in under
                // that name as any function is.
                if let Some((module, [item])) = self.split(path)
                    && module != self.env.this
                {
                    self.check_visible(&module, &item.clone(), self.site);
                    self.used.insert(module.clone());
                    self.need(&module, item);
                    *path = vec![format!("{module}.{item}")];
                }
                for a in args {
                    self.arg(a);
                }
            }
            j::Type::None => {}
        }
    }

    fn targs(&mut self, args: &mut [j::TArg]) {
        for a in args {
            if let j::TArg::Type(t) = a {
                self.ty(t);
            }
        }
    }

    fn arg(&mut self, a: &mut j::Arg) {
        self.sp(&mut a.span);
        match &mut a.kind {
            j::ArgKind::Expr(e) | j::ArgKind::Ref(e) | j::ArgKind::Become(e) => self.expr(e),
        }
    }

    /// The dotted path an `Attr` chain over a name spells.
    fn spelled(e: &j::Expr) -> Option<Vec<String>> {
        match &e.kind {
            j::ExprKind::Name(n) => Some(vec![n.clone()]),
            j::ExprKind::Attr(inner, n, _) => {
                let mut p = Self::spelled(inner)?;
                p.push(n.clone());
                Some(p)
            }
            _ => None,
        }
    }

    fn expr(&mut self, e: &mut j::Expr) {
        use j::ExprKind as K;
        self.sp(&mut e.span);
        if let Some(module) = self.reflected_module(e) {
            match self.module_info(&module, e.span) {
                Ok(info) => *e = info,
                Err(what) => {
                    self.error.get_or_insert(LinkError {
                        what,
                        code: None,
                        at: Some(e.span),
                    });
                }
            }
            return;
        }
        if let K::Attr(..) = &e.kind
            && let Some(path) = Self::spelled(e)
            && let Some((module, item)) = self.split(&path)
            && let [item] = item
        {
            let r = self.resolve(&module, item, e.span);
            e.kind = K::Name(r);
            return;
        }
        match &mut e.kind {
            K::Name(n) => {
                if !self.locals.contains(n.as_str()) {
                    let mut p = vec![n.clone()];
                    self.own_value(&mut p);
                    *n = p.pop().unwrap_or_default();
                }
            }
            K::Lit(_) | K::Hole | K::Wild => {}
            K::FStr { pieces, .. } => {
                for p in pieces {
                    if let j::FPiece::Expr(e, _) = p {
                        self.expr(e);
                    }
                }
            }
            K::Tuple(es) | K::List(es) | K::Set(es) => es.iter_mut().for_each(|e| self.expr(e)),
            K::Dict(kv) => {
                for (k, v) in kv {
                    self.expr(k);
                    self.expr(v);
                }
            }
            K::Comp {
                elem,
                value,
                target,
                iter,
                cond,
                ..
            } => {
                for t in target.iter() {
                    self.bind(t);
                }
                self.expr(elem);
                if let Some(v) = value {
                    self.expr(v);
                }
                self.expr(iter);
                if let Some(c) = cond {
                    self.expr(c);
                }
            }
            K::Attr(inner, _, s) => {
                self.sp(s);
                match &mut inner.kind {
                    // `T.V` names the type, also where a variant has its name.
                    K::Name(n) if self.own_heads.contains(n.as_str()) => {
                        let mut p = vec![n.clone()];
                        self.own_ref(&mut p);
                        *n = p.pop().unwrap_or_default();
                        self.sp(&mut inner.span);
                    }
                    _ => self.expr(inner),
                }
            }
            K::Call(f, args) => {
                self.own_sub(f);
                self.expr(f);
                args.iter_mut().for_each(|a| self.arg(a));
            }
            K::Index(a, b) | K::Binary(_, a, b) | K::Compare(_, a, b) => {
                self.expr(a);
                self.expr(b);
            }
            K::Slice(a, parts, _) => {
                self.expr(a);
                for p in parts.iter_mut().flatten() {
                    self.expr(p);
                }
            }
            K::Try(a)
            | K::Unary(_, a)
            | K::Not(a)
            | K::Reify(a)
            | K::Stage(a)
            | K::Reflect(a, _) => self.expr(a),
            K::Cond { then, cond, els } => {
                self.expr(then);
                self.expr(cond);
                self.expr(els);
            }
            K::Fallback(a, fb) => {
                self.expr(a);
                match &mut **fb {
                    j::Fallback::Value(e) | j::Fallback::Fail(e) => self.expr(e),
                    j::Fallback::Bind(n, e) => {
                        self.bind(&n.clone());
                        self.expr(e);
                    }
                    j::Fallback::Return(e) => {
                        if let Some(e) = e {
                            self.expr(e);
                        }
                    }
                    j::Fallback::Block(n, ss) => {
                        if let Some(n) = n {
                            self.bind(&n.clone());
                        }
                        self.stmts(ss);
                    }
                    j::Fallback::Break | j::Fallback::Continue => {}
                }
            }
            K::Lambda(ps, body) => {
                for p in ps.iter() {
                    self.bind(p);
                }
                self.expr(body);
            }
            K::Cast(a, t) => {
                self.expr(a);
                self.ty(t);
            }
        }
    }
}
