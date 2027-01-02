//! The API of one version of a package: what its checked modules export, in one form for Yan, Yan
//! Agent and Yan Core (20.6).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};

use yan_core::ast::{self as y, Type};
use yan_core::facts::{Decl, decls, facts};
use yan_core::type_text;
use yan_db::{Database, Front, Loaded, Root};
use yan_hir as j;
use yan_yag::{print_expr, print_type};

/// What one version exports.
#[derive(Default)]
pub struct Api {
    /// The `pub` items, by `module.name`.
    pub items: BTreeMap<String, Pub>,
    /// The impls a dependent can rely on, by `Trait for Type`, written and derived, each with the
    /// bounds of its type parameters; a derived one sets its own.
    pub impls: BTreeMap<String, Option<BTreeSet<String>>>,
    /// `pub use` aliases, by `module.name`, with their targets.
    pub aliases: BTreeMap<String, String>,
    /// The symbols of `@export`, each with what C code relies on.
    pub exports: BTreeMap<String, String>,
    /// The dependencies whose types or traits the API names, by `@org/name`, with their majors.
    pub dependencies: BTreeMap<String, String>,
    /// The texts of the modules, by file, and the requirements under `package.yag`, for a change
    /// that the API does not show.
    pub sources: BTreeMap<String, String>,
}

pub struct Pub {
    pub kind: Kind,
    pub deprecated: bool,
    /// `@preview`: outside the compatibility promise.
    pub preview: bool,
    pub non_exhaustive: bool,
    /// `@layout(...)`, as written.
    pub layout: Option<String>,
    /// It derives `Wire`, so old data lacks a field that a new version adds.
    pub wire: bool,
}

pub enum Kind {
    Fn(Sig),
    Record {
        tparams: Vec<TParam>,
        fields: Vec<Field>,
        auto: Auto,
    },
    Sum {
        tparams: Vec<TParam>,
        /// Each variant with its fields' text.
        variants: Vec<String>,
        auto: Auto,
    },
    Trait(Trait),
    /// An alias, a newtype, a constant or a `Lazy`: its text says all of it.
    Other {
        what: &'static str,
        text: String,
        auto: Auto,
    },
}

/// A signature, its names and types spelled as the checker resolved them.
#[derive(Default)]
pub struct Sig {
    /// `fn`, `gen`, `sub` or `lemma`.
    pub what: &'static str,
    pub is_unsafe: bool,
    pub unordered: bool,
    pub tparams: Vec<TParam>,
    pub params: Vec<Param>,
    pub ret: String,
    pub from: Vec<String>,
    pub fail: BTreeSet<String>,
    pub caps: BTreeSet<String>,
    pub pre: Vec<String>,
    pub post: Vec<String>,
    pub ex: Vec<String>,
}

#[derive(PartialEq)]
pub struct TParam {
    pub kind: String,
    pub bounds: BTreeSet<String>,
}

pub struct Param {
    /// Convention, name and type; without the name where it is positional only.
    pub text: String,
    pub default: bool,
}

pub struct Field {
    pub public: bool,
    /// Name and type.
    pub text: String,
    /// Old data without the field still decodes: the field has a default or is optional (R875).
    pub absent: bool,
}

pub struct Trait {
    pub is_unsafe: bool,
    pub tparams: Vec<TParam>,
    pub supers: BTreeSet<String>,
    pub assoc: Vec<String>,
    /// Each method with whether it has a default.
    pub methods: BTreeMap<String, (Sig, bool)>,
}

/// The auto traits of a type (6.4), its parameters taken as having all three.
#[derive(Clone, Copy, PartialEq)]
pub struct Auto {
    pub send: bool,
    pub sync: bool,
    pub freeze: bool,
}

/// Reads the package, or the bare directory of modules, at `root`. An error of a module is an
/// error here: a version that does not check has no API to compare.
pub fn read(root: &Path) -> Result<Api, String> {
    let mut db = Database::new(false, false);
    let mut out = Api::default();
    let deps = dependencies(root);
    let mut private = HashSet::new();
    // What a release of its own can change without a module changing.
    let manifest = crate::lock::manifest_at(root).unwrap_or_default();
    let requires = manifest.dependencies.join(" ");
    out.sources.insert("package.yag".into(), requires);
    let mut modules = Vec::new();
    for (place, module, file) in sources(root)? {
        let f = db.open(&file)?;
        let text = f.text(&db).clone();
        let hir = match yan_db::front(&db, f).as_ref().map_err(Clone::clone)? {
            Front::Hir(h, _) => Some(h.clone()),
            Front::Yir(_) => None,
            Front::Stopped(ds) => return Err(stops(ds)),
        };
        if let Some(h) = &hir {
            db.file(&file, &without_marks(h, &text));
        }
        let name = file.strip_prefix(root).unwrap_or(&file).display();
        out.sources.insert(name.to_string(), text);
        // Nothing imports a binary's module (RFC 0084 D2).
        if place != Root::Bin {
            modules.push((place, module, f, hir));
        }
    }
    let mut ffi = BTreeMap::new();
    for (place, module, f, hir) in &modules {
        let found = yan_db::diagnostics(&db, *f)
            .as_ref()
            .map_err(Clone::clone)?;
        if yan_db::has_error(found) {
            return Err(stops(found));
        }
        let core = match yan_db::load(&db, *f).as_ref().map_err(Clone::clone)? {
            Loaded::Ready(m, ..) => m,
            Loaded::Stopped(ds) => return Err(stops(ds)),
        };
        let reader = Reader::new(module, core, hir.as_ref(), &deps);
        private.extend(reader.private());
        let src = std::mem::take(&mut out.items);
        reader.read(&mut out);
        if *place == Root::Ffi {
            ffi.append(&mut out.items);
        }
        out.items.extend(src);
    }
    out.reach(&mut ffi);
    private.extend(ffi.into_keys());
    // No dependent can name a private type or trait, so its impls are no part of the API.
    let hidden = |key: &str| words(key).any(|w| private.contains(w));
    out.impls.retain(|key, _| !hidden(key));
    let named: BTreeSet<String> = out
        .texts()
        .into_iter()
        .flat_map(|t| words(t).map(package_of))
        .collect();
    out.dependencies = deps
        .into_values()
        .filter(|(name, _)| named.contains(name))
        .collect();
    Ok(out)
}

/// The modules of the version at `root`: those of `src/`, `ffi/` and `bin/`, or every file of a bare
/// directory.
fn sources(root: &Path) -> Result<Vec<(Root, String, PathBuf)>, String> {
    if root.join("src").is_dir() {
        let (modules, _) = yan_db::scan_layout(root);
        let own = |m: &yan_db::PackageModule| !m.root.is_black_box();
        let named = |m: yan_db::PackageModule| (m.root, m.path.join("."), m.file);
        return Ok(modules.into_iter().filter(own).map(named).collect());
    }
    let bare = crate::test::modules(root)?.into_iter();
    Ok(bare
        .filter(|(_, file)| !file.ends_with("package.yag"))
        .map(|(module, file)| (Root::Src, module, file))
        .collect())
}

fn stops(ds: &[yan_diag::Diagnostic]) -> String {
    let first = ds.iter().find(|d| d.severity == yan_diag::Severity::Error);
    let lines = yan_diag::render_lines(first.map_or(ds, std::slice::from_ref));
    yan_diag::message("semver.does_not_check", &[("error", &lines.join("; "))])
}

/// `text` without the marks that the table reads and the elaborator does not take yet (#4885);
/// every other line keeps its place.
fn without_marks(m: &j::Module, text: &str) -> String {
    let marked = |line: usize| {
        let mut ds = m.items.iter().flat_map(|it| &it.decorators);
        ds.any(|d| {
            let mark = d.path == ["non_exhaustive"] || d.path == ["preview"];
            mark && (d.span.line..=d.span.end_line).contains(&(line as u32 + 1))
        })
    };
    let lines = text.split('\n').enumerate();
    lines
        .map(|(i, l)| if marked(i) { "" } else { l })
        .collect::<Vec<_>>()
        .join("\n")
}

/// The packages that the manifest at `root` requires, by their name in its modules, each with its
/// `@org/name` and its major.
fn dependencies(root: &Path) -> HashMap<String, (String, String)> {
    let manifest = crate::lock::manifest_at(root).unwrap_or_default();
    let normal = (manifest.dep_names.into_iter()).filter(|d| d.kind == yan_elab::DepKind::Normal);
    normal
        .filter_map(|d| Some((d.local, yan_db::closure::requirement(&d.requirement)?)))
        .collect()
}

/// The dotted names in `text`, with the `@org/name:` of one from another package.
fn words(text: &str) -> impl Iterator<Item = &str> {
    let part = |c: char| c.is_alphanumeric() || "_.$@/:-".contains(c);
    text.split(move |c| !part(c)).filter(|w| !w.is_empty())
}

fn package_of(word: &str) -> String {
    word.split_once(':').map_or("", |(p, _)| p).to_owned()
}

/// One module of the version.
struct Reader<'a> {
    module: &'a str,
    core: &'a y::Module,
    /// `None` for a module written in Yan Core.
    hir: Option<&'a j::Module>,
    deps: &'a HashMap<String, (String, String)>,
    /// The names of the module's own items.
    own: HashSet<String>,
    decls: HashMap<String, Decl>,
}

impl<'a> Reader<'a> {
    fn new(
        module: &'a str,
        core: &'a y::Module,
        hir: Option<&'a j::Module>,
        deps: &'a HashMap<String, (String, String)>,
    ) -> Self {
        let own = match hir {
            Some(h) => h.items.iter().map(|it| it.kind.name().to_owned()).collect(),
            None => core.items.iter().filter_map(path).collect(),
        };
        Reader {
            module,
            core,
            hir,
            deps,
            own,
            decls: decls(&core.items),
        }
    }

    /// The module's items that are not `pub`, by `module.name`.
    fn private(&self) -> Vec<String> {
        let names: Vec<String> = match self.hir {
            Some(h) => (h.items.iter().filter(|it| !it.vis.is_pub()))
                .map(|it| it.kind.name().to_owned())
                .collect(),
            None => (self.core.items.iter().filter(|it| !is_pub(it)))
                .filter_map(path)
                .collect(),
        };
        names
            .iter()
            .map(|n| format!("{}.{n}", self.module))
            .collect()
    }

    /// The module's `pub` items, by name.
    fn items(&self) -> Vec<(String, Pub)> {
        let core: HashMap<String, &y::Item> = (self.core.items.iter())
            .filter(|it| !it.span.is_pulled())
            .filter_map(|it| Some((path(it)?, it)))
            .collect();
        let Some(h) = self.hir else {
            let public = core.into_iter().filter(|(_, it)| is_pub(it));
            return public
                .filter_map(|(n, it)| Some((n, self.item(None, Some(it))?)))
                .collect();
        };
        (h.items.iter().filter(|it| it.vis.is_pub()))
            .filter_map(|it| {
                let name = it.kind.name().to_owned();
                let item = self.item(Some(it), core.get(&name).copied())?;
                Some((name, item))
            })
            .collect()
    }

    /// One item from what was written and what it was elaborated to; either may be missing, as a
    /// `sub` and an alias have no Yan Core of their own.
    fn item(&self, hir: Option<&j::Item>, core: Option<&y::Item>) -> Option<Pub> {
        let none = Vec::new();
        let ds = hir.map_or(&none, |h| &h.decorators);
        let attrs = core.map_or(&[][..], |c| &c.attrs);
        let has = |name: &str| {
            ds.iter().any(|d| d.path == [name]) || attrs.iter().any(|a| a.name == name)
        };
        let other = |what, text, auto| Kind::Other { what, text, auto };
        let kind = match (core.map(|c| &c.kind), hir.map(|h| &h.kind)) {
            (Some(y::ItemKind::Fn(f) | y::ItemKind::Gen(f)), h) => {
                Kind::Fn(self.sig(h.and_then(func), Some(f), ds))
            }
            (Some(y::ItemKind::Record(r)), _) => {
                let (tparams, names) = self.tparams(&r.tparams);
                let fields = r.fields.iter().map(|f| self.field(f, &names)).collect();
                Kind::Record {
                    tparams,
                    fields,
                    auto: self.auto(&r.path, &r.tparams),
                }
            }
            (Some(y::ItemKind::Sum(t)), _) => {
                let (tparams, names) = self.tparams(&t.tparams);
                let variant = |v: &y::Variant| {
                    let fs = v
                        .fields
                        .iter()
                        .flatten()
                        .map(|f| self.field(f, &names).text);
                    format!("{}({})", v.name, fs.collect::<Vec<_>>().join(", "))
                };
                let variants = t.variants.iter().map(variant).collect();
                Kind::Sum {
                    tparams,
                    variants,
                    auto: self.auto(&t.path, &t.tparams),
                }
            }
            (Some(y::ItemKind::Newtype(n)), _) => {
                let (tparams, names) = self.tparams(&n.tparams);
                let pred = n.pred.as_ref().map(yan_core::expr_text).unwrap_or_default();
                let bounds: Vec<String> = tparams.iter().map(TParam::text).collect();
                let text = format!(
                    "[{}] {} where {pred}",
                    bounds.join(", "),
                    self.ty(&n.ty, &names)
                );
                other("newtype", text, self.auto(&n.path, &n.tparams))
            }
            (Some(y::ItemKind::Trait(t)), h) => Kind::Trait(self.trait_(t, h)),
            (Some(y::ItemKind::Const(c)), _) => other(
                "constant",
                self.ty(&c.ty, &[]),
                Auto::of(&self.decls, &c.ty),
            ),
            (Some(y::ItemKind::Lazy(c)), _) => {
                other("lazy", self.ty(&c.ty, &[]), Auto::of(&self.decls, &c.ty))
            }
            (_, Some(j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f))) => {
                Kind::Fn(self.sig(Some(f), None, ds))
            }
            (_, Some(j::ItemKind::Type(t))) => {
                let names: Vec<String> = t.tparams.iter().map(written_name).collect();
                let text = match &t.rhs {
                    j::TypeRhs::Alias(ts) => ts.iter().map(print_type).collect::<Vec<_>>(),
                    j::TypeRhs::Caps(cs) => cs.iter().map(|c| c.path.join(".")).collect(),
                    _ => return None,
                };
                let text = format!("[{}] {}", names.len(), text.join(" | "));
                other("alias", self.canon(&text, &names), Auto::ALL)
            }
            (_, Some(j::ItemKind::Const { ty, .. })) => {
                other("constant", self.canon(&print_type(ty), &[]), Auto::ALL)
            }
            _ => return None,
        };
        let layout = ds.iter().find(|d| d.path == ["layout"]);
        Some(Pub {
            kind,
            deprecated: has("deprecated"),
            preview: has("preview"),
            non_exhaustive: has("non_exhaustive"),
            layout: layout.map(args),
            wire: derives(ds)
                .iter()
                .any(|d| d.rsplit('.').next() == Some("Wire")),
        })
    }

    fn sig(&self, hir: Option<&j::FuncDef>, core: Option<&y::FnDef>, ds: &[j::Decorator]) -> Sig {
        let mut out = Sig {
            what: "function",
            unordered: ds.iter().any(|d| d.path == ["unordered"]),
            ..Sig::default()
        };
        if let Some(f) = core {
            let (tparams, names) = self.tparams(&f.tparams);
            out.tparams = tparams;
            out.is_unsafe = f.is_unsafe;
            for p in &f.params {
                match p {
                    y::Param::Value {
                        comptime,
                        conv,
                        name,
                        ty,
                        ..
                    } => out.params.push(Param {
                        text: format!(
                            "{}{conv:?} {name}: {}",
                            if *comptime { "comptime " } else { "" },
                            self.ty(ty, &names)
                        ),
                        default: false,
                    }),
                    y::Param::Cap { ty, .. } => {
                        out.caps.insert(self.ty(&Type::Named(ty.clone()), &names));
                    }
                }
            }
            out.ret = self.ty(&f.ret, &names);
            out.from = f.from.clone();
            let fail = f.fail.iter().flat_map(|t| match t {
                Type::Union(ts) => ts.iter().collect(),
                t => vec![t],
            });
            out.fail = fail.map(|t| self.ty(t, &names)).collect();
            for c in &f.contracts {
                match c {
                    y::Contract::Requires(e) => out.pre.push(yan_core::expr_text(e)),
                    y::Contract::Ensures(e) => out.post.push(yan_core::expr_text(e)),
                    y::Contract::Example(e, _) => out.ex.push(yan_core::expr_text(e)),
                    _ => {}
                }
            }
        }
        let Some(f) = hir else { return out };
        if core.is_none() {
            out.what = "sub";
            out.is_unsafe = f.unsafe_at.is_some();
            let names: Vec<String> = f.tparams.iter().map(written_name).collect();
            let text = |t: &j::Type| self.canon(&print_type(t), &names);
            out.tparams = f.tparams.iter().map(|p| written_tparam(p, &text)).collect();
            for p in &f.params {
                let text = match p {
                    j::Param::Value { conv, name, ty, .. } => {
                        format!("{conv:?} {name}: {}", text(ty))
                    }
                    j::Param::Slash => continue,
                    j::Param::Pack { name, ty } => format!("*{name}: {}", text(ty)),
                };
                out.params.push(Param {
                    text,
                    default: false,
                });
            }
            if let Some(r) = &f.ret {
                out.ret = r.ty.as_ref().map(text).unwrap_or_default();
                out.from = r.from.clone();
                out.fail = r.fail.iter().map(text).collect();
            }
            if let Some(j::Uses::Caps(cs)) = &f.uses {
                out.caps = cs.iter().map(|c| c.path.join(".")).collect();
            }
        }
        // What is written: the contracts, and the defaults and the `/` that Yan Core leaves out.
        (out.pre, out.post, out.ex) = Default::default();
        for k in f.body.iter().flat_map(|b| &b.contracts) {
            match k {
                j::Contract::Pre(e) => out.pre.push(print_expr(e, 0)),
                j::Contract::Post(e) => out.post.push(print_expr(e, 0)),
                j::Contract::Ex { expr, panics, .. } => {
                    out.ex.push(format!(
                        "{}{}",
                        print_expr(expr, 0),
                        yan_yag::print_ex_panics(panics)
                    ));
                }
                _ => {}
            }
        }
        let slash = f
            .params
            .iter()
            .position(|p| matches!(p, j::Param::Slash))
            .unwrap_or(0);
        for (i, p) in f.params.iter().enumerate() {
            let j::Param::Value { name, default, .. } = p else {
                continue;
            };
            let of = |q: &&mut Param| q.text.split(' ').any(|w| w.strip_suffix(':') == Some(name));
            let Some(q) = out.params.iter_mut().find(of) else {
                continue;
            };
            q.default = default.is_some();
            if i < slash {
                q.text = q.text.replacen(&format!(" {name}:"), " _:", 1);
            }
        }
        out
    }

    fn trait_(&self, t: &y::Trait, hir: Option<&j::ItemKind>) -> Trait {
        let (tparams, names) = self.tparams(&t.tparams);
        let written = match hir {
            Some(j::ItemKind::Trait(h)) => &h.sigs[..],
            _ => &[],
        };
        let method = |f: &y::FnDef| {
            let name = f.path.last().cloned().unwrap_or_default();
            let h = written.iter().find(|(_, h)| h.name == name);
            let sig = self.sig(h.map(|(_, h)| h), Some(f), h.map_or(&[], |(ds, _)| ds));
            (name, (sig, f.body.is_some()))
        };
        Trait {
            is_unsafe: t.is_unsafe,
            tparams,
            supers: t
                .supers
                .iter()
                .map(|s| self.ty(&Type::Named(s.clone()), &names))
                .collect(),
            assoc: t.assoc.clone(),
            methods: t.sigs.iter().map(method).collect(),
        }
    }

    fn field(&self, f: &y::Field, names: &[String]) -> Field {
        Field {
            public: f.vis.is_pub(),
            text: format!("{}: {}", f.name, self.ty(&f.ty, names)),
            absent: f.default.is_some()
                || matches!(&f.ty, y::Type::Named(n) if n.path == ["Option"]),
        }
    }

    /// Type parameters without their names, which no caller writes, and the names.
    fn tparams(&self, ps: &[y::TParam]) -> (Vec<TParam>, Vec<String>) {
        let names: Vec<String> = ps.iter().map(|p| p.name.clone()).collect();
        let one = |p: &y::TParam| TParam {
            kind: format!("{:?}", p.kind),
            bounds: (p.bounds.iter())
                .map(|b| self.ty(&Type::Named(b.clone()), &names))
                .collect(),
        };
        (ps.iter().map(one).collect(), names)
    }

    fn auto(&self, path: &[String], ps: &[y::TParam]) -> Auto {
        // `int` has all three, so what is missing is the type's own.
        let int = || {
            Type::Named(y::Named {
                path: vec!["i64".into()],
                args: Vec::new(),
            })
        };
        let arg = |p: &y::TParam| match p.kind {
            y::Kind::Type => y::TArg::Type(int()),
            _ => y::TArg::Nat("1".into()),
        };
        let args = ps.iter().map(arg).collect();
        Auto::of(
            &self.decls,
            &Type::Named(y::Named {
                path: path.to_vec(),
                args,
            }),
        )
    }

    fn ty(&self, t: &Type, names: &[String]) -> String {
        self.canon(&type_text(t), names)
    }

    /// `text` with each name as every module would know it: a type parameter by its position, an
    /// item of this module under its path, and one of a dependency under its package's name.
    fn canon(&self, text: &str, names: &[String]) -> String {
        let mut out = String::new();
        let mut rest = text;
        while let Some(at) = rest.find(|c: char| c.is_alphabetic() || c == '_') {
            let (before, word) = rest.split_at(at);
            let end = word
                .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.'))
                .unwrap_or(word.len());
            let (word, after) = word.split_at(end);
            out.push_str(before);
            let (first, tail) = word.split_once('.').unwrap_or((word, ""));
            if let Some(i) = names.iter().position(|n| n == word) {
                out.push_str(&format!("${i}"));
            } else if let Some((package, _)) = self.deps.get(first).filter(|_| !tail.is_empty()) {
                out.push_str(&format!("{package}:{tail}"));
            } else if self.own.contains(word) && !after.starts_with(':') {
                out.push_str(&format!("{}.{word}", self.module));
            } else {
                out.push_str(word);
            }
            rest = after;
        }
        out + rest
    }

    /// What C code relies on in the export `f`: its parameters, its result, and each declaration
    /// that they reach, with its layout.
    fn c_signature(&self, f: &y::FnDef) -> String {
        let sig = self.sig(None, Some(f), &[]);
        let mut out: Vec<String> = sig.params.into_iter().map(|p| p.text).collect();
        out.push(format!("-> {}", sig.ret));
        let mut seen = HashSet::new();
        let mut work = vec![out.join(", ")];
        while let Some(text) = work.pop() {
            for it in &self.core.items {
                let Some(name) = path(it) else { continue };
                let known = self.canon(&name, &[]);
                let declares = matches!(
                    it.kind,
                    y::ItemKind::Record(_) | y::ItemKind::Sum(_) | y::ItemKind::Newtype(_)
                );
                if !declares || !words(&text).any(|w| w == known) || !seen.insert(known) {
                    continue;
                }
                let m = y::Module {
                    header: Vec::new(),
                    path: Vec::new(),
                    items: vec![it.clone()],
                };
                let text = self.canon(&yan_core::print(&m), &[]);
                out.push(text.clone());
                work.push(text);
            }
        }
        out.join("; ")
    }

    fn read(&self, out: &mut Api) {
        let key = |name: &str| format!("{}.{name}", self.module);
        for (name, item) in self.items() {
            out.items.insert(key(&name), item);
        }
        for it in &self.core.items {
            match &it.kind {
                y::ItemKind::Impl(i) if !it.span.is_pulled() => {
                    let (params, names) = self.tparams(&i.tparams);
                    let of = Type::Named(i.trait_.clone());
                    let head = format!(
                        "{} for {}",
                        self.ty(&of, &names),
                        self.ty(&i.for_ty, &names)
                    );
                    let bounds = params
                        .into_iter()
                        .enumerate()
                        .flat_map(|(n, p)| p.bounds.into_iter().map(move |b| format!("${n}: {b}")));
                    out.impls.insert(head, Some(bounds.collect()));
                }
                y::ItemKind::Fn(f) if !it.span.is_pulled() => {
                    if let Some(symbol) = symbol(it) {
                        out.exports.insert(symbol, self.c_signature(f));
                    }
                }
                _ => {}
            }
        }
        let Some(h) = self.hir else { return };
        for r in &h.reexports {
            out.aliases.insert(key(&r.name), r.path.join("."));
        }
        for it in &h.items {
            let tparams = match &it.kind {
                j::ItemKind::Record(r) => &r.tparams,
                j::ItemKind::Type(t) => &t.tparams,
                _ => continue,
            };
            let args: Vec<String> = (0..tparams.len()).map(|i| format!("${i}")).collect();
            let args = if args.is_empty() {
                String::new()
            } else {
                format!("[{}]", args.join(", "))
            };
            for d in derives(&it.decorators) {
                let head = format!("{d} for {}{args}", key(it.kind.name()));
                out.impls.entry(head).or_insert(None);
            }
        }
    }
}

impl Auto {
    const ALL: Auto = Auto {
        send: true,
        sync: true,
        freeze: true,
    };

    fn of(decls: &HashMap<String, Decl>, t: &Type) -> Auto {
        let f = facts(&|n| decls.get(n).cloned(), t);
        Auto {
            send: f.send,
            sync: f.sync,
            freeze: f.freeze,
        }
    }
}

impl TParam {
    fn text(&self) -> String {
        let bounds: Vec<&str> = self.bounds.iter().map(String::as_str).collect();
        format!("{} {}", self.kind, bounds.join(" & "))
    }
}

impl Api {
    /// The item that a dependent reaches by `name`, through aliases.
    pub fn find(&self, name: &str) -> Option<&Pub> {
        let mut name = name.to_owned();
        // A chain of aliases is no longer than the aliases are many.
        for _ in 0..=self.aliases.len() {
            if let Some(item) = self.items.get(&name) {
                return Some(item);
            }
            name = self.aliases.get(&name)?.clone();
        }
        None
    }

    /// Whether `name` is an item or an alias.
    pub fn has(&self, name: &str) -> bool {
        self.items.contains_key(name) || self.aliases.contains_key(name)
    }

    /// The texts that name types and traits.
    /// Takes from `ffi` the items that dependents reach though they cannot name a module of `ffi/`:
    /// those with an alias in `src/`, and those that a type or signature of the API names.
    fn reach(&mut self, ffi: &mut BTreeMap<String, Pub>) {
        loop {
            let texts = self.items.values().flat_map(Pub::texts);
            let aliased = self.aliases.values().map(String::as_str);
            let named: BTreeSet<String> = (texts.chain(aliased).flat_map(words))
                .filter(|w| ffi.contains_key(*w))
                .map(str::to_owned)
                .collect();
            if named.is_empty() {
                return;
            }
            self.items
                .extend(named.iter().filter_map(|n| ffi.remove_entry(n)));
        }
    }

    /// The types and traits that the API names, in its items and impls.
    fn texts(&self) -> Vec<&str> {
        let impls = self.impls.keys().map(String::as_str);
        impls
            .chain(self.items.values().flat_map(Pub::texts))
            .collect()
    }
}

impl Pub {
    fn texts(&self) -> Vec<&str> {
        fn sig<'a>(s: &'a Sig, out: &mut Vec<&'a str>) {
            tparams(&s.tparams, out);
            out.extend(s.params.iter().map(|p| &p.text[..]));
            out.push(&s.ret);
            out.extend(s.fail.iter().chain(&s.caps).map(String::as_str));
        }
        fn tparams<'a>(ps: &'a [TParam], out: &mut Vec<&'a str>) {
            out.extend(ps.iter().flat_map(|p| &p.bounds).map(String::as_str));
        }
        let mut out = Vec::new();
        match &self.kind {
            Kind::Fn(s) => sig(s, &mut out),
            Kind::Record {
                tparams: ps,
                fields,
                ..
            } => {
                tparams(ps, &mut out);
                out.extend(fields.iter().filter(|f| f.public).map(|f| &f.text[..]));
            }
            Kind::Sum {
                tparams: ps,
                variants,
                ..
            } => {
                tparams(ps, &mut out);
                out.extend(variants.iter().map(String::as_str));
            }
            Kind::Trait(t) => {
                tparams(&t.tparams, &mut out);
                out.extend(t.supers.iter().map(String::as_str));
                t.methods.values().for_each(|(s, _)| sig(s, &mut out));
            }
            Kind::Other { text, .. } => out.push(text),
        }
        out
    }
}

fn vis(it: &y::Item) -> Option<y::Vis> {
    Some(match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => f.vis,
        y::ItemKind::Record(r) => r.vis,
        y::ItemKind::Sum(t) => t.vis,
        y::ItemKind::Newtype(n) => n.vis,
        y::ItemKind::Trait(t) => t.vis,
        y::ItemKind::Const(c) => c.vis,
        y::ItemKind::Lazy(l) => l.vis,
        _ => return None,
    })
}

fn is_pub(it: &y::Item) -> bool {
    vis(it).is_some_and(|v| v.is_pub())
}

/// The name of a named item in its module.
fn path(it: &y::Item) -> Option<String> {
    Some(match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => f.path.join("."),
        y::ItemKind::Record(r) => r.path.join("."),
        y::ItemKind::Sum(t) => t.path.join("."),
        y::ItemKind::Newtype(n) => n.path.join("."),
        y::ItemKind::Trait(t) => t.path.join("."),
        y::ItemKind::Const(c) => c.path.join("."),
        y::ItemKind::Lazy(l) => l.path.join("."),
        _ => return None,
    })
}

fn func(it: &j::ItemKind) -> Option<&j::FuncDef> {
    match it {
        j::ItemKind::Func(f) | j::ItemKind::Lemma(f) | j::ItemKind::Sub(f) => Some(f),
        _ => None,
    }
}

fn written_name(p: &j::TParam) -> String {
    match p {
        j::TParam::Type { name, .. } | j::TParam::Value { name, .. } => name.clone(),
    }
}

/// A type parameter of an item that has no Yan Core of its own.
fn written_tparam(p: &j::TParam, text: &impl Fn(&j::Type) -> String) -> TParam {
    let (kind, bounds) = match p {
        j::TParam::Type { bounds, .. } => ("Type".to_owned(), &bounds[..]),
        j::TParam::Value { ty, .. } => (text(ty), &[][..]),
    };
    let bound = |b: &j::Bound| match b {
        j::Bound::Nat => "nat".to_owned(),
        j::Bound::Path { path, args } => text(&j::Type::Named {
            path: path.clone(),
            args: args.iter().cloned().map(j::TArg::Type).collect(),
        }),
    };
    TParam {
        kind,
        bounds: bounds.iter().map(bound).collect(),
    }
}

/// A decorator's arguments as written.
fn args(d: &j::Decorator) -> String {
    let one = |a: &j::Arg| match &a.kind {
        j::ArgKind::Expr(e) => match &a.name {
            Some(n) => format!("{n}={}", print_expr(e, 0)),
            None => print_expr(e, 0),
        },
        kind => format!("{kind:?}"),
    };
    let all: Vec<String> = d.args.iter().flatten().map(one).collect();
    all.join(", ")
}

/// The traits that `@derive` lines name.
fn derives(ds: &[j::Decorator]) -> Vec<String> {
    let derive = ds.iter().filter(|d| d.path == ["derive"]);
    let expr = |a: &j::Arg| match &a.kind {
        j::ArgKind::Expr(e) => Some(print_expr(e, 0)),
        _ => None,
    };
    derive
        .flat_map(|d| d.args.iter().flatten().filter_map(expr))
        .collect()
}

/// The symbol that C code links to, for a function with `@export`.
pub fn symbol(it: &y::Item) -> Option<String> {
    let y::ItemKind::Fn(f) = &it.kind else {
        return None;
    };
    let export = it
        .attrs
        .iter()
        .find(|a| a.name == yan_core::attrs::EXPORT)?;
    Some(match export.args.iter().flatten().next() {
        Some(a) => yan_core::const_text(&a.value),
        None => format!("\"{}\"", f.path.join(".")),
    })
}
