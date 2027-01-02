//! HIR to Yan Core elaboration (14.1, 22.3), for Yan Agent and later Yan: resolve names, check
//! signatures, infer bodies bidirectionally, pass capabilities and lower to Yan IR in
//! A-normal form.
//!
//! The Yan Core tree keeps Yan Agent spans, so the Yan Core checker reports at Yan Agent positions.

mod access;
mod accuracy;
mod affine;
mod attrfn;
mod blocks;
mod bound_names;
mod bounds;
mod calls;
mod cap_names;
mod chan_names;
mod cli;
mod coherence;
mod confusable;
mod consttime;
mod copy_out;
mod cost;
mod cost_proof;
pub use cost_proof::inferred as inferred_cost;
mod config;
mod coverage;
mod covering;
mod csvwire;
mod decor_marks;
mod decorators;
mod defaults;
mod derived;
mod desugar;
mod dup_items;
mod ex_panics;
mod exports;
mod ffi;
mod float_keys;
mod fn_uses;
mod genimpl;
mod global;
mod guard;
mod impls;
mod infer_fail;
mod jsonwire;
mod kernel;
mod log_marks;
mod lower;
mod main_thread;
pub mod marks;
mod method_attrs;
mod own_tparams;
mod package;
mod pat_marks;
mod profile;
mod refined;
mod reflect;
mod refs;
mod reify;
mod rollback;
mod rooted;
mod s0caps;
mod s0impls;
mod s0mono;
mod self_param;
mod session;
mod spin;
mod stage0;
pub mod stage0_profile;
pub mod std_since;
mod std_traits;
mod stdlib;
mod stdsrc;
mod subpre;
mod sum_marks;
mod supers;
mod test_draws;
mod tools;
mod ty;
mod tyapp;
mod tybounds;
mod typefn;
mod unit;
mod variant_locals;
mod views;
mod wire;
mod wire_schema;

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use yan_core::ast as y;
use yan_diag::{Applicability, Diagnostic, Span};
use yan_hir as j;
use yan_surface::{Attach, Mark, Trivia, TriviaTable};

pub use cap_names::check_yir as check_yir_capabilities;
pub use config::{Config, config};
pub use decor_marks::test_support;
pub use desugar::{DepKind, DepName, Manifest, bind_abort, manifest, package_args, package_call};
pub use dup_items::check_yir as check_yir_names;
pub use exports::{export_symbols, imported_symbols};
pub use package::{
    DepScope, Linking, ModuleOptions, PULLED, PackageEnv, UNIT, UnitNames, copied, link_pkg,
    link_pkg_with, link_unit, linked, own_link_stops,
};
pub use refs::contract_references;
pub use rooted::{Rooted, rooted};
pub use stage0::{Analysis, with_analysis, with_served_root};
pub use std_traits::check_declarations as check_std_declarations;
pub use stdlib::{StdInfo, StdModule, install_std};
pub use stdsrc::{StdSrc, install_std_src};
pub use ty::Ty;
pub use unit::{UnitText, unit_misfit, unit_text};

/// How the module is checked.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// `--strict`: the lenient reader is off (14.4).
    pub strict: bool,
    /// `--level release` (8.5).
    pub release: bool,
    /// `--level prove` (8.5).
    pub prove: bool,
    /// The module came from Yan, whose lints differ from Yan Agent's (15.3).
    pub yn: bool,
    /// The module is an ffi module, under the package's `ffi/` directory (12).
    pub ffi: bool,
    /// The repository is not trusted, so stage 0 does not run (R676).
    pub untrusted: bool,
    /// The module is served by `yan mcp package`: its public functions carry tool schemas
    /// (RFC 0062).
    pub tools: bool,
    /// The module belongs to a library package (W834).
    pub library: bool,
}

/// A conditional's span and the narrowed names around it, with their versions.
pub(crate) type CondKey = (Span, Vec<(String, Option<u32>)>);

/// A construct the elaborator does not lower yet, at the innermost statement or expression
/// that was being lowered when it was found (E017, R649), or, with `code`, a construct no
/// toolchain accepts, which stops the item the same way.
#[derive(Debug)]
pub struct Unsupported {
    pub what: String,
    pub at: Option<Span>,
    pub code: Option<&'static str>,
}

impl Unsupported {
    /// Keeps the innermost span: the first one set wins as the error propagates outward.
    pub(crate) fn at(mut self, span: Span) -> Self {
        self.at.get_or_insert(span);
        self
    }
}

pub(crate) type R<T> = Result<T, Unsupported>;

pub(crate) fn unsupported<T>(what: impl Into<String>) -> R<T> {
    Err(Unsupported {
        what: what.into(),
        at: None,
        code: None,
    })
}

/// Stops the item with diagnostic `code` and `message`.
pub(crate) fn refuse<T>(code: &'static str, message: impl Into<String>) -> R<T> {
    Err(Unsupported {
        what: message.into(),
        at: None,
        code: Some(code),
    })
}

/// E017 for a construct this toolchain does not support yet (R649).
pub fn unsupported_message(what: &str) -> String {
    yan_diag::message("E017.unsupported", &[("what", what)])
}

pub(crate) struct Field {
    pub vis: j::Vis,
    pub name: String,
    pub ty: Ty,
    pub ty_span: Span,
    pub default: Option<j::Expr>,
    /// `@wire(name: ...)`: the key or column the field has in json and csv (R874, R878).
    pub wire: Option<String>,
    /// The argument-free decorators, carried to Core (RFC 0051 D1).
    pub attrs: Vec<y::Attr>,
}

/// E331 when two of `fs` have the same wire name.
fn check_wire_names(owner: &str, fs: &[Field], at: Span, cx: &mut Cx) {
    let mut seen = HashSet::new();
    for f in fs {
        if !seen.insert(f.wire_name()) {
            cx.err(
                "E331",
                at,
                owner,
                yan_diag::message(
                    "E331.two_fields_written",
                    &[("owner", owner), ("wire_name", f.wire_name())],
                ),
            );
        }
    }
}

impl Globals {
    /// Whether capability trait `t`, std or declared here, is marked `@output_only` (7.6).
    pub(crate) fn is_output_only(&self, t: &str) -> bool {
        self.output_only.contains(t) || stdlib::STD.output_only.contains(t)
    }

    /// A record's or sum's declaration, for the structural facts (6.4, RFC 0083 D1).
    pub(crate) fn decl(&self, name: &str) -> Option<yan_core::facts::Decl> {
        use yan_core::facts::{Body, Decl};
        let fields = |fs: &[Field]| fs.iter().map(|f| (f.name.clone(), f.ty.core())).collect();
        let body = match (self.records.get(name), self.sums.get(name)) {
            (Some(fs), _) => Body::Record(fields(fs)),
            (_, Some(vs)) => Body::Sum(vs.iter().map(|(v, fs)| (v.clone(), fields(fs))).collect()),
            _ if self.thread_affine.contains(name) => Body::Capability {
                thread_affine: true,
            },
            _ => return None,
        };
        Some(Decl {
            params: core_tparams(self, name),
            body,
            repr: self.layouts.get(name).copied(),
            claims: self.claims.get(name).cloned().unwrap_or_default(),
        })
    }

    /// Records `name`'s `@layout`, when its arguments name one (E918 otherwise, at the check).
    fn declare_layout(&mut self, name: &str, it: &j::Item) {
        let r = it
            .decorators
            .iter()
            .filter(|d| d.path == ["layout"])
            .find_map(|d| decorators::repr(d.args.as_deref().unwrap_or_default()).ok());
        if let Some(r) = r {
            self.layouts.insert(name.to_owned(), r);
        }
    }

    /// Whether `name` is `@layout(c)` (12.3).
    pub(crate) fn is_layout_c(&self, name: &str) -> bool {
        self.layouts
            .get(name)
            .is_some_and(|r| matches!(r.base, yan_core::facts::Base::C { .. }))
    }

    /// Whether `name` is a C enum, which may hold a value that no variant names (12.3).
    pub(crate) fn is_c_enum(&self, name: &str) -> bool {
        self.layouts.contains_key(name) && self.decl(name).is_some_and(|d| d.c_enum().is_some())
    }

    /// The `N` of a `@layout(bits(uN))` record (5.2).
    pub(crate) fn bits(&self, name: &str) -> Option<u32> {
        match self.layouts.get(name)?.base {
            yan_core::facts::Base::Bits(n) => Some(n),
            _ => None,
        }
    }

    /// The `@layout` that Yan Core has for `name`, a `bits` record's with its fields.
    fn layout_attr(&self, name: &str) -> Option<y::Attr> {
        let mut a = self.layouts.get(name)?.attr();
        if self.bits(name).is_some() {
            let fields = self.records.get(name)?.iter();
            let ints = fields.filter_map(|f| Some((f.name.as_str(), f.ty.scalar()?)));
            yan_core::facts::BitField::write(&mut a, ints);
        }
        Some(a)
    }

    /// The key of the `From` conversion from `from` to `to` in [`Self::froms`]: both types as
    /// they display, so a std copy is keyed by its module path (`encoding.EncodingError`,
    /// #4125) wherever the conversion is declared or looked up.
    pub(crate) fn from_key(from: &Ty, to: &Ty) -> (String, String) {
        (from.to_string(), to.to_string())
    }

    /// Register variant `v` of `sum`; a bare name of another sum becomes shared.
    pub(crate) fn declare_variant(&mut self, v: &str, sum: &str) {
        if self.variant_of.get(v).is_some_and(|o| o != sum) {
            self.shared_variants.insert(v.to_owned());
        }
        self.variant_of.insert(v.to_owned(), sum.to_owned());
    }

    /// The Core path of variant `v` of sum `sum`: the bare name where it names that variant in
    /// the module, else `[sum, v]` (R799), as for a variant two sums share, or one of a std
    /// copy whose name the module's own sum or record takes (R1498, #4125).
    pub(crate) fn variant_path(&self, v: &str, sum: &str) -> Vec<String> {
        let record = self.records.contains_key(v)
            && !self.std_records.contains(v)
            && self.std_sums.contains(sum);
        if self.variant_of.get(v).is_some_and(|s| s == sum)
            && !self.shared_variants.contains(v)
            && !record
        {
            vec![v.to_owned()]
        } else {
            vec![sum.to_owned(), v.to_owned()]
        }
    }

    /// The sum `t` when `t.v` names its variant `v` (R799).
    pub(crate) fn qualified_variant(&self, t: &str, v: &str) -> Option<&str> {
        let (name, vs) = self.sums.get_key_value(t)?;
        vs.iter().any(|(n, _)| n == v).then_some(name.as_str())
    }

    /// The json tag key of sum `name`.
    pub(crate) fn tag_of(&self, name: &str) -> &str {
        self.wire_opts
            .get(name)
            .and_then(|(t, _)| t.as_deref())
            .unwrap_or("tag")
    }

    /// The `@wire` name of variant `v` of sum `sum`, if it has one.
    pub(crate) fn variant_wire_of(&self, sum: &str, v: &str) -> Option<&String> {
        self.variant_wire.get(&(sum.to_string(), v.to_string()))
    }

    /// `def`, the schema of `name`, with its json tag key and `unknown: "ignore"` (R886).
    pub(crate) fn with_wire_opts(
        &self,
        name: &str,
        mut def: serde_json::Value,
    ) -> serde_json::Value {
        if let Some((tag, ignore)) = self.wire_opts.get(name) {
            if let Some(t) = tag {
                def["tag"] = t.clone().into();
            }
            if *ignore {
                def["unk"] = true.into();
            }
        }
        def
    }
}

impl Field {
    pub(crate) fn wire_name(&self) -> &str {
        self.wire.as_deref().unwrap_or(&self.name)
    }
}

#[derive(Clone)]
pub(crate) struct P {
    pub name: String,
    pub conv: y::Conv,
    pub ty: Ty,
    pub default: Option<j::Expr>,
    pub positional: bool,
    pub span: Span,
}

#[derive(Clone)]
pub(crate) struct Sig {
    /// Type parameters and the bounds on each.
    pub tparams: Vec<(String, Vec<tybounds::Bound>)>,
    pub params: Vec<P>,
    pub ret: Ty,
    pub fail: Option<Ty>,
    pub caps: Vec<String>,
    /// The capability trait of each binding in `caps` that is not named after it (`uses Kv as cache`).
    pub cap_tys: Vec<(String, String)>,
    /// The parameters a returned view borrows from (`-> View[T] from xs`, 4.5).
    pub from: Vec<String>,
    /// Erased ghost parameters, by position among all written parameters, and name.
    pub ghosts: Vec<(usize, String)>,
    /// Written `unsafe`: calls need `unsafe` (E903), no value use (E912) (RFC 0076, R1289).
    pub is_unsafe: bool,
    /// A `pre` or `post` helper: its `return` is a condition, as an `assert`'s is (N15).
    pub cond_ret: bool,
}

impl Sig {
    /// The capability trait that binding `c` of `caps` holds: `io` is `Io` unless renamed.
    pub fn cap_trait(&self, c: &str) -> String {
        self.cap_tys
            .iter()
            .find(|(b, _)| b == c)
            .map_or_else(|| cap_type(c), |(_, t)| t.clone())
    }
}

use yan_core::facts::capability_binding as cap_binding;

#[derive(Default)]
pub(crate) struct Globals {
    /// `impl Index[K] for T` subscripts by `T`'s type text: `at`, inlined at each use (4.4, R457).
    pub subs: HashMap<String, j::FuncDef>,
    /// Free `sub` items by name, used as `x.name(args)` and inlined at each use (4.4, R1006).
    pub free_subs: HashMap<String, j::FuncDef>,
    /// Subscript inlinings so far, to stop a recursive one.
    pub sub_n: std::cell::Cell<u32>,
    /// Whether a type of the module is a vector, `Vec[N, S]` (11.3).
    pub simd: std::cell::Cell<bool>,
    pub records: HashMap<String, Vec<Field>>,
    /// The records, sums and aliases that hold a view or a closure (4.5).
    pub views: views::Holders,
    /// Leading positional-only fields per record (R437).
    pub record_positional: HashMap<String, usize>,
    pub sums: HashMap<String, Vec<(String, Vec<Field>)>>,
    /// The type parameters of each generic sum or record; its field types mention them as `Ty::Param`.
    pub type_params: HashMap<String, Vec<String>>,
    /// The traits that bound each of those parameters, by position, for a type with a bound.
    pub type_bounds: HashMap<String, Vec<Vec<tybounds::Bound>>>,
    /// The positions of the `Nat` value parameters of a generic sum or record that has one.
    pub value_params: HashMap<String, Vec<bool>>,
    pub variant_of: HashMap<String, String>,
    /// Variant names declared by two or more sums: written bare they are ambiguous (E200), and
    /// Core names them by `[sum, variant]` paths (R799).
    pub shared_variants: HashSet<String>,
    /// Variants with `@wire(name: ...)`, by sum and variant name: the tag value in json and csv.
    /// Keyed by the sum, since two sums may share a variant name and write it differently.
    pub variant_wire: HashMap<(String, String), String>,
    /// Types with an item-level `@wire`: the json tag key of a sum and whether unknown members
    /// are ignored (R886).
    pub wire_opts: HashMap<String, (Option<String>, bool)>,
    /// Each alias's alternatives: one for `type X = T`, two or more for a union alias.
    pub aliases: HashMap<String, Vec<j::Type>>,
    pub fns: HashMap<String, Sig>,
    /// The entries of `fns` that are std functions rather than the module's own.
    pub std_fns: HashSet<String>,
    /// `From` conversions, derived (R432) or implemented: (from type, to type), each as
    /// [`Globals::from_key`] spells it, to the conversion function.
    pub froms: HashMap<(String, String), String>,
    /// Functions with a stage-0 (`Nat`) parameter, its name and the options of the module that
    /// declares the function: lowered per instance (10.4) with those options, whichever item
    /// instantiates it (RFC 0187 D2).
    pub templates: HashMap<String, (j::FuncDef, String, ModuleOptions)>,
    pub instances: RefCell<HashMap<String, Sig>>,
    /// The names of `instances` in the order they were made, so that a discarded lowering can
    /// take back its own.
    pub instance_order: RefCell<Vec<String>>,
    /// The template parameter being instantiated and its value: a type argument naming it is that `Nat`.
    pub nat_binding: RefCell<Option<(String, String)>>,
    /// The instances lowered so far.
    pub generated: RefCell<Vec<y::Item>>,
    /// Extern functions and statics: whether each is `safe` and variadic (12.1).
    pub externs: HashMap<String, (bool, bool)>,
    /// The extern statics among `externs`; the `Sig` of one takes nothing and gives its value.
    pub extern_statics: HashSet<String>,
    /// The counts of each extern function bound to its views with `= len(v, ...)` (12.5); they
    /// are not in its `Sig`, since a call never passes them.
    pub extern_counts: HashMap<String, Vec<ffi::Bound>>,
    /// The `@layout` of each record and sum that has one (5.2, RFC 0083 D5).
    pub layouts: HashMap<String, yan_core::facts::Repr>,
    /// Records marked `@derive(Cli)`, with their `@help` texts in key order (RFC 0019 D14).
    pub clis: HashMap<String, BTreeMap<String, String>>,
    /// Records and sums marked `@derive(Wire)` (17.4).
    pub wires: HashSet<String>,
    /// `(trait, type)` for each `@derive` on a record or sum.
    pub derived: HashSet<(String, String)>,
    /// The traits with a `derived` block (RFC 0106).
    pub derived_blocks: HashSet<String>,
    /// The supertraits each trait lists, in written order (RFC 0112).
    pub supers: HashMap<String, Vec<tybounds::Bound>>,
    /// Functions marked `@deprecated`, for W815; a method is `Type.method` (RFC 0111).
    pub deprecated: HashSet<String>,
    /// Capability traits marked `@output_only` (7.6, E316).
    pub output_only: HashSet<String>,
    /// The capability traits of `@thread_affine` libraries (RFC 0135 D4).
    pub thread_affine: HashSet<String>,
    /// Functions marked `@reentrant` (9.6).
    pub reentrant: HashSet<String>,
    /// Functions marked `@remote`, which an off-node start may name (R407, E721).
    pub remote: HashSet<String>,
    pub consts: HashMap<String, Ty>,
    /// The records that come from std rather than the module.
    pub std_records: std::collections::HashSet<String>,
    /// Each `@kernel` function's launch grid (RFC 0058).
    pub kernels: HashMap<String, kernel::Grid>,
    /// The std sum types in scope.
    pub std_sums: std::collections::HashSet<String>,
    /// The std types that the module's std items name where the module declares a type of
    /// the same name, each by bare name to its copy's full path: a std signature or field
    /// resolves its names in std (17.2, R1498, #4110).
    pub std_shadow: stdlib::Shadow,
    /// The records marked `@newtype`, whose one field `widen` unwraps (R1266).
    pub newtypes: HashSet<String>,
    /// The `where` clause of each newtype that has one (14.1).
    pub wheres: HashMap<String, std::rc::Rc<j::Expr>>,
    /// Functions called from a `test_` function (E601).
    pub tested: HashSet<String>,
    /// Each trait's methods, with `Self` as a type parameter.
    pub traits: HashMap<String, Vec<(String, Sig)>>,
    /// The methods of each std trait of the std sources the module names and does not declare,
    /// with `Self` as a type parameter, as [`Self::traits`] has a module trait's (#2668).
    pub std_traits: HashMap<String, Vec<(String, Sig)>>,
    /// The type parameters of each trait of the module (10.2, RFC 0126).
    pub trait_params: HashMap<String, Vec<String>>,
    /// `(trait, type)` for each `impl`, the type as written in Yan Agent, to the trait's
    /// arguments there.
    pub impls: HashMap<(String, String), Vec<Ty>>,
    /// `(type, method)` to each trait whose `impl` gives it and the method's signature there.
    pub methods: HashMap<(String, String), Vec<(String, Sig)>>,
    /// The impls with type parameters (10.2, RFC 0114).
    pub generic_impls: Vec<genimpl::GenImpl>,
    /// What `unsafe impl Send` and `unsafe impl Sync` claim of each type (6.4).
    pub claims: HashMap<String, Vec<yan_core::facts::Claim>>,
    /// The type parameters in scope while a signature or body is resolved.
    pub scope: RefCell<Vec<String>>,
    /// The `Nat` parameters among `scope`, which read as sizes in an `Array` and as `Nat` arguments.
    pub vscope: RefCell<Vec<String>>,
    /// What `Self` names inside an `impl`.
    pub self_ty: RefCell<Option<Ty>>,
    /// Each type-function application by its identity (10.4), to the type it gives.
    pub applied: HashMap<String, Ty>,
    /// The `session.protocol` types, by name.
    pub protocols: HashMap<String, session::Protocol>,
    /// Each session endpoint type (R634), by name.
    pub endpoints: HashMap<String, session::Endpoint>,
    /// Protocols reported as malformed: the types they would generate resolve to `Ty::Err`.
    pub broken: Vec<String>,
    /// The capability declarations the module can name (7.1, `cap_names`).
    pub(crate) caps: cap_names::Scope,
}

/// Runs `lower` with the `prove` level on when `decs` has `@prove` (8.5): an unproven goal in
/// the item is E603, as in a `@@prove` module.
fn with_prove<T>(decs: &[j::Decorator], cx: &mut Cx, lower: impl FnOnce(&mut Cx) -> T) -> T {
    let outer = cx.prove;
    if decs.iter().any(|d| d.path == ["prove"]) {
        cx.prove = Some("E603");
    }
    let r = lower(cx);
    cx.prove = outer;
    r
}

pub(crate) struct Cx<'s> {
    pub file: &'s str,
    pub src: &'s str,
    pub strict: bool,
    pub release: bool,
    /// The comprehensions in `@forbid(alloc)` functions, each with its function.
    pub(crate) built: Vec<(Span, String)>,
    /// The code of an unproven contract goal when the `prove` level applies: E603 in a
    /// `@@prove` module, W420 under `--level prove` (8.5).
    pub(crate) prove: Option<&'static str>,
    pub(crate) pres: bounds::Pres,
    /// The clauses each method of an impl takes from its trait (8.5 rule 5), by its name's place.
    pub(crate) inherited: HashMap<Span, bounds::Inherited>,
    /// The function being lowered is a trait's signature with its clauses, whose hole is no body.
    pub(crate) stated: bool,
    pub yn: bool,
    pub ffi: bool,
    pub library: bool,
    pub untrusted: bool,
    /// The previews the package opts into (20.6).
    pub previews: Vec<String>,
    pub(crate) unroll: yan_core::budget::Work,
    pub(crate) unroll_depth: usize,
    /// The expected type each conditional joined at its span, under the narrowed names
    /// around it, was lowered with once tried, `None` for its narrowed type, and whether a
    /// lowering replays those choices instead of trying again, which keeps a nested
    /// conditional's retries linear.
    pub(crate) cond_tries: HashMap<CondKey, Option<Ty>>,
    pub(crate) cond_replay: bool,
    pub diags: Vec<Diagnostic>,
    /// Spelling marks waiting for their node's path (RFC 0034 D1).
    pub marks: Vec<marks::Pending>,
    /// Integer literals written other than in decimal: atom span and source text (RFC 0034 step 6).
    pub lits: Vec<(Span, String)>,
    /// Calls elaboration inserted, by span (R565, R854).
    pub origins: Vec<(Span, yan_surface::Inserted)>,
    /// What the package linker left for the attribute pass.
    pub links: package::Linked,
    /// The fields a reflecting `#for` unrolls over, by the span of its sequence (RFC 0103 D6).
    /// A `derived` body is unrolled once per derive, so the derive is part of the key.
    pub(crate) reflected:
        std::collections::HashMap<(Span, Option<derived::Site>), Vec<reflect::Field>>,
    /// The elements a non-reflecting `#for` unrolls over, by the span of its sequence (RFC 0117
    /// D1); keyed as `reflected` is.
    pub(crate) sequences: std::collections::HashMap<(Span, Option<derived::Site>), Vec<i128>>,
    /// The value of each part of an `#if` condition that the stage-0 evaluator ran; none where it
    /// reported an error.
    pub(crate) conditions:
        std::collections::HashMap<(Span, Option<derived::Site>), Option<lower::Sv>>,
    /// The derives whose impl comes from a `derived` block (RFC 0106 D3).
    pub(crate) derive_sites: HashSet<derived::Site>,
    /// Where each method of the impl being lowered put its diagnostics, in order (RFC 0125).
    pub(crate) method_ranges: Vec<std::ops::Range<usize>>,
    /// Each `@expect` on a method of a `derived` block: the trait, the code, and how many produced
    /// impls it suppressed a diagnostic in (RFC 0127).
    pub(crate) derived_expects: std::collections::BTreeMap<Span, (String, String, usize)>,
    /// The one whose impl is being elaborated.
    pub(crate) site: Option<derived::Site>,
    /// The field type annotations that a `derived` impl's diagnostics were moved to (R1184).
    pub(crate) field_sites: HashSet<Span>,
    /// Elaborating a std body, whose items are written in `std`, not in the package.
    pub std: bool,
    /// The function whose `fail` is being inferred (15.3).
    pub(crate) inferring: Option<infer_fail::Inferring>,
    /// The byte offset each line of `src` starts at, built on first use ([`Cx::line_starts`]).
    pub(crate) line_starts: std::cell::OnceCell<Vec<usize>>,
}

impl<'s> Cx<'s> {
    /// The byte offset each line of `src` starts at, line 1 first: built once per module, not
    /// once per lookup (#2422).
    pub(crate) fn line_starts(&self) -> &[usize] {
        self.line_starts.get_or_init(|| {
            std::iter::once(0)
                .chain(self.src.match_indices('\n').map(|(k, _)| k + 1))
                .collect()
        })
    }

    /// The options the module being lowered has as its own (RFC 0187 D2).
    pub(crate) fn module_options(&self) -> ModuleOptions {
        ModuleOptions {
            yn: self.yn,
            strict: self.strict,
            ffi: self.ffi,
            library: self.library,
        }
    }

    /// Lower what follows with `o`: a copied item's own module's options (RFC 0187 D2).
    pub(crate) fn set_module_options(&mut self, o: ModuleOptions) {
        self.yn = o.yn;
        self.strict = o.strict;
        self.ffi = o.ffi;
        self.library = o.library;
    }

    pub fn note(&mut self, code: &str, span: Span, item: &str, message: String) {
        self.err(code, span, item, message);
        if let Some(d) = self.diags.last_mut() {
            d.severity = yan_diag::Severity::Note;
        }
    }

    pub fn warn(&mut self, code: &str, span: Span, item: &str, message: String) {
        self.err(code, span, item, message);
        if let Some(d) = self.diags.last_mut() {
            d.severity = yan_diag::Severity::Warning;
        }
    }

    pub fn err(&mut self, code: &str, span: Span, item: &str, message: String) {
        let quote = self.text(span);
        self.diags
            .push(Diagnostic::error(code, self.file, span, quote, message).with_item(item));
    }

    /// Marks the last diagnostic, a method found on no receiver, as a follow-on when the search
    /// for impls could not load a module that may hold it (#3862).
    pub(crate) fn miss_may_be_unread(&mut self) {
        if self.links.impls_unknown
            && let Some(d) = self.diags.last_mut()
        {
            d.follow_on = true;
        }
    }

    /// How many spelling marks, literals and origins are recorded, for [`Cx::restore_spelling`].
    pub(crate) fn spelling(&self) -> (usize, usize, usize) {
        (self.marks.len(), self.lits.len(), self.origins.len())
    }

    /// Drops what was recorded since [`Cx::spelling`] returned `kept`: generated code has none.
    pub(crate) fn restore_spelling(&mut self, (m, l, o): (usize, usize, usize)) {
        self.marks.truncate(m);
        self.lits.truncate(l);
        self.origins.truncate(o);
    }

    /// The source text of `span`, cut at the end of its first line.
    pub fn text(&self, span: Span) -> &'s str {
        let line = self
            .src
            .lines()
            .nth(span.line.saturating_sub(1) as usize)
            .unwrap_or("");
        let from = (span.col.saturating_sub(1) as usize).min(line.len());
        let to = if span.end_line == span.line {
            (span.end_col.saturating_sub(1) as usize).clamp(from, line.len())
        } else {
            line.len()
        };
        line.get(from..to).unwrap_or("")
    }

    /// Adds to the last diagnostic a fix that replaces the text of `span` with `text`.
    pub fn fix(&mut self, applicability: Applicability, title: &str, span: Span, text: &str) {
        let search = self.text(span);
        if let Some(d) = self.diags.pop() {
            self.diags
                .push(d.with_fix(applicability, title, span, search, text));
        }
    }

    /// Adds to the last diagnostic a fix that deletes the whole-line block starting at `line` and
    /// running over the lines indented deeper than it.
    pub fn fix_remove_block(&mut self, applicability: Applicability, title: &str, line: u32) {
        let lines: Vec<&str> = self.src.split('\n').collect();
        let first = line.saturating_sub(1) as usize;
        let Some(head) = lines.get(first) else { return };
        let indent = head.len() - head.trim_start().len();
        let mut last = first;
        for (i, l) in lines.iter().enumerate().skip(first + 1) {
            if l.trim().is_empty() {
                continue;
            }
            if l.len() - l.trim_start().len() <= indent {
                break;
            }
            last = i;
        }
        let mut search = lines[first..=last].join("\n");
        if last + 1 < lines.len() {
            search.push('\n');
        }
        let end_col = lines[last].len() as u32 + 1;
        let span = Span {
            line,
            col: 1,
            end_line: last as u32 + 1,
            end_col,
        };
        if let Some(d) = self.diags.pop() {
            self.diags
                .push(d.with_fix(applicability, title, span, &search, ""));
        }
    }

    /// Adds a secondary span to the last diagnostic.
    pub fn label(&mut self, span: Span, text: &str) {
        self.label_in(span, text, "");
    }

    /// Adds a secondary span to the last diagnostic, in an item copied from `module` (a dotted
    /// path) when `span` is pulled, so the driver puts the label on that module's file (R290).
    pub(crate) fn label_in(&mut self, span: Span, text: &str, module: &str) {
        if let Some(d) = self.diags.last_mut() {
            let mut l = yan_diag::Label::new(span, text);
            if span.is_pulled() {
                l.module = module.to_owned();
            }
            d.labels.push(l);
        }
    }

    /// The module a copied item named `name` in the linked module came from; "" when the linker
    /// did not record one.
    pub(crate) fn module_of(&self, name: &str) -> String {
        self.links
            .homes
            .get(name)
            .map(|d| d.home.module.clone())
            .unwrap_or_default()
    }
}

pub(crate) use yan_core::facts::capability_type as cap_type;

impl Globals {
    /// Resolve a written type; reports E200 for an unknown name.
    /// `path` is an `Array` size variable: one name that is no type (11.2).
    fn size_var(&self, path: &[String]) -> bool {
        let [n] = path else { return false };
        ty::builtin(n, &[]).is_none()
            && !self.records.contains_key(n)
            && !self.sums.contains_key(n)
            && !self.aliases.contains_key(n)
            && (self.vscope.borrow().contains(n)
                || !self.scope.borrow().iter().any(|p| p == n)
                    && !n.starts_with(char::is_uppercase))
    }

    /// A type expression read as a stage-0 handle (10.4): a type, or a trait of the module.
    /// Whether `f` gives a `Type` or `Decl`s, so it runs only at stage 0 (10.4, RFC 0104).
    pub(crate) fn stage0_fn(&self, f: &str) -> bool {
        self.fns.get(f).is_some_and(|s| {
            s.ret == Ty::Type || matches!(&s.ret, Ty::List(d) if self.is_std(d, "Decl"))
        })
    }

    pub(crate) fn handle(&self, t: &j::Type, cx: &mut Cx, span: Span) -> R<y::TArg> {
        if let j::Type::Named { path, args } = t
            && let [n] = path.as_slice()
            && args.is_empty()
            && (self.traits.contains_key(n) || decorators::DERIVABLE.contains(&n.as_str()))
        {
            return Ok(y::TArg::Type(y::Type::Named(y::Named {
                path: path.clone(),
                args: Vec::new(),
            })));
        }
        Ok(self.ty(t, cx, span)?.targ())
    }

    pub fn ty(&self, t: &j::Type, cx: &mut Cx, span: Span) -> R<Ty> {
        Ok(match t {
            j::Type::None => Ty::Unit,
            j::Type::Call { path, args } => typefn::applied(self, path, args)?,
            j::Type::Dyn { path, args } => {
                let name = path.join(".");
                // A trait of the module or one the std sources declare (`dyn Sched`, #2691).
                if !self.trait_params.contains_key(&name) && stdlib::std_trait(&name).is_none() {
                    bound_names::unresolved(cx, span, &name, &name);
                    return Ok(Ty::Err);
                }
                let mut a = Vec::new();
                for arg in args {
                    let j::TArg::Type(t) = arg else {
                        return unsupported(yan_diag::message("E017.value_type_arguments", &[]));
                    };
                    a.push(self.ty(t, cx, span)?);
                }
                Ty::Dyn(name, a)
            }
            j::Type::Callable {
                par,
                once,
                params,
                ret,
                fail,
                uses,
            } => {
                // A capability set (R431) is expanded only in a function's own `uses`.
                if let Some(n) = fn_uses::not_a_capability(uses, |n| self.traits.contains_key(n)) {
                    let msg = yan_diag::message("E017.callable_uses_set", &[("n", n)]);
                    return unsupported(msg);
                }
                cap_names::callable(&self.caps, uses, span, cx);
                let mut ps = Vec::new();
                for p in params {
                    ps.push(self.ty(p, cx, span)?);
                }
                let kind = ty::FnKind {
                    par: *par,
                    once: *once,
                };
                // `fail(E)` on a callable type (R373): its calls fail with `E` (4.6, R1339).
                let mut members = Vec::new();
                for e in fail {
                    union_add(&mut members, self.ty(e, cx, span)?);
                }
                let fail = match members.len() {
                    0 => None,
                    1 => members.pop().map(Box::new),
                    _ => Some(Box::new(Ty::Union(members))),
                };
                // `uses` on a callable type (7.2): what a call of its values passes (R1555).
                let uses = fn_uses::written(uses);
                Ty::Fn(kind, ps, Box::new(self.ty(ret, cx, span)?), fail, uses)
            }
            j::Type::Named { path, .. } if cx.ffi && ffi::c_scalar(&path.join(".")).is_some() => {
                ffi::c_scalar(&path[0]).expect("checked")
            }
            j::Type::Named { path, args }
                if cx.ffi
                    && let Some(k) = ffi::foreign(path, &|n| {
                        self.records.contains_key(n) || self.sums.contains_key(n)
                    }) =>
            {
                let n = ffi::FOREIGN[k];
                let mut a = Vec::new();
                for (k, arg) in args.iter().enumerate() {
                    match arg {
                        // `Owned[T, free_fn]` names its free function.
                        j::TArg::Type(j::Type::Named { path, args })
                            if n == "Owned" && k == 1 && args.is_empty() =>
                        {
                            a.push(Ty::Data(path.join(".")))
                        }
                        j::TArg::Type(t) => a.push(self.ty(t, cx, span)?),
                        _ => {
                            return unsupported(yan_diag::message(
                                "E017.value_type_arguments",
                                &[],
                            ));
                        }
                    }
                }
                Ty::Foreign(ffi::FOREIGN[k], a)
            }
            // A view borrows a contiguous run of a list's elements (4.5); the escape rules
            // (E406, E414) are checked from the written types.
            j::Type::Named { path, args }
                if path.len() == 1
                    && matches!(path[0].as_str(), "View" | "MutView")
                    && args.len() == 1 =>
            {
                let j::TArg::Type(t) = &args[0] else {
                    return unsupported(yan_diag::message("E017.value_type_arguments", &[]));
                };
                let t = Box::new(self.ty(t, cx, span)?);
                if path[0] == "View" {
                    Ty::View(t)
                } else {
                    Ty::MutView(t)
                }
            }
            j::Type::Named { path, args }
                if path.len() == 1 && path[0] == "StrView" && args.is_empty() =>
            {
                Ty::StrView
            }
            j::Type::Named { path, args } if path.len() == 1 && path[0] == "Array" => {
                let Some((j::TArg::Type(elem), axes)) = args.split_last() else {
                    return unsupported(yan_diag::message("E017.array_without_element", &[]));
                };
                let mut shape = Vec::new();
                for axis in axes {
                    shape.push(match axis {
                        j::TArg::Int(n) => ty::Axis::Size(n.clone()),
                        j::TArg::Type(j::Type::Named { path, args })
                            if args.is_empty() && self.size_var(path) =>
                        {
                            ty::Axis::Size(path[0].clone())
                        }
                        j::TArg::Type(t) => ty::Axis::Label(self.ty(t, cx, span)?),
                        j::TArg::Text(_) => {
                            return unsupported(yan_diag::message("E017.array_axis", &[]));
                        }
                    });
                }
                Ty::Array(shape, Box::new(self.ty(elem, cx, span)?))
            }
            j::Type::Named { path, args }
                if *path == ["Vec"]
                    && cx.yn
                    && !self.records.contains_key("Vec")
                    && !self.sums.contains_key("Vec") =>
            {
                let [j::TArg::Int(n), j::TArg::Type(elem)] = args.as_slice() else {
                    return refuse("E201", yan_diag::message("E201.vector_type", &[]));
                };
                self.simd.set(true);
                let elem = self.ty(elem, cx, span)?;
                match lower::simd::vector(n, elem) {
                    Some(t) => t,
                    None => return refuse("E201", yan_diag::message("E201.vector_type", &[])),
                }
            }
            j::Type::Named { path, args } => {
                let mut a = Vec::new();
                for (k, arg) in args.iter().enumerate() {
                    match arg {
                        j::TArg::Type(j::Type::Named { path, args })
                            if path.len() == 1
                                && args.is_empty()
                                && self
                                    .nat_binding
                                    .borrow()
                                    .as_ref()
                                    .is_some_and(|(n, _)| n == &path[0]) =>
                        {
                            let v = self.nat_binding.borrow().clone().expect("matched").1;
                            a.push(Ty::Nat(v));
                        }
                        j::TArg::Type(t) => a.push(self.ty(t, cx, span)?),
                        // `Result[T, A | B]` is the reified form of `T fail A | B` (RFC 0108).
                        j::TArg::Text(u) if *path == ["Result"] && k == 1 && args.len() == 2 => {
                            let mut members = Vec::new();
                            for m in u.split(" | ") {
                                let path = m.split('.').map(str::to_owned).collect();
                                let t = j::Type::Named {
                                    path,
                                    args: Vec::new(),
                                };
                                union_add(&mut members, self.ty(&t, cx, span)?);
                            }
                            a.push(ty::union(members));
                        }
                        j::TArg::Int(n) => a.push(Ty::Nat(n.replace('_', ""))),
                        _ => {
                            return unsupported(yan_diag::message(
                                "E017.union_type_arguments",
                                &[],
                            ));
                        }
                    }
                }
                let mut name = path.join(".");
                // A type parameter of a std item or of one copied from another module is that
                // parameter also where the module has a type of its name (#4816); in the module's
                // own items the two are E230.
                if a.is_empty() && self.scope.borrow().contains(&name) {
                    return Ok(Ty::Param(name));
                }
                // A std type named through its module, as `i18n.Locale`.
                if let [_, last] = path.as_slice()
                    && ty::collection(last).is_some()
                {
                    name = last.clone();
                }
                // A built-in std type a std item names, or the module names through its std
                // module (`time.TimeZone`, R1274), is the built-in beside a module's own type
                // of its name (R1498, #4189).
                let std_built_in = match path.as_slice() {
                    [n] => cx.std && yan_core::std_copy::built_in_module(n).is_some(),
                    [m, last] => yan_core::std_copy::built_in_module(last) == Some(m.as_str()),
                    _ => false,
                };
                // A std sum or class named through the module that declares it, as
                // `math.FpClass` (#2913), is the std type, a copy of it where the module
                // declares one of that name too (R1274, #4110), and `actor.Full` std.actor's
                // beside std.chan's `Full[T]` (#4145).
                if let [m, last] = path.as_slice()
                    && let Some(key) = stdlib::std_key(m, last)
                {
                    name = self.std_name(&key).to_owned();
                }
                // A std item's own type names resolve in std: the copy of a std type the
                // module shadows (17.2, R1498, #4110).
                if cx.std
                    && let [n] = path.as_slice()
                    && let Some(q) = self.std_shadow.get(n)
                {
                    name = q.clone();
                }
                // A type the module declares hides a std type of the same name (17.2).
                let declared = self.type_params.contains_key(&name)
                    || self.records.contains_key(&name)
                    || self.sums.contains_key(&name);
                if !(declared && ty::collection(&name).is_some() && !std_built_in)
                    && let Some(t) = ty::builtin(&name, &a)
                {
                    return Ok(t);
                }
                match (name.as_str(), a.as_slice()) {
                    (n, a) if self.type_params.contains_key(n) => {
                        if a.len() != self.type_params[n].len() {
                            return unsupported(yan_diag::message(
                                "E017.type_arguments_takes",
                                &[
                                    ("n", n),
                                    ("value", &a.len().to_string()),
                                    ("name", &self.type_params[n].len().to_string()),
                                ],
                            ));
                        }
                        for (k, t) in a.iter().enumerate() {
                            let want = self.value_params.get(n).is_some_and(|v| v[k]);
                            // A parameter is checked where it is declared, not where it is passed on.
                            let is_nat = match t {
                                Ty::Nat(_) => true,
                                Ty::Param(_) => want,
                                _ => false,
                            };
                            if want != is_nat {
                                let (what, p) = (
                                    self.type_params[n][k].as_str(),
                                    if want { "a `Nat`" } else { "a type" },
                                );
                                return refuse(
                                    "E342",
                                    yan_diag::message(
                                        "E342",
                                        &[("n", n), ("p", p), ("what", what)],
                                    ),
                                )
                                .map_err(|e| e.at(span));
                            }
                        }
                        decorators::instance(self, n, a, span, cx);
                        Ty::Inst(n.to_owned(), a.to_vec())
                    }
                    (n, []) if self.records.contains_key(n) || self.sums.contains_key(n) => {
                        Ty::Data(n.to_owned())
                    }
                    ("Type", []) => Ty::Type,
                    ("TileOrigin", []) => Ty::Data("TileOrigin".into()),
                    ("Self", []) if self.self_ty.borrow().is_some() => {
                        self.self_ty.borrow().clone().expect("checked")
                    }
                    (n, []) if self.scope.borrow().iter().any(|p| p == n) => {
                        Ty::Param(n.to_owned())
                    }
                    (n, []) if self.aliases.contains_key(n) => {
                        // `type X = T | None` is `Option[T]`, and stays one level when used
                        // as `X | None` (R793).
                        let (nones, ts): (Vec<_>, Vec<_>) = self.aliases[n]
                            .iter()
                            .partition(|t| matches!(t, j::Type::None));
                        let t = match ts.as_slice() {
                            [t] => self.ty(t, cx, span)?,
                            ts => {
                                let mut ms = Vec::new();
                                for t in ts {
                                    union_add(&mut ms, self.ty(t, cx, span)?);
                                }
                                Ty::Union(ms)
                            }
                        };
                        if nones.is_empty() {
                            t
                        } else {
                            Ty::Option(Box::new(t))
                        }
                    }
                    (n, []) if stdlib::STD.caps.contains(n) => Ty::Data(n.to_owned()),
                    (n, [])
                        if self.broken.iter().any(|p| {
                            n.strip_prefix(p.as_str())
                                .is_some_and(|r| r.starts_with('_'))
                        }) =>
                    {
                        Ty::Err
                    }
                    (n, _) if chan_names::is_habit(n) => {
                        cx.err(
                            "E200",
                            span,
                            "",
                            yan_diag::message(
                                "E200.find_type",
                                &[("n", n), ("chan_names", &chan_names::channel_hint())],
                            ),
                        );
                        Ty::Err
                    }
                    (n, _)
                        if n.contains('.') || n.chars().next().is_some_and(char::is_uppercase) =>
                    {
                        return unsupported(yan_diag::message("E017.type", &[("n", n)]));
                    }
                    (n, _) => {
                        cx.err(
                            "E200",
                            span,
                            "",
                            yan_diag::message("E200.find_type_2", &[("n", n)]),
                        );
                        Ty::Err
                    }
                }
            }
        })
    }
}

/// The std functions with a body that hand-written Yan Core `m` calls and does not define, with
/// the std functions they call, lowered as for a Yan Agent module that calls them (#3968). A call
/// of an intrinsic needs no body. Empty when the lowering stops, so the run reports the call.
pub fn std_bodies(m: &y::Module) -> Vec<y::Item> {
    let defined = |it: &y::Item| match &it.kind {
        y::ItemKind::Fn(f) | y::ItemKind::Gen(f) => Some(f.path.join(".")),
        _ => None,
    };
    let own: HashSet<String> = m.items.iter().filter_map(defined).collect();
    let mut seeds = Vec::new();
    for it in &m.items {
        yan_core::path::walk(it, &mut |_, n| {
            let yan_core::path::Node::Call(c) = n else {
                return;
            };
            let p = c.path.join(".");
            // A bare name is a prelude function, as Yan Agent lowers its calls.
            let std = match c.path.as_slice() {
                [one] => format!("std.prelude.{one}"),
                [first, ..] if first == "std" => p.clone(),
                _ => return,
            };
            if !own.contains(&p)
                && stdlib::decl(&std).is_some_and(|d| !d.intrinsic && d.def.body.is_some())
            {
                seeds.push(p);
            }
        });
    }
    if seeds.is_empty() {
        return Vec::new();
    }
    seeds.sort_unstable();
    seeds.dedup();
    let (h, _) = yan_yag::parse("std.yag", "", false);
    let Some(h) = h else { return Vec::new() };
    let Ok((lowered, _)) =
        stdlib::with_seeds(seeds, || elaborate("std.yag", "", &h, Options::default()))
    else {
        return Vec::new();
    };
    (lowered.items.into_iter())
        .filter(|it| defined(it).is_some_and(|p| !own.contains(&p)))
        .collect()
}

/// The declarations of the std types `names` that hand-written Yan Core `m` names and does not
/// declare, with the std types their fields name, as the elaborator declares them for a Yan Agent
/// module that names them: one declaration of each std type, wherever its Core comes from. Empty
/// when none of `names` is a std type `m` lacks, or the lowering stops, so the run reports the
/// type. `Err` names a type of that set that `m` declares with another layout than the std's
/// (`same_layout`): the std type's layout depends on it, so neither declaration serves (#4102).
pub fn std_types(names: &[&str], m: &y::Module) -> Result<Vec<y::Item>, String> {
    let declared = |it: &y::Item| match &it.kind {
        y::ItemKind::Record(r) => Some(r.path.join(".")),
        y::ItemKind::Sum(s) => Some(s.path.join(".")),
        _ => None,
    };
    // Every type item of `m` claims its name, a newtype or a trait as much as a record or a sum.
    let own: HashMap<String, &y::ItemKind> = (m.items.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Newtype(n) => Some((n.path.join("."), &it.kind)),
            y::ItemKind::Trait(t) => Some((t.path.join("."), &it.kind)),
            _ => declared(it).map(|n| (n, &it.kind)),
        })
        .collect();
    if names.is_empty() {
        return Ok(Vec::new());
    }
    let seeds: Vec<String> = names.iter().map(|n| (*n).to_owned()).collect();
    let (h, _) = yan_yag::parse("std.yag", "", false);
    let Some(h) = h else { return Ok(Vec::new()) };
    let Ok((lowered, _)) =
        stdlib::with_type_seeds(seeds, || elaborate("std.yag", "", &h, Options::default()))
    else {
        return Ok(Vec::new());
    };
    let mut out = Vec::new();
    for it in lowered.items {
        let Some(name) = declared(&it) else { continue };
        match own.get(&name) {
            None => out.push(it),
            Some(mine) if same_layout(mine, &it.kind) => {}
            Some(_) => return Err(name),
        }
    }
    Ok(out)
}

/// Whether type declarations `a` and `b` give their type one layout: the same kind, name and
/// type parameters, and the same fields or variants in order, by name and type. Visibility,
/// attributes and field defaults leave it unchanged.
fn same_layout(a: &y::ItemKind, b: &y::ItemKind) -> bool {
    fn fields(fs: &[y::Field]) -> Vec<(&str, &y::Type)> {
        fs.iter().map(|f| (f.name.as_str(), &f.ty)).collect()
    }
    match (a, b) {
        (y::ItemKind::Record(a), y::ItemKind::Record(b)) => {
            a.path == b.path && a.tparams == b.tparams && fields(&a.fields) == fields(&b.fields)
        }
        (y::ItemKind::Sum(a), y::ItemKind::Sum(b)) => {
            a.path == b.path
                && a.tparams == b.tparams
                && a.variants.len() == b.variants.len()
                && (a.variants.iter().zip(&b.variants)).all(|(x, y)| {
                    x.name == y.name
                        && x.fields.as_deref().map(fields) == y.fields.as_deref().map(fields)
                })
        }
        _ => false,
    }
}

/// Elaborate a parsed Yan Agent module. Returns the Yan Core module and the elaboration diagnostics;
/// when none is an error, the module is ready for `yan_check::check`.
pub fn elaborate(
    file: &str,
    src: &str,
    m: &j::Module,
    opts: Options,
) -> Result<(y::Module, Vec<Diagnostic>), Unsupported> {
    elaborate_in(file, src, m, opts, None).map(|(y, _, d)| (y, d))
}

/// [`elaborate`] for a module of the package whose manifest is `manifest`; a script-form module
/// declares its own (19.1). The table holds the spelling marks and name tables `raise` reads back
/// (RFC 0034); an item with a name-table entry came from source.
pub fn elaborate_in(
    file: &str,
    src: &str,
    m: &j::Module,
    opts: Options,
    manifest: Option<Manifest>,
) -> Result<(y::Module, TriviaTable, Vec<Diagnostic>), Unsupported> {
    elaborate_pkg(file, src, m, opts, manifest, None)
}

/// [`elaborate_in`] for a module of a package whose other modules it may name (RFC 0084 D4): the
/// items it references are copied in under their qualified names.
pub fn elaborate_pkg(
    file: &str,
    src: &str,
    m: &j::Module,
    opts: Options,
    manifest: Option<Manifest>,
    env: Option<&PackageEnv>,
) -> Result<(y::Module, TriviaTable, Vec<Diagnostic>), Unsupported> {
    let linking = env.map(|env| link_pkg(m, env));
    elaborate_linking(file, src, m, linking, opts, manifest)
}

/// [`elaborate_pkg`] of `m` as [`link_pkg`] linked it, so a driver can stop on the modules the
/// link could not read before elaborating (#2785); `None` for a module outside a package.
pub fn elaborate_linking(
    file: &str,
    src: &str,
    m: &j::Module,
    linking: Option<Linking>,
    opts: Options,
    manifest: Option<Manifest>,
) -> Result<(y::Module, TriviaTable, Vec<Diagnostic>), Unsupported> {
    let (linked, mut links) = match linking {
        None => (m.clone(), package::Linked::default()),
        Some(l) => l.linked.map_err(|e| Unsupported {
            what: e.what,
            at: e.at,
            code: e.code,
        })?,
    };
    elaborate_linked(file, src, linked, opts, manifest, &mut links)
}

/// Elaborate an already linked module, retaining declaration homes across stage-zero passes,
/// with Yan Core spelling the built-in std types the module declares a type of the name of by
/// their full paths (`stdlib::built_in`, R1498, #4189).
fn elaborate_linked(
    file: &str,
    src: &str,
    linked: j::Module,
    opts: Options,
    manifest: Option<Manifest>,
    links: &mut package::Linked,
) -> R<(y::Module, TriviaTable, Vec<Diagnostic>)> {
    let shadowed = stdlib::built_in::of(&linked);
    stdlib::built_in::within(shadowed, || {
        elaborate_linked_in(file, src, linked, opts, manifest, links)
    })
}

/// [`elaborate_linked`] once the module's shadowed built-ins are set.
fn elaborate_linked_in(
    file: &str,
    src: &str,
    mut linked: j::Module,
    opts: Options,
    manifest: Option<Manifest>,
    links: &mut package::Linked,
) -> R<(y::Module, TriviaTable, Vec<Diagnostic>)> {
    test_draws::add(&mut linked, &mut links.homes);
    package::declare_local(&mut links.homes, &linked);
    stdsrc::include(&mut linked, &mut links.homes);
    let m = &linked;
    let mut cx = Cx {
        file,
        src,
        strict: opts.strict,
        release: opts.release,
        prove: if m.attrs.iter().any(|d| d.path == ["prove"]) {
            Some("E603")
        } else {
            opts.prove.then_some("W420")
        },
        pres: bounds::pres(m),
        inherited: HashMap::new(),
        stated: false,
        yn: opts.yn,
        ffi: opts.ffi,
        library: opts.library,
        untrusted: opts.untrusted,
        unroll: stage0::unroll_budget(),
        unroll_depth: 0,
        cond_tries: HashMap::new(),
        cond_replay: false,
        previews: Vec::new(),
        diags: Vec::new(),
        marks: Vec::new(),
        lits: Vec::new(),
        origins: Vec::new(),
        built: Vec::new(),
        links: std::mem::take(links),
        reflected: Default::default(),
        sequences: Default::default(),
        conditions: Default::default(),
        field_sites: Default::default(),
        derive_sites: Default::default(),
        method_ranges: Vec::new(),
        derived_expects: Default::default(),
        site: None,
        std: false,
        inferring: None,
        line_starts: Default::default(),
    };
    let manifest = manifest.or_else(|| desugar::manifest(m));
    desugar::edition(m, &mut cx);
    desugar::fields(m, &mut cx);
    desugar::profile(m, &mut cx);
    cap_names::check(m, &mut cx);
    let mut m = desugar::module(m, &mut cx);
    desugar::without_manifest(&mut m);
    dup_items::check(&mut m, &mut cx);
    reify::surface(&m, &mut cx);
    tyapp::hoist(&mut m, &mut cx.links.homes);
    let reified_broken = reify::expand(&mut m, &mut cx)?;
    let mut expanded = typefn::expand(&mut m, &mut cx)?;
    expanded.broken.extend(reified_broken);
    attrfn::surface(&m, &mut cx);
    attrfn::expand(&mut m, &mut cx)?;
    dup_items::check(&mut m, &mut cx);
    derived::expand(&mut m, &mut cx);
    subpre::expand(&mut m, &mut cx)?;
    if let Some(caps) = manifest.as_ref().and_then(|p| p.capabilities.as_ref()) {
        desugar::ceiling(&m, caps, &mut cx);
    }
    impls::check(&mut m, &mut cx);
    reflect::expand(&m, &mut cx)?;
    if manifest.as_ref().is_some_and(|p| p.ffi_unconsented)
        && (cx.ffi
            || m.items
                .iter()
                .any(|it| matches!(it.kind, j::ItemKind::Extern(_))))
    {
        let at = Span {
            line: 1,
            col: 1,
            end_line: 1,
            end_col: 1,
        };
        cx.err(
            "E023",
            at,
            "",
            yan_diag::message("E023.module_holds_foreign", &[]),
        );
    }
    let profile = manifest.as_ref().and_then(|p| p.profile.clone());
    cx.previews = manifest.map(|p| p.previews).unwrap_or_default();
    kernel::prepare(&mut m);
    let m = &m;
    let kernel_consts = kernel::consts(&m.items);
    let mut g = Globals {
        applied: expanded.applied,
        protocols: expanded.protocols,
        endpoints: expanded.endpoints,
        broken: expanded.broken,
        caps: cap_names::Scope::of(m, &cx.links),
        ..Globals::default()
    };
    let std_sums = stdlib::sums(&mut g, m)?;
    let std_classes = stdlib::classes(&mut g, m)?;
    // The std types and bodies copied into the module get no name table: none was written in
    // the source, and raise leaves out exactly such items under a std name (#2869, #3559).
    let mut copied: HashSet<(bool, String)> = (std_classes.iter().chain(&std_sums))
        .map(|n| (false, n.clone()))
        .collect();
    collect(&mut g, m, &mut cx)?;
    tybounds::declared(&g, m, &mut cx);
    g.kernels = kernel::grids(&m.items, &kernel_consts);
    if m.items.iter().any(kernel::is_kernel) {
        g.records
            .insert("TileOrigin".into(), kernel::origin_fields());
    }
    let std_fns = stdlib::collect(&mut g, m)?;
    let mut items = derive_froms(&mut g, m);
    for name in std_classes {
        items.push(y::Item {
            attrs: Vec::new(),
            kind: y::ItemKind::Record(y::Record {
                vis: j::Vis::Pub,
                path: vec![name.clone()],
                tparams: g
                    .type_params
                    .get(&name)
                    .into_iter()
                    .flatten()
                    .map(|n| y::TParam {
                        comptime: false,
                        name: n.clone(),
                        kind: y::Kind::Type,
                        bounds: Vec::new(),
                    })
                    .collect(),
                fields: core_fields(&g.records[&name])?,
            }),
            span: Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            },
        });
    }
    for name in std_sums {
        let variants = g.sums[&name]
            .iter()
            .map(|(v, fs)| {
                Ok(y::Variant {
                    name: v.clone(),
                    fields: if fs.is_empty() {
                        None
                    } else {
                        Some(core_fields(fs)?)
                    },
                })
            })
            .collect::<R<_>>()?;
        let tparams = g
            .type_params
            .get(&name)
            .into_iter()
            .flatten()
            .map(|n| y::TParam {
                comptime: false,
                name: n.clone(),
                kind: y::Kind::Type,
                bounds: Vec::new(),
            })
            .collect();
        items.push(y::Item {
            attrs: Vec::new(),
            kind: y::ItemKind::Sum(y::Sum {
                vis: j::Vis::Pub,
                path: vec![name],
                tparams,
                variants,
            }),
            span: Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            },
        });
    }
    // The std traits the module names, for the checker to type calls through a bound by.
    items.extend(std_traits::declarations(&g));
    let mut proved = false;
    let mut lemmas: Vec<String> = Vec::new();
    // Docstrings are trivia (16.5): an item's own, by index into `items`, and the module's, which
    // rides on the first item elaboration lowers.
    let mut docs: Vec<(usize, Attach, String)> = Vec::new();
    let mut module_doc = m.doc.as_ref().map(|d| d.text.clone());
    if let Some(fs) = g.records.get("TileOrigin") {
        items.push(y::Item {
            attrs: Vec::new(),
            kind: y::ItemKind::Record(y::Record {
                vis: j::Vis::Private,
                path: vec!["TileOrigin".into()],
                tparams: Vec::new(),
                fields: core_fields(fs)?,
            }),
            span: Span {
                line: 1,
                col: 1,
                end_line: 1,
                end_col: 1,
            },
        });
    }
    infer_fail::run(&mut g, m, &mut cx);
    let mut launchable = std::collections::HashSet::new();
    let kernels: std::collections::HashSet<&str> = m
        .items
        .iter()
        .filter(|it| kernel::is_kernel(it))
        .map(|it| it.kind.name())
        .collect();
    let own = cx.module_options();
    // A copied item is elaborated with its own module's options (RFC 0187 D2).
    for it in &m.items {
        cx.set_module_options(cx.links.item_options(it, own));
        let start = cx.diags.len();
        cx.method_ranges.clear();
        cx.site = derived::site(it, &cx);
        let checked = if kernel::is_kernel(it) {
            kernel::check(&g, it, &kernel_consts, &mut cx).and_then(|proved| {
                if proved {
                    launchable.insert(it.kind.name());
                    item(&g, it, &mut cx)
                } else {
                    Ok(None)
                }
            })
        } else if let Some(k) = kernel::launched(it.kind.name())
            && kernels.contains(k)
        {
            // A launch of a kernel that is malformed, not proved or does not fit was reported at
            // the kernel or the launch.
            if launchable.contains(k) && kernel::plan(&g, k).is_ok() {
                item(&g, it, &mut cx)
            } else {
                Ok(None)
            }
        } else {
            main_thread::check(it, &mut cx);
            item(&g, it, &mut cx)
                .and_then(|k| decorators::check(&g, it, &m.attrs, start, &mut cx).map(|()| k))
        };
        let k = match checked {
            Ok(k) => k,
            // R649: report the construct and go on with the next item.
            Err(u) => {
                let at = u.at.unwrap_or(it.span);
                match u.code {
                    Some(code) => cx.err(code, at, it.kind.name(), u.what),
                    None => cx.err("E017", at, it.kind.name(), unsupported_message(&u.what)),
                }
                derived::resite(start, &mut cx);
                cx.links.place_copied(it, &mut cx.diags[start..]);
                continue;
            }
        };
        derived::resite(start, &mut cx);
        cx.links.place_copied(it, &mut cx.diags[start..]);
        if k.is_none() && matches!(it.kind, j::ItemKind::Lemma(_)) && !cx.yn {
            lemmas.push(lines_text(cx.src, it.span));
        }
        if let Some(k) = k {
            for text in lemmas.drain(..) {
                cx.marks.push(marks::Pending {
                    span: it.span,
                    kind: marks::Kind::Item,
                    call: None,
                    mark: Mark::Lemma(text),
                });
            }
            let derived = it
                .decorators
                .iter()
                .filter(|d| d.path == ["derive"])
                .flat_map(|d| d.args.as_deref().unwrap_or_default())
                .filter_map(|a| match &a.kind {
                    j::ArgKind::Expr(j::Expr {
                        kind: j::ExprKind::Name(t),
                        ..
                    }) => Some(Mark::Derived(t.clone())),
                    _ => None,
                });
            // `@@prove` has no node of its own: it rides on the first item elaboration lowers.
            let prove =
                (!proved && m.attrs.iter().any(|d| d.path == ["prove"])).then_some(Mark::Prove);
            proved |= prove.is_some();
            for mark in derived
                .chain(decorators::wire_marks(it))
                .chain(decor_marks::marks(it))
                .chain(prove)
            {
                cx.marks.push(marks::Pending {
                    span: it.span,
                    kind: marks::Kind::Item,
                    call: None,
                    mark,
                });
            }
            let own = match &it.kind {
                j::ItemKind::Func(f) => f.body.as_ref().and_then(|b| b.doc.as_ref()),
                j::ItemKind::Record(r) => r.doc.as_ref(),
                _ => None,
            }
            .map(|d| d.text.clone());
            if let Some(d) = own {
                docs.push((items.len(), Attach::Dangling, d));
            }
            if let Some(d) = module_doc.take() {
                docs.push((items.len(), Attach::Leading, d));
            }
            // 5.4: a `@linear` class must be consumed, which the Yan Core checker enforces (E412);
            // a `@thread_affine` library's capability is neither Send nor Sync (RFC 0135 D4), and
            // tasks that may run at once share a `@shared` one (R342).
            let carried = |name: &str| {
                let on = match name {
                    "thread_affine" => matches!(it.kind, j::ItemKind::Extern(_)),
                    "shared" => matches!(it.kind, j::ItemKind::Trait(_)),
                    "kernel" => matches!(it.kind, j::ItemKind::Func(_)),
                    _ => matches!(it.kind, j::ItemKind::Record(_)),
                };
                on && it.decorators.iter().any(|d| d.path == [name])
            };
            items.push(y::Item {
                attrs: ["linear", "newtype", "thread_affine", "shared", "kernel"]
                    .into_iter()
                    .filter(|n| carried(n))
                    .map(|n| y::Attr {
                        name: n.into(),
                        args: None,
                    })
                    // 5.2: the layout facts of Core read it (RFC 0083 D5).
                    .chain(decorators::cases(it).map(|n| y::Attr {
                        name: "cases".into(),
                        args: Some(vec![y::AttrArg {
                            name: None,
                            value: y::ConstVal::Lit(y::Literal::Int(n.to_string())),
                        }]),
                    }))
                    // R301: `yan test` draws the arguments with these functions.
                    .chain(test_draws::attr(it))
                    // 12.7: native code gives the function this C name.
                    .chain(exports::attr(it))
                    // R304: `yan test --explore` reads the handler a test pins.
                    .chain(decorators::explore(it).map(|h| y::Attr {
                        name: "explore".into(),
                        args: h.map(|(f, ns)| {
                            vec![y::AttrArg {
                                name: None,
                                value: y::ConstVal::Call(
                                    vec![f.into()],
                                    ns.iter()
                                        .map(|n| y::AttrArg {
                                            name: None,
                                            value: y::ConstVal::Lit(y::Literal::Int(n.to_string())),
                                        })
                                        .collect(),
                                ),
                            }]
                        }),
                    }))
                    // 7.6: `yan test` reads the trace a test binds.
                    .chain(decorators::replay(it).map(|path| y::Attr {
                        name: "replay".into(),
                        args: Some(vec![y::AttrArg {
                            name: None,
                            value: y::ConstVal::Lit(y::Literal::Str(path.into())),
                        }]),
                    }))
                    .chain(
                        matches!(it.kind, j::ItemKind::Record(_) | j::ItemKind::Type(_))
                            .then(|| g.layout_attr(it.kind.name()))
                            .flatten(),
                    )
                    .collect(),
                kind: k,
                span: it.span,
            });
        }
    }
    cx.set_module_options(own);
    derived::unmet_expects(&mut cx);
    profile::check(&m.items, profile.as_deref(), &mut cx);
    exports::duplicates(&m.items, &mut cx);
    exports::library_error(&m.items, &mut cx);
    confusable::check(&m.items, &mut cx);
    spin::check(&m.items, &mut cx);
    let std_items = stdlib::lower(&g, &std_fns)?;
    copied.extend(std_items.iter().filter_map(|it| match &it.kind {
        y::ItemKind::Fn(f) => Some((true, f.path.join("."))),
        _ => None,
    }));
    items.extend(std_items);
    items.extend(g.generated.take());
    for (it, name, e) in stage0::in_dependency_order(&m.items) {
        let j::ItemKind::Const { value, .. } = &it.kind else {
            unreachable!("a stage-0 constant")
        };
        if let Some(value) = stage0::constant(&g, it, name, e, value.span, &items, &mut cx)? {
            items.push(y::Item {
                attrs: Vec::new(),
                kind: y::ItemKind::Const(y::Const {
                    vis: it.vis,
                    path: vec![name.into()],
                    ty: g.consts[name].core(),
                    value,
                }),
                span: it.span,
            });
        }
    }
    let copies = copy_out::items(&mut items);
    guard::check(&items, &mut cx);
    cost::check(&g, m, &items, &mut cx);
    if opts.tools {
        tools::attach(&g, m, &mut items, &mut cx);
    }
    let stem = std::path::Path::new(file)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("main")
        .to_owned();
    let mut module = y::Module {
        header: Vec::new(),
        path: vec![stem],
        items,
    };
    let written = variant_locals::rename(&mut module);
    let hashes = yan_core::hash::hash_module(&module).map_err(|e| Unsupported {
        what: e.to_string(),
        at: Some(e.0),
        code: None,
    })?;
    decorators::forbid_built(&module, &mut cx);
    accuracy::check(m, &hashes, &mut cx);
    let mut table = TriviaTable::default();
    let placer = marks::Placer::new(&cx.marks, &cx.lits, &cx.origins);
    let mut placed = placer.placed();
    let mut keys = Vec::with_capacity(module.items.len());
    for (n, (it, h)) in module.items.iter().zip(hashes).enumerate() {
        let key = h.identity.to_string();
        keys.push((key.clone(), it.span));
        let copy = match &it.kind {
            y::ItemKind::Fn(f) => copied.contains(&(true, f.path.join("."))),
            y::ItemKind::Record(y::Record { path, .. }) | y::ItemKind::Sum(y::Sum { path, .. }) => {
                copied.contains(&(false, path.join(".")))
            }
            _ => false,
        };
        if !copy {
            let names = h.names.into_iter();
            let names = names.map(|k| written[n].get(&k).cloned().unwrap_or(k));
            table.set_names(&key, names.collect());
        }
        for (_, attach, text) in docs.iter().filter(|d| d.0 == n) {
            let t = Trivia::Comment {
                text: text.clone(),
                attach: *attach,
            };
            table.add(&key, Vec::new(), t);
        }
        // The copies `copy_out` inserted are elaboration's too (R565), and belong to this item.
        let copied = copies.get(n).map_or(&[][..], Vec::as_slice);
        if !cx.marks.is_empty()
            || !cx.lits.is_empty()
            || !cx.origins.is_empty()
            || !copied.is_empty()
        {
            placer.place(&key, it, copied, &mut table, &mut placed);
        }
    }
    placer.unplaced(&placed, &keys, &mut table);
    // A diagnostic about an item copied from a module of this package is that item's own, as its
    // module reports it: `module` names the module, whose file the driver puts it on (RFC 0187
    // D2). One about a std item or a dependency's is its own package's. One whose item names no
    // copy keeps no module, and the driver shows it here at line 1, saying so. A label at a
    // copied item goes to its module's file, which the driver finds from the module it names;
    // one that names none has no position to show, and the message names the item by its path.
    let homes = &cx.links.homes;
    cx.diags.retain_mut(|d| {
        if !d.span.is_pulled() {
            return true;
        }
        if d.module == package::NOT_OURS {
            return false;
        }
        if !d.module.is_empty() {
            return true;
        }
        match package::copied_home(homes, &d.item) {
            Some(None) => false,
            Some(Some(module)) => {
                d.module = module;
                true
            }
            None => true,
        }
    });
    for d in &mut cx.diags {
        d.labels
            .retain(|l| !l.span.is_pulled() || !l.module.is_empty());
    }
    *links = cx.links;
    Ok((module, table, cx.diags))
}

fn collect(g: &mut Globals, m: &j::Module, cx: &mut Cx) -> R<()> {
    g.views.collect(&m.items);
    // A bound may name a trait declared after it.
    for it in &m.items {
        if let j::ItemKind::Trait(t) = &it.kind {
            let ps = plain_tparams(
                &t.tparams,
                Some(&yan_diag::message("elab.value_parameter_trait", &[])),
            )
            .map_err(|u| u.at(it.span))?;
            if ps.iter().any(|(_, bs)| !bs.is_empty()) {
                return unsupported(yan_diag::message("E017.trait_parameter_bounds", &[]))
                    .map_err(|u| u.at(it.span));
            }
            g.trait_params
                .insert(t.name.clone(), ps.into_iter().map(|(n, _)| n).collect());
        }
    }
    for it in &m.items {
        if decorators::derives(it, "Wire") {
            g.wires.insert(it.kind.name().to_owned());
        }
        for t in decorators::FIELD_TRAITS {
            if decorators::derives(it, t) {
                g.derived.insert((t.to_owned(), it.kind.name().to_owned()));
                // `Ord` gives `TotalOrd` by the same order (RFC 0169 D3).
                if t == "Ord" {
                    g.derived
                        .insert(("TotalOrd".to_owned(), it.kind.name().to_owned()));
                }
            }
        }
        match &it.kind {
            j::ItemKind::Type(t)
                if !t.tparams.is_empty() && !matches!(t.rhs, j::TypeRhs::Sum(_)) =>
            {
                return unsupported(yan_diag::message("E017.generic_types", &[]))
                    .map_err(|u| u.at(it.span));
            }
            j::ItemKind::Type(t) => match &t.rhs {
                j::TypeRhs::Sum(vs) => {
                    for v in vs {
                        g.declare_variant(&v.name, &t.name);
                    }
                    g.sums.insert(t.name.clone(), Vec::new());
                    g.declare_layout(&t.name, it);
                    if !t.tparams.is_empty() {
                        let ps = plain_tparams(&t.tparams, None).map_err(|u| u.at(it.span))?;
                        g.declare_tparams(&t.name, ps, value_kinds(&t.tparams));
                    }
                }
                j::TypeRhs::Alias(ts) => {
                    g.aliases.insert(t.name.clone(), ts.clone());
                }
                _ => {
                    return unsupported(yan_diag::message("E017.newtypes_capability_sets", &[]))
                        .map_err(|u| u.at(it.span));
                }
            },
            j::ItemKind::Record(c) => {
                g.records.insert(c.name.clone(), Vec::new());
                if it.decorators.iter().any(|d| d.path == ["newtype"]) {
                    g.newtypes.insert(c.name.clone());
                    if let Some(e) = desugar::newtype_pred(it) {
                        g.wheres.insert(c.name.clone(), std::rc::Rc::new(e.clone()));
                    }
                }
                if !c.tparams.is_empty() {
                    let ps = plain_tparams(&c.tparams, None).map_err(|u| u.at(it.span))?;
                    g.declare_tparams(&c.name, ps, value_kinds(&c.tparams));
                }
                g.declare_layout(&c.name, it);
                let cli = |d: &j::Decorator| {
                    d.path == ["derive"]
                        && d.args.as_deref().unwrap_or_default().iter().any(|a| {
                            matches!(&a.kind, j::ArgKind::Expr(j::Expr { kind: j::ExprKind::Name(n), .. }) if n == "Cli")
                        })
                };
                if it.decorators.iter().any(cli) {
                    let help = it
                        .decorators
                        .iter()
                        .find(|d| d.path == ["help"])
                        .map(cli::help)
                        .transpose();
                    match help {
                        Ok(h) => {
                            g.clis.insert(c.name.clone(), h.unwrap_or_default());
                        }
                        Err(msg) => cx.err("E269", it.span, &c.name, msg),
                    }
                }
            }
            _ => {}
        }
    }
    let fields = |g: &Globals, fs: &[j::Field], cx: &mut Cx, at: Span| -> R<Vec<Field>> {
        fs.iter()
            .map(|f| {
                Ok(Field {
                    vis: f.vis,
                    name: f.name.clone(),
                    ty: g.ty(&f.ty, cx, at)?,
                    ty_span: f.ty_span,
                    default: f.default.clone(),
                    wire: decorators::wire_name(&f.decorators).map_err(|u| u.at(at))?,
                    attrs: f
                        .decorators
                        .iter()
                        .filter(|d| d.args.is_none())
                        .filter_map(|d| match d.path.as_slice() {
                            [name] => Some(y::Attr {
                                name: name.clone(),
                                args: None,
                            }),
                            _ => None,
                        })
                        .collect(),
                })
            })
            .collect()
    };
    let own = cx.module_options();
    // A copied item is elaborated with its own module's options (RFC 0187 D2).
    for it in &m.items {
        cx.set_module_options(cx.links.item_options(it, own));
        match &it.kind {
            j::ItemKind::Record(c) => {
                let outer = g.scope.borrow().len();
                let vouter = g.vscope.borrow().len();
                g.enter_tparams(&c.name);
                let fs = fields(g, &c.fields, cx, it.span);
                g.scope.borrow_mut().truncate(outer);
                g.vscope.borrow_mut().truncate(vouter);
                let mut fs = fs?;
                let w = decorators::item_wire(it, &c.name, cx);
                for (key, wire, at) in &w.names {
                    match fs.iter_mut().find(|f| f.name == *key) {
                        Some(f) if f.wire.is_none() => f.wire = Some(wire.clone()),
                        Some(_) => cx.err(
                            "E331",
                            *at,
                            &c.name,
                            yan_diag::message("E331.renamed_twice", &[("key", key)]),
                        ),
                        None => cx.err(
                            "E331",
                            *at,
                            &c.name,
                            yan_diag::message("E331.field", &[("name", &c.name), ("key", key)]),
                        ),
                    }
                }
                check_wire_names(&c.name, &fs, it.span, cx);
                g.wire_opts.insert(c.name.clone(), (None, w.ignore));
                g.record_positional.insert(c.name.clone(), c.positional);
                g.records.insert(c.name.clone(), fs);
            }
            j::ItemKind::Type(j::TypeDef {
                name,
                rhs: j::TypeRhs::Sum(vs),
                ..
            }) => {
                let mut out = Vec::new();
                let outer = g.scope.borrow().len();
                let vouter = g.vscope.borrow().len();
                g.enter_tparams(name);
                for v in vs {
                    let fs = fields(g, &v.fields, cx, it.span);
                    out.push((
                        v.name.clone(),
                        fs.inspect_err(|_| {
                            g.scope.borrow_mut().truncate(outer);
                            g.vscope.borrow_mut().truncate(vouter);
                        })?,
                    ));
                    if let Some(w) =
                        decorators::wire_name(&v.decorators).map_err(|u| u.at(it.span))?
                    {
                        g.variant_wire.insert((name.clone(), v.name.clone()), w);
                    }
                }
                g.scope.borrow_mut().truncate(outer);
                g.vscope.borrow_mut().truncate(vouter);
                let w = decorators::item_wire(it, name, cx);
                for (key, wire, at) in &w.names {
                    let variant = out.iter().any(|(v, _)| v == key);
                    let field = out.iter().any(|(_, fs)| fs.iter().any(|f| f.name == *key));
                    let again = if variant {
                        g.variant_wire_of(name, key).is_some()
                    } else {
                        out.iter()
                            .flat_map(|(_, fs)| fs)
                            .any(|f| f.name == *key && f.wire.is_some())
                    };
                    if variant == field {
                        let why = if variant {
                            yan_diag::message(
                                "E331.both_variant_field",
                                &[("key", &key.to_string()), ("name", &name.to_string())],
                            )
                        } else {
                            yan_diag::message(
                                "E331.variant_field",
                                &[("name", &name.to_string()), ("key", &key.to_string())],
                            )
                        };
                        cx.err("E331", *at, name, why);
                    } else if again {
                        cx.err(
                            "E331",
                            *at,
                            name,
                            yan_diag::message("E331.renamed_twice", &[("key", key)]),
                        );
                    } else if variant {
                        g.variant_wire
                            .insert((name.clone(), key.clone()), wire.clone());
                    } else {
                        for f in out.iter_mut().flat_map(|(_, fs)| fs.iter_mut()) {
                            if f.name == *key {
                                f.wire = Some(wire.clone());
                            }
                        }
                    }
                }
                let mut seen = HashSet::new();
                for (v, fs) in &out {
                    let w = g.variant_wire_of(name, v).unwrap_or(v);
                    if !seen.insert(w.clone()) {
                        cx.err(
                            "E331",
                            it.span,
                            name,
                            yan_diag::message(
                                "E331.two_variants_written",
                                &[("name", name), ("w", w)],
                            ),
                        );
                    }
                    check_wire_names(v, fs, it.span, cx);
                }
                g.wire_opts.insert(name.clone(), (w.tag, w.ignore));
                g.sums.insert(name.clone(), out);
            }
            _ => {}
        }
    }
    cx.set_module_options(own);
    for it in &m.items {
        cx.set_module_options(cx.links.item_options(it, own));
        match &it.kind {
            j::ItemKind::Sub(f) => {
                lower::subscript::check_yields(f, cx);
                g.free_subs.insert(f.name.clone(), f.clone());
            }
            j::ItemKind::Func(f)
                if f.tparams
                    .iter()
                    .any(|t| matches!(t, j::TParam::Value { .. })) =>
            {
                let names: Vec<&String> = f
                    .tparams
                    .iter()
                    .filter_map(|t| match t {
                        j::TParam::Value { name, .. } => Some(name),
                        j::TParam::Type { .. } => None,
                    })
                    .collect();
                if names.len() != 1 || f.tparams.len() != 1 {
                    return unsupported(yan_diag::message("E017.more_than_one", &[]));
                }
                // `cx` holds the declaring module's options, set for this item above.
                g.templates.insert(
                    f.name.clone(),
                    (f.clone(), names[0].clone(), cx.module_options()),
                );
            }
            j::ItemKind::Func(f) => {
                // The E901 below is the one diagnostic for a misplaced `unsafe fn`: the rest of
                // it is checked as if it were allowed, so its `Ptr` types do not cascade.
                let outer = cx.ffi;
                cx.ffi |= f.unsafe_at.is_some();
                if let Some(at) = f.unsafe_at
                    && !outer
                {
                    cx.err("E901", at, &f.name, yan_diag::message("E901", &[]));
                }
                let s = sig(g, f, cx);
                cx.ffi = outer;
                let s = s?;
                g.fns.insert(f.name.clone(), s);
                if it.decorators.iter().any(|d| d.path == ["deprecated"]) {
                    g.deprecated.insert(f.name.clone());
                }
                if it.decorators.iter().any(|d| d.path == ["reentrant"]) {
                    g.reentrant.insert(f.name.clone());
                }
                if it.decorators.iter().any(|d| d.path == ["remote"]) {
                    g.remote.insert(f.name.clone());
                }
                if package::own_name(&f.name).starts_with("test_")
                    && let Some(b) = &f.body
                {
                    calls::callees(&b.stmts, &mut g.tested);
                }
            }
            j::ItemKind::Const { name, ty, .. } => {
                let t = g.ty(ty, cx, it.span)?;
                g.consts.insert(name.clone(), t);
            }
            j::ItemKind::Extern(x) => {
                if it.decorators.iter().any(|d| d.path == ["thread_affine"]) {
                    g.thread_affine.insert(cap_type(&x.lib));
                }
                ffi::collect(g, x, it.span, cx)?
            }
            j::ItemKind::Trait(t) => {
                if !t.tparams.is_empty() && t.derived.is_some() {
                    return unsupported(yan_diag::message("E017.generic_traits", &[]));
                }
                *g.scope.borrow_mut() = vec!["Self".into()];
                g.scope.borrow_mut().extend(g.trait_params[&t.name].clone());
                let mut ms = Vec::new();
                for (_, f) in &t.sigs {
                    ms.push((f.name.clone(), sig(g, f, cx)?));
                }
                let declared = supers::declare(g, t, it.span, cx);
                g.scope.borrow_mut().clear();
                declared?;
                if it.decorators.iter().any(|d| d.path == ["output_only"]) {
                    g.output_only.insert(t.name.clone());
                }
                if t.derived.is_some() {
                    g.derived_blocks.insert(t.name.clone());
                }
                g.traits.insert(t.name.clone(), ms);
            }
            _ => {}
        }
    }
    cx.set_module_options(own);
    let mut heads: Vec<genimpl::Head> = Vec::new();
    // The trait and type of each misplaced impl that was registered: a placed impl of the pair
    // takes its place rather than being refused for it.
    let mut misplaced_pairs: HashSet<(String, String)> = HashSet::new();
    for it in &m.items {
        let j::ItemKind::Impl(i) = &it.kind else {
            continue;
        };
        // An impl of a trait that is none is E200 in `bound_names::check`, and has nothing to add.
        if !g.impl_names_trait(i) {
            continue;
        }
        cx.set_module_options(cx.links.item_options(it, own));
        // The module of a copied impl, where a label at it goes.
        let module = if it.span.is_pulled() {
            cx.module_of(&package::impl_key(i))
        } else {
            String::new()
        };
        if !i.tparams.is_empty() {
            if let Some(mut head) = genimpl::collect(g, i, it.span, cx)? {
                // A misplaced impl is reported once, by its own module, and overlaps nothing.
                if coherence::misplaced(cx, it, i, &head.tr, &head.for_ty) {
                    continue;
                }
                if let Some(first) = genimpl::overlap(&heads, &head.tr, &head.params, &head.for_ty)
                    && coherence::reports_overlap(cx, it, &first.module, &head.for_ty)
                {
                    let (at, from) = (first.at, first.module.clone());
                    cx.err(
                        "E220",
                        head.at,
                        &head.tr,
                        yan_diag::message(
                            "E220.impl_overlaps_earlier",
                            &[
                                ("tr", &head.tr.to_string()),
                                ("for_ty", &head.for_ty.to_string()),
                            ],
                        ),
                    );
                    cx.label_in(
                        at,
                        &yan_diag::message("E220.label_first_implemented", &[]),
                        &from,
                    );
                }
                head.module = module;
                heads.push(head);
            }
            continue;
        }
        if let Some((from, f)) = from_impl(i) {
            let a = g.ty(from, cx, it.span)?;
            let for_ty = g.ty(&i.for_ty, cx, it.span)?;
            coherence::misplaced(cx, it, i, "From", &for_ty);
            let name = from_fn_name(it, i, cx);
            let s = sig(g, f, cx)?;
            g.fns.insert(name.clone(), s);
            g.froms.insert(Globals::from_key(&a, &for_ty), name);
            method_attrs::declare_from(g, &a, &for_ty, &i.fns[0].0);
            continue;
        }
        if is_index_impl(i) {
            let for_ty = g.ty(&i.for_ty, cx, it.span)?;
            coherence::misplaced(cx, it, i, "Index", &for_ty);
            let at = &i.subs[0].1;
            lower::subscript::check_yields(at, cx);
            g.subs.insert(for_ty.to_string(), at.clone());
            method_attrs::declare(g, &for_ty.to_string(), &i.subs);
            continue;
        }
        if reported_std_impl(g, i) {
            continue;
        }
        let Some(tr) = impl_trait(i) else {
            return unsupported(yan_diag::message("E017.generic_impls", &[]));
        };
        let args = trait_args(g, &tr, &i.args, "E017.generic_impls", it.span, cx)?;
        let for_ty = g.ty(&i.for_ty, cx, it.span)?;
        let key = for_ty.to_string();
        // Overlap is of the for-type and the trait's arguments together (R1229).
        let head = if args.is_empty() {
            for_ty.clone()
        } else {
            Ty::Tuple([for_ty.clone()].into_iter().chain(args.clone()).collect())
        };
        let misplaced = coherence::misplaced(cx, it, i, &tr, &for_ty);
        let pair = (tr.clone(), key.clone());
        let clash = g.impls.get(&pair).is_some_and(|a| *a != args);
        let first = genimpl::overlap(&heads, &tr, &[], &head).map(|h| (h.at, h.module.clone()));
        // A misplaced impl, reported once, gives way to any other impl of the pair.
        if misplaced && (clash || first.is_some()) {
            continue;
        }
        // A method is found by its type and name alone, so a second impl of the trait
        // at other arguments has nowhere to put its methods yet.
        if clash && !misplaced_pairs.contains(&pair) {
            return unsupported(yan_diag::message(
                "E017.second_impl_arguments",
                &[("tr", &tr), ("key", &key)],
            ));
        }
        *g.self_ty.borrow_mut() = Some(for_ty.clone());
        for (_, f) in &i.fns {
            let s = sig(g, f, cx)?;
            let of = g.methods.entry((key.clone(), f.name.clone())).or_default();
            of.retain(|(t, _)| *t != tr);
            of.push((tr.clone(), s));
        }
        method_attrs::declare(g, &key, &i.fns);
        *g.self_ty.borrow_mut() = None;
        if misplaced {
            misplaced_pairs.insert(pair.clone());
            g.impls.insert(pair, args);
            continue;
        }
        if let Some((at, from)) = first {
            if coherence::reports_overlap(cx, it, &from, &for_ty) {
                cx.err(
                    "E220",
                    it.span,
                    &tr,
                    yan_diag::message("E220.already_implements", &[("key", &key), ("tr", &tr)]),
                );
                cx.label_in(
                    at,
                    &yan_diag::message("E220.label_first_implemented", &[]),
                    &from,
                );
            }
        } else {
            misplaced_pairs.remove(&pair);
            g.impls.insert(pair, args);
            genimpl::claim(g, i, &tr, &[], &for_ty);
        }
        heads.push(genimpl::Head {
            tr,
            params: Vec::new(),
            for_ty: head,
            at: it.span,
            module,
        });
    }
    cx.set_module_options(own);
    std_traits::collect(g, m);
    bound_names::check(g, m, cx);
    supers::check(g, m, cx)
}

fn f_span(t: &j::Trait, n: &str) -> Span {
    t.sigs
        .iter()
        .find(|(_, f)| f.name == n)
        .map(|(_, f)| f.name_span)
        .expect("a method of the trait")
}

/// `impl From[E] for T` with its one `convert` function; it lowers to a free function that `?`
/// calls to convert an `E` failure into `T` (8.1).
fn from_impl(i: &j::Impl) -> Option<(&j::Type, &j::FuncDef)> {
    match (i.trait_.as_slice(), i.args.as_slice(), i.fns.as_slice()) {
        ([t], [a], [(_, f)]) if t == "From" && i.assoc.is_empty() && f.name == "convert" => {
            Some((a, f))
        }
        _ => None,
    }
}

/// The function an `impl From` lowers to. A copied impl's name starts with its own module, as a
/// copied function's does, so a diagnostic in its body goes back to that module's file (#3799).
fn from_fn_name(it: &j::Item, i: &j::Impl, cx: &Cx) -> String {
    let text = |t: &j::Type| match t {
        j::Type::Named { path, .. } => path.join("_"),
        _ => "t".into(),
    };
    let name = format!("{}__from_{}", text(&i.for_ty), text(&i.args[0]));
    let module = if it.span.is_pulled() || !cx.links.unit.is_empty() {
        cx.module_of(&package::impl_key(i))
    } else {
        String::new()
    };
    if module.is_empty() {
        name
    } else {
        format!("{module}.{name}")
    }
}

/// `impl Index[K] for T` with its one subscript `at` (4.4, R457).
fn is_index_impl(i: &j::Impl) -> bool {
    matches!(i.trait_.as_slice(), [t] if t == "Index")
        && i.args.len() == 1
        && i.fns.is_empty()
        && matches!(i.subs.as_slice(), [(_, s)] if s.name == "at")
}

/// An impl of `From` or `Index` that is neither of their lowered forms: E298 reports it (RFC 0115 D4).
fn reported_std_impl(g: &Globals, i: &j::Impl) -> bool {
    matches!(i.trait_.as_slice(), [t] if (t == "From" || t == "Index") && !g.traits.contains_key(t))
        && i.args.len() == 1
        && from_impl(i).is_none()
        && !is_index_impl(i)
}

fn impl_trait(i: &j::Impl) -> Option<String> {
    match i.trait_.as_slice() {
        [t] => Some(t.clone()),
        _ => None,
    }
}

/// The arguments an impl or a bound gives trait `tr`, one per parameter of the trait (RFC 0126 D1).
/// `std` is the message for a trait with arguments that the module does not declare.
fn trait_args(
    g: &Globals,
    tr: &str,
    args: &[j::Type],
    std: &str,
    at: Span,
    cx: &mut Cx,
) -> R<Vec<Ty>> {
    let takes = match g.trait_params.get(tr) {
        Some(ps) => ps.len(),
        None if args.is_empty() => 0,
        None => return unsupported(yan_diag::message(std, &[])),
    };
    bound_names::arity(tr, args.len(), takes, at)?;
    args.iter().map(|a| g.ty(a, cx, at)).collect()
}

/// The type parameters of a function or an impl with the bounds on each, brought into scope so
/// that a bound's arguments may name them; `value` names the refused value parameter.
fn tparams(
    g: &Globals,
    ps: &[j::TParam],
    value: &str,
    at: Span,
    cx: &mut Cx,
) -> R<Vec<(String, Vec<tybounds::Bound>)>> {
    let mut out = Vec::new();
    for t in ps {
        let j::TParam::Type { name, .. } = t else {
            return unsupported(value);
        };
        g.scope.borrow_mut().push(name.clone());
    }
    for t in ps {
        let j::TParam::Type { name, bounds } = t else {
            unreachable!("refused above");
        };
        let mut bs = Vec::new();
        for b in bounds {
            let j::Bound::Path { path, args } = b else {
                return unsupported(yan_diag::message("E017.generic_nat_bounds", &[]));
            };
            // A path of several names is one the linker resolved to no item.
            let tr = path.join(".");
            let args = bound_names::args(g, &tr, args, "E017.generic_nat_bounds", at, cx)?;
            bs.push(tybounds::Bound { tr, args });
        }
        out.push((name.clone(), bs));
    }
    Ok(out)
}

/// Type parameters of a declared type with the traits that bound each; `value` names the
/// refused value parameter.
fn plain_tparams(ps: &[j::TParam], value: Option<&str>) -> R<Vec<(String, Vec<tybounds::Bound>)>> {
    let mut out = Vec::new();
    for t in ps {
        let (name, bounds) = match (t, value) {
            (j::TParam::Type { name, bounds }, _) => (name, bounds),
            (j::TParam::Value { name, ty }, None) if nat_ty(ty) => {
                out.push((name.clone(), Vec::new()));
                continue;
            }
            (j::TParam::Value { .. }, None) => {
                return unsupported(yan_diag::message("E017.value_parameter_nat", &[]));
            }
            (j::TParam::Value { .. }, Some(v)) => return unsupported(v),
        };
        let mut bs = Vec::new();
        for b in bounds {
            match b {
                // A path of several names is one the linker resolved to no item.
                j::Bound::Path { path, args } if args.is_empty() => {
                    bs.push(tybounds::Bound::plain(path.join(".")))
                }
                _ => return unsupported(yan_diag::message("E017.generic_nat_bounds", &[])),
            }
        }
        out.push((name.clone(), bs));
    }
    Ok(out)
}

/// The `Nat` of a value parameter `n: Nat`.
fn nat_ty(t: &j::Type) -> bool {
    matches!(t, j::Type::Named { path, args } if path == &["Nat"] && args.is_empty())
}

/// Which of the parameters of a generic declaration are values, when one is.
fn value_kinds(ps: &[j::TParam]) -> Option<Vec<bool>> {
    let ks: Vec<bool> = ps
        .iter()
        .map(|p| matches!(p, j::TParam::Value { .. }))
        .collect();
    ks.contains(&true).then_some(ks)
}

pub(crate) fn sig(g: &Globals, f: &j::FuncDef, cx: &mut Cx) -> R<Sig> {
    let outer = g.scope.borrow().len();
    let r = tparams(
        g,
        &f.tparams,
        &yan_diag::message("elab.value_type_parameters", &[]),
        f.name_span,
        cx,
    )
    .and_then(|tparams| sig_body(g, f, tparams, cx));
    g.scope.borrow_mut().truncate(outer);
    r
}

fn sig_body(
    g: &Globals,
    f: &j::FuncDef,
    tparams: Vec<(String, Vec<tybounds::Bound>)>,
    cx: &mut Cx,
) -> R<Sig> {
    let mut params = Vec::new();
    let mut ghosts = Vec::new();
    let mut positional = f.params.iter().any(|p| matches!(p, j::Param::Slash));
    for p in &f.params {
        match p {
            j::Param::Slash => positional = false,
            // A ghost parameter exists only in proofs: erased here and at every call (8.7).
            j::Param::Value {
                conv: Some(j::Conv::Ghost),
                name,
                ..
            } => ghosts.push((params.len() + ghosts.len(), name.clone())),
            j::Param::Pack { .. } => {
                return unsupported(yan_diag::message("E017.argument_packs", &[]));
            }
            j::Param::Value {
                conv,
                name,
                span,
                ty,
                default,
            } => params.push(P {
                name: name.clone(),
                conv: match conv {
                    None => y::Conv::Let,
                    Some(j::Conv::Var) => y::Conv::Inout,
                    Some(j::Conv::Take) => y::Conv::Sink,
                    Some(j::Conv::Ghost) => unreachable!("ghost parameters are erased above"),
                },
                ty: g.ty(ty, cx, *span)?,
                default: default.clone(),
                positional,
                span: *span,
            }),
        }
    }
    let (ret, fail) = match &f.ret {
        None => (Ty::Unit, None),
        Some(r) => {
            let ret = match &r.ty {
                Some(t) => g.ty(t, cx, f.name_span)?,
                None => Ty::Unit,
            };
            let mut members = Vec::new();
            for p in &r.fail {
                // A std error type named through its module (R1274) resolves as a type does.
                let std = |m: &str, n: &str| stdlib::std_key(m, n).is_some();
                if matches!(p, j::Type::Named { path, .. }
                    if path.len() != 1 && !matches!(path.as_slice(), [m, n] if std(m, n)))
                {
                    return unsupported(yan_diag::message("E017.qualified_error_type", &[]));
                }
                let t = g.ty(p, cx, f.name_span)?;
                union_add(&mut members, t);
            }
            if members.len() > 8 {
                cx.warn(
                    "W805",
                    fail_span(cx.src, f.name_span),
                    &f.name,
                    yan_diag::message("W805", &[("members", &members.len().to_string())]),
                );
            }
            let fail = match members.len() {
                0 => None,
                1 => members.pop(),
                _ => Some(Ty::Union(members)),
            };
            (ret, fail)
        }
    };
    let mut cap_tys = Vec::new();
    let caps = match &f.uses {
        None | Some(j::Uses::None) => Vec::new(),
        Some(j::Uses::Caps(cs)) => {
            let mut out = Vec::new();
            for c in cs {
                let [n] = c.path.as_slice() else {
                    return unsupported(yan_diag::message("E017.qualified_capabilities", &[]));
                };
                let upper = n.chars().next().is_some_and(char::is_uppercase);
                let binding = match &c.alias {
                    Some(a) => a.clone(),
                    None if upper => cap_binding(n),
                    None => n.clone(),
                };
                let t = yan_core::facts::uses_trait(n);
                if t != cap_type(&binding) {
                    cap_tys.push((binding.clone(), t));
                }
                out.push(binding);
            }
            out
        }
    };
    Ok(Sig {
        tparams,
        params,
        ret,
        fail,
        caps,
        cap_tys,
        from: f.ret.as_ref().map(|r| r.from.clone()).unwrap_or_default(),
        ghosts,
        is_unsafe: f.unsafe_at.is_some(),
        cond_ret: false,
    })
}

/// Adds `t` to an error union's members, flattening a union alias and skipping repeats.
fn union_add(ms: &mut Vec<Ty>, t: Ty) {
    let ts = match t {
        Ty::Union(ts) => ts,
        t => vec![t],
    };
    for t in ts {
        if !ms.contains(&t) {
            ms.push(t);
        }
    }
}

/// The error type after `fail` on the header line of the function named at `name`.
fn fail_span(src: &str, name: Span) -> Span {
    let line = src.lines().nth(name.line as usize - 1).unwrap_or("");
    let Some(k) = line.find(" fail ") else {
        return name;
    };
    let col = (k + " fail ".len() + 1) as u32;
    let text = line[k + " fail ".len()..].trim_end().trim_end_matches(':');
    Span {
        line: name.line,
        col,
        end_line: name.line,
        end_col: col + text.trim_end().chars().count() as u32,
    }
}

pub(crate) fn const_val(e: &j::Expr) -> R<y::ConstVal> {
    Ok(y::ConstVal::Lit(match &e.kind {
        j::ExprKind::Lit(l) => lower::literal(l)?,
        j::ExprKind::Unary("-", x) => match &x.kind {
            j::ExprKind::Lit(j::Lit::Int(s)) => y::Literal::Int(format!("-{s}")),
            j::ExprKind::Lit(j::Lit::Float(s)) => y::Literal::Float(format!("-{s}")),
            _ => return unsupported(yan_diag::message("E017.non_literal_defaults", &[])),
        },
        _ => return unsupported(yan_diag::message("E017.non_literal_defaults", &[])),
    }))
}

/// R432: `@derive(From)` on a sum gives a conversion from the field type of each variant with
/// exactly one field of a nominal type, unless two variants share that type.
fn derive_froms(g: &mut Globals, m: &j::Module) -> Vec<y::Item> {
    let mut items = Vec::new();
    for it in &m.items {
        let j::ItemKind::Type(t) = &it.kind else {
            continue;
        };
        let derives_from = it.decorators.iter().any(|d| {
            d.path == ["derive"]
                && d.args.iter().flatten().any(|a| {
                    matches!(&a.kind, j::ArgKind::Expr(j::Expr { kind: j::ExprKind::Name(n), .. })
                        if n == "From")
                })
        });
        let Some(variants) = g.sums.get(&t.name).filter(|_| derives_from) else {
            continue;
        };
        let singles: Vec<(&str, &Field, String)> = variants
            .iter()
            .filter_map(|(v, fs)| match fs.as_slice() {
                [
                    f @ Field {
                        ty: Ty::Data(d), ..
                    },
                ] => Some((v.as_str(), f, d.clone())),
                _ => None,
            })
            .collect();
        let mut made = Vec::new();
        for (v, f, d) in &singles {
            if singles.iter().filter(|(_, _, e)| e == d).count() > 1 {
                continue;
            }
            let name = format!("{}__from_{v}", t.name);
            let at = it.span;
            let sum = Ty::Data(t.name.clone());
            let ctor = y::Rhs::Ctor(y::Ctor::Named {
                path: vec![(*v).to_owned()],
                targs: Vec::new(),
                fields: vec![(f.name.clone(), y::Atom::Name("e".into(), at))],
            });
            let body = vec![
                y::Stmt {
                    kind: y::StmtKind::Let {
                        mutable: false,
                        pat: y::Pat::Bind("r".into()),
                        pat_span: at,
                        ty: sum.core(),
                        rhs: ctor,
                        rhs_span: at,
                    },
                    span: at,
                },
                y::Stmt {
                    kind: y::StmtKind::Ret(y::Atom::Name("r".into(), at)),
                    span: at,
                },
            ];
            items.push(y::Item {
                attrs: Vec::new(),
                kind: y::ItemKind::Fn(y::FnDef {
                    vis: j::Vis::Private,
                    is_unsafe: false,
                    path: vec![name.clone()],
                    name_span: at,
                    tparams: Vec::new(),
                    params: vec![y::Param::Value {
                        comptime: false,
                        conv: y::Conv::Sink,
                        name: "e".into(),
                        ty: f.ty.core(),
                    }],
                    ret: sum.core(),
                    from: Vec::new(),
                    fail: None,
                    contracts: Vec::new(),
                    body: Some(y::Block { stmts: body }),
                }),
                span: at,
            });
            made.push((Globals::from_key(&Ty::Data(d.clone()), &sum), name));
        }
        g.froms.extend(made);
    }
    items
}

fn core_fields(fs: &[Field]) -> R<Vec<y::Field>> {
    fs.iter()
        .map(|f| {
            Ok(y::Field {
                attrs: f.attrs.clone(),
                vis: f.vis,
                name: f.name.clone(),
                ty: f.ty.core(),
                default: f.default.as_ref().map(const_val).transpose()?,
            })
        })
        .collect()
}

fn core_tparams(g: &Globals, name: &str) -> Vec<y::TParam> {
    g.type_params
        .get(name)
        .into_iter()
        .flatten()
        .enumerate()
        .map(|(k, n)| {
            let value = g.value_params.get(name).is_some_and(|v| v[k]);
            y::TParam {
                comptime: value,
                name: n.clone(),
                kind: if value { y::Kind::Nat } else { y::Kind::Type },
                bounds: g
                    .type_bounds
                    .get(name)
                    .map(|bs| bs[k].iter().map(tybounds::Bound::core).collect())
                    .unwrap_or_default(),
            }
        })
        .collect()
}

fn item(g: &Globals, it: &j::Item, cx: &mut Cx) -> R<Option<y::ItemKind>> {
    Ok(Some(match &it.kind {
        j::ItemKind::Verbatim(_) | j::ItemKind::Sub(_) => return Ok(None),
        j::ItemKind::Record(c) => y::ItemKind::Record(y::Record {
            vis: it.vis,
            path: vec![c.name.clone()],
            tparams: core_tparams(g, &c.name),
            fields: match g.bits(&c.name) {
                Some(n) => vec![lower::bits::core_field(n)],
                None => {
                    let mut fields = core_fields(&g.records[&c.name])?;
                    if let Some(e) = desugar::newtype_pred(it) {
                        refined::field(g, &c.name, &c.fields[0], e, &mut fields[0], cx)?;
                    }
                    fields
                }
            },
        }),
        j::ItemKind::Type(t) => match &t.rhs {
            j::TypeRhs::Sum(_) => {
                let mut variants = Vec::new();
                for (name, fs) in &g.sums[&t.name] {
                    variants.push(y::Variant {
                        name: name.clone(),
                        fields: if fs.is_empty() {
                            None
                        } else {
                            Some(core_fields(fs)?)
                        },
                    });
                }
                y::ItemKind::Sum(y::Sum {
                    vis: it.vis,
                    path: vec![t.name.clone()],
                    tparams: core_tparams(g, &t.name),
                    variants,
                })
            }
            _ => return Ok(None),
        },
        j::ItemKind::Const {
            value:
                j::Expr {
                    kind: j::ExprKind::Stage(_),
                    ..
                },
            ..
        } => return Ok(None),
        j::ItemKind::Const { name, value, .. } => match global::item(g, it.vis, name, value)? {
            Some(k) => k,
            None => y::ItemKind::Const(y::Const {
                vis: it.vis,
                path: vec![name.clone()],
                ty: g.consts[name].core(),
                value: const_val(value)?,
            }),
        },
        j::ItemKind::Lemma(f) => {
            let declared = matches!(&f.uses, Some(j::Uses::Caps(cs)) if !cs.is_empty());
            if declared {
                cx.err("E605", f.name_span, &f.name, yan_diag::message("E605", &[]));
            }
            let mut uses = Vec::new();
            if let Some(b) = f.body.as_ref().filter(|_| !declared) {
                lower::cap_uses(&b.stmts, &mut uses);
            }
            let params: Vec<&str> = f
                .params
                .iter()
                .filter_map(|p| match p {
                    j::Param::Value { name, .. } => Some(name.as_str()),
                    _ => None,
                })
                .collect();
            for (c, at) in uses {
                if !params.contains(&c.as_str()) {
                    cx.err(
                        "E605",
                        at,
                        &f.name,
                        yan_diag::message("E605.lemma_uses_capabilities", &[("c", &c)]),
                    );
                }
            }
            return Ok(None);
        }
        j::ItemKind::Func(f) if g.templates.contains_key(&f.name) => return Ok(None),
        j::ItemKind::Func(f) => {
            ex_panics::check(cx, f);
            if it.vis.is_pub() && package::own_name(&f.name) != "main" {
                let body = f.body.as_ref();
                let documented = body
                    .and_then(|b| b.doc.as_ref())
                    .is_some_and(|d| !d.is_missing());
                if !documented {
                    cx.warn(
                        "W830",
                        f.name_span,
                        &f.name,
                        yan_diag::message("W830", &[("name", &f.name)]),
                    );
                    if cx.release {
                        cx.err(
                            "E026",
                            f.name_span,
                            &f.name,
                            yan_diag::message("E026", &[("name", &f.name)]),
                        );
                    }
                }
                let has_ex = body.is_some_and(|b| {
                    b.contracts
                        .iter()
                        .any(|c| matches!(c, j::Contract::Ex { .. }))
                });
                if cx.release && !has_ex && !g.tested.contains(&f.name) {
                    cx.err(
                        "E601",
                        f.name_span,
                        &f.name,
                        yan_diag::message("E601", &[("name", &f.name)]),
                    );
                } else if cx.yn && !has_ex {
                    cx.warn(
                        "W813",
                        f.name_span,
                        &f.name,
                        yan_diag::message("W813", &[("name", &f.name)]),
                    );
                }
            }
            if !cx.yn
                && let Some(b) = &f.body
            {
                for c in &b.contracts {
                    if let j::Contract::Ex { expr, with, .. } = c
                        && with.is_empty()
                        && let Some(text) = source_text(cx.src, expr.span)
                    {
                        cx.marks.push(marks::Pending {
                            span: it.span,
                            kind: marks::Kind::Item,
                            call: None,
                            mark: Mark::Example(text),
                        });
                    }
                    if let j::Contract::Cost { steps, alloc } = c {
                        let text = |e: &Option<j::Expr>| {
                            e.as_ref().and_then(|e| bound_text(cx.src, e.span))
                        };
                        let mark = Mark::Cost(text(steps), text(alloc));
                        cx.marks.push(marks::Pending {
                            span: it.span,
                            kind: marks::Kind::Item,
                            call: None,
                            mark,
                        });
                    }
                }
            }
            if !cx.yn {
                ghost_marks(g, f, it.span, cx);
            }
            for (k, p) in f.params.iter().enumerate() {
                if matches!(p, j::Param::Value { ty, .. } if lower::is_view(ty)) {
                    cx.marks.push(marks::Pending {
                        span: it.span,
                        kind: marks::Kind::Param(k),
                        call: None,
                        mark: Mark::View,
                    });
                }
            }
            if f.ret
                .as_ref()
                .and_then(|r| r.ty.as_ref())
                .is_some_and(lower::is_view)
            {
                cx.marks.push(marks::Pending {
                    span: it.span,
                    kind: marks::Kind::Item,
                    call: None,
                    mark: Mark::View,
                });
            }
            // A function that clashed with a free `sub` (E250) has no signature.
            let Some(sig) = g.fns.get(&f.name) else {
                return Ok(None);
            };
            let outer = cx.ffi;
            cx.ffi |= f.unsafe_at.is_some();
            tybounds::signature(g, sig, f, cx);
            let def = with_prove(&it.decorators, cx, |cx| {
                lower::function(g, f, sig, it.vis.is_pub(), cx)
            });
            cx.ffi = outer;
            let def = def?;
            if g.reentrant.contains(&f.name) && !sig.params.is_empty() {
                g.generated.borrow_mut().push(y::Item {
                    attrs: Vec::new(),
                    kind: y::ItemKind::Fn(lower::reentrant::lent(g, &def, sig)),
                    span: it.span,
                });
            }
            y::ItemKind::Fn(def)
        }
        j::ItemKind::Extern(x) => y::ItemKind::Extern(ffi::lower(g, x, cx)?),
        j::ItemKind::Trait(t) => y::ItemKind::Trait(y::Trait {
            is_unsafe: t.unsafe_,
            vis: it.vis,
            path: vec![t.name.clone()],
            tparams: g.trait_params[&t.name]
                .iter()
                .map(|n| y::TParam {
                    comptime: false,
                    name: n.clone(),
                    kind: y::Kind::Type,
                    bounds: Vec::new(),
                })
                .collect(),
            supers: (g.supers.get(&t.name).into_iter().flatten())
                .map(tybounds::Bound::core)
                .collect(),
            assoc: t.assoc.clone(),
            sigs: g.traits[&t.name]
                .iter()
                .map(|(n, s)| defaults::method(g, t, n, s, f_span(t, n), cx))
                .collect::<R<_>>()?,
            derived: None,
        }),
        j::ItemKind::Impl(i) if !g.impl_names_trait(i) => return Ok(None),
        j::ItemKind::Impl(i) if !i.tparams.is_empty() => {
            return genimpl::lower(g, i, it.span, cx);
        }
        j::ItemKind::Impl(i) if is_index_impl(i) || reported_std_impl(g, i) => return Ok(None),
        j::ItemKind::Impl(i) if let Some((_, f)) = from_impl(i) => {
            let name = from_fn_name(it, i, cx);
            let f = j::FuncDef {
                unsafe_at: None,
                name: name.clone(),
                ..f.clone()
            };
            let at = cx.diags.len();
            let def = package::method_body(cx, i, &f, name.clone(), |cx| {
                lower::function(g, &f, &g.fns[&name], false, cx)
            })?;
            cx.method_ranges.push(at..cx.diags.len());
            y::ItemKind::Fn(def)
        }
        j::ItemKind::Impl(i) => {
            let tr = impl_trait(i).expect("checked in collect");
            let for_ty = g.ty(&i.for_ty, cx, it.span)?;
            let key = for_ty.to_string();
            *g.self_ty.borrow_mut() = Some(for_ty.clone());
            let mut fns = Vec::new();
            for (decs, f) in &i.fns {
                let of = &g.methods[&(key.clone(), f.name.clone())];
                let (_, s) = of.iter().find(|(t, _)| *t == tr).expect("collected");
                let at = cx.diags.len();
                let spelled = defaults::Spelled::of(cx);
                self_param::mark(f, s, cx);
                tybounds::signature(g, s, f, cx);
                let name = format!("{}.{}", yan_core::type_text(&for_ty.core()), f.name);
                fns.push(package::method_body(cx, i, f, name, |cx| {
                    with_prove(decs, cx, |cx| lower::function(g, f, s, false, cx))
                }));
                defaults::once(cx, at);
                spelled.specialized(cx, it.span, &f.name);
                cx.method_ranges.push(at..cx.diags.len());
            }
            let mut assoc = Vec::new();
            for (n, t) in &i.assoc {
                assoc.push((n.clone(), g.ty(t, cx, it.span)?.core()));
            }
            *g.self_ty.borrow_mut() = None;
            y::ItemKind::Impl(y::Impl {
                is_unsafe: i.unsafe_,
                tparams: Vec::new(),
                trait_: tybounds::Bound {
                    args: g.impls.get(&(tr.clone(), key)).cloned().unwrap_or_default(),
                    tr,
                }
                .core(),
                for_ty: for_ty.core(),
                assoc,
                fns: fns.into_iter().collect::<R<_>>()?,
            })
        }
    }))
}

#[cfg(test)]
mod actor_selftest;
#[cfg(test)]
mod aug_assign_selftest;
#[cfg(test)]
mod auto_traits_selftest;
#[cfg(test)]
mod bound_calls_selftest;
#[cfg(test)]
mod bound_names_selftest;
#[cfg(test)]
mod global_selftest;
#[cfg(test)]
mod std_traits_selftest;
#[cfg(test)]
mod supervisor_selftest;
#[cfg(test)]
mod trait_contracts_selftest;

#[cfg(test)]
mod lints_selftest;
#[cfg(test)]
mod selftest;

#[cfg(test)]
mod session_selftest;

#[cfg(test)]
mod cap_sharing_selftest;
#[cfg(test)]
mod package_selftest;
#[cfg(test)]
mod packed_place_selftest;
#[cfg(test)]
mod par_each_selftest;
#[cfg(test)]
mod par_map_selftest;
#[cfg(test)]
mod stdlib_selftest;

#[cfg(test)]
mod meta_selftest;

#[cfg(test)]
mod simd_selftest;

#[cfg(test)]
mod subscript_selftest;

#[cfg(test)]
mod ffi_selftest;

#[cfg(test)]
mod order_selftest;

#[cfg(test)]
mod std_closure_fail_selftest;

#[cfg(test)]
mod infer_fail_selftest;
#[cfg(test)]
mod lazy_closure_fail_selftest;

#[cfg(test)]
mod copy_closure_fail_selftest;

#[cfg(test)]
mod float_keys_selftest;
#[cfg(test)]
mod fn_uses_selftest;

#[cfg(test)]
mod iter_view_selftest;
#[cfg(test)]
mod loan_join_selftest;
#[cfg(test)]
mod pass_through_selftest;
#[cfg(test)]
mod sink_escape_selftest;
#[cfg(test)]
mod view_copy_selftest;
#[cfg(test)]
mod zone_literal_selftest;

/// The rest of the line from the start of `span`: an `ex` expression runs to the end of its line.
fn source_text(src: &str, span: yan_diag::Span) -> Option<String> {
    let line = src.lines().nth(span.line as usize - 1)?;
    line.get(span.col as usize - 1..)
        .map(|t| t.trim_end().to_owned())
}

/// A `cost` bound as written: from its start to the next `,` outside brackets, a comment or the
/// end of the line.
fn bound_text(src: &str, span: yan_diag::Span) -> Option<String> {
    let rest = source_text(src, span)?;
    let mut depth = 0;
    let end = rest
        .char_indices()
        .find(|&(_, c)| {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
            depth == 0 && (c == ',' || c == '#')
        })
        .map_or(rest.len(), |(k, _)| k);
    Some(rest[..end].trim_end().to_owned())
}

/// The item starting at `span` as written: its line and the indented lines after it. A lemma's
/// span ends at its header.
fn lines_text(src: &str, span: yan_diag::Span) -> String {
    let mut lines: Vec<&str> = src.lines().skip(span.line as usize - 1).collect();
    let head = lines.first().map_or(0, |_| 1);
    let body = lines[head..]
        .iter()
        .take_while(|l| l.trim().is_empty() || l.starts_with([' ', '\t']))
        .count();
    lines.truncate(head + body);
    while lines.last().is_some_and(|l| l.trim().is_empty()) {
        lines.pop();
    }
    lines.join("\n")
}

/// A parameter's text from `span` to the comma or bracket that ends it.
fn param_text(src: &str, span: yan_diag::Span) -> Option<String> {
    let rest = src
        .lines()
        .nth(span.line as usize - 1)?
        .get(span.col as usize - 1..)?;
    let mut depth = 0i32;
    let end = rest
        .char_indices()
        .find(|&(_, c)| {
            match c {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
            depth < 0 || (depth == 0 && c == ',')
        })
        .map_or(rest.len(), |(i, _)| i);
    Some(rest[..end].trim_end().to_owned())
}

/// Marks for what elaboration erases from a function in a proof: ghost parameters, top-level
/// ghost statements and the contracts over ghost values (R870).
fn ghost_marks(g: &Globals, f: &j::FuncDef, at: yan_diag::Span, cx: &mut Cx) {
    let mut push = |mark| {
        cx.marks.push(marks::Pending {
            span: at,
            kind: marks::Kind::Item,
            call: None,
            mark,
        })
    };
    let mut ghosts: HashSet<String> = g.fns[&f.name]
        .ghosts
        .iter()
        .map(|(_, n)| n.clone())
        .collect();
    for (k, p) in f.params.iter().enumerate() {
        if let j::Param::Value {
            conv: Some(j::Conv::Ghost),
            span,
            ..
        } = p
            && let Some(t) = param_text(cx.src, *span)
        {
            let t = if t.starts_with("ghost ") {
                t
            } else {
                format!("ghost {t}")
            };
            push(Mark::GhostParam(k, t));
        }
    }
    let Some(b) = &f.body else { return };
    for (k, s) in b.stmts.iter().enumerate() {
        if let j::StmtKind::Ghost { name, .. } = &s.kind
            && let Some(t) = source_text(cx.src, s.span)
        {
            ghosts.insert(name.clone());
            push(Mark::GhostStmt(k, t));
        }
    }
    let mut k = 0;
    for c in &b.contracts {
        let (word, e) = match c {
            j::Contract::Pre(e) => ("pre", e),
            j::Contract::Post(e) => ("post", e),
            j::Contract::Ex { .. } | j::Contract::Cost { .. } => continue,
            j::Contract::Decreases(_) => {
                k += 1;
                continue;
            }
        };
        let mut hit = false;
        lower::walk(e, &mut |x| {
            hit |= matches!(&x.kind, j::ExprKind::Name(n) if ghosts.contains(n))
        });
        if hit && let Some(t) = source_text(cx.src, e.span) {
            push(Mark::GhostContract(k, format!("{word} {t}")));
        }
        k += 1;
    }
}
