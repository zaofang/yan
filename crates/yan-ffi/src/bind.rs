//! `yan bind` (12.7, RFC 0271): what another language writes to call the exports of a library.
//!
//! [`Library::of`] gives each type and each function that C sees a name and a form, and `c` writes them.

mod c;

use std::collections::{HashMap, HashSet};

use yan_core::ast as y;
use yan_core::facts::{Body, Decl};
use yan_mir::IntTy;
use yan_mir::ffi::Scalar;
use yan_mir::ffi::form::{Form, Passed};
use yan_mir::{exports, frees};

pub use c::header;

/// A type as C has it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Ty {
    Unit,
    Int(IntTy),
    Float,
    Bool,
    Char,
    /// The address of elements of this type, where that is a type of C.
    Ptr(Option<Box<Ty>>),
    Str,
    List(Box<Ty>),
    Option(Box<Ty>),
    Tuple(Vec<Ty>),
    /// A union of types.
    Either(Vec<Ty>),
    /// An index into [`Library::defs`].
    Def(usize),
}

/// A type of the program that has a name.
pub(crate) struct Def {
    pub name: String,
    pub body: Of,
    pub form: Form,
    pub doc: Option<String>,
}

pub(crate) enum Of {
    Record(Vec<(String, Ty)>),
    /// A sum without fields: an integer.
    Enum(IntTy, Vec<String>),
    Sum(Vec<(String, Vec<(String, Ty)>)>),
    Newtype(Ty),
}

/// How C passes an argument.
pub(crate) enum Pass {
    Value(Ty),
    /// The address of elements, then how many there are.
    View {
        of: Ty,
        written: bool,
    },
    /// The bytes of a text, then how many there are.
    Text,
    /// The address of the value, which C gives up where `taken`.
    Address {
        of: Ty,
        taken: bool,
    },
}

pub(crate) struct Function {
    pub symbol: String,
    pub doc: Option<String>,
    pub world: bool,
    pub params: Vec<(String, Pass)>,
    pub ret: Ty,
    pub fails: Option<Ty>,
    /// Whether the result, and the error, is written at an address that C passes. Else the C function returns it.
    pub writes: (bool, bool),
    /// The functions that free what it wrote: the name of each, and what it takes.
    pub frees: Vec<(String, Ty)>,
}

/// The exports of a library.
pub struct Library {
    /// What its types are named after.
    name: String,
    pub(crate) defs: Vec<Def>,
    pub(crate) functions: Vec<Function>,
}

/// What the sources say of a declaration, by its path in the program.
pub type Docs<'a> = &'a dyn Fn(&str) -> Option<String>;

struct Reader<'a> {
    decls: &'a HashMap<String, Decl>,
    docs: Docs<'a>,
    library: Library,
    /// The definition of each type, by its text in Yan Core.
    of: HashMap<String, usize>,
    taken: HashSet<String>,
}

impl Library {
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }

    /// The library `name` of the program `m`, which has a form in C for each export.
    pub fn of(name: &str, m: &y::Module, docs: Docs) -> Result<Library, String> {
        let decls = yan_core::facts::decls(&m.items);
        let mut r = Reader {
            decls: &decls,
            docs,
            library: Library {
                name: name.to_owned(),
                defs: Vec::new(),
                functions: Vec::new(),
            },
            of: HashMap::new(),
            taken: HashSet::new(),
        };
        for e in exports(m) {
            let x = e
                .sig
                .map_err(|what| format!("`{}`: {what}: not supported yet", e.symbol))?;
            let values = e.f.params.iter().filter_map(|p| match p {
                y::Param::Value { name, ty, .. } => Some((name, ty)),
                y::Param::Cap { .. } => None,
            });
            let passed = x
                .params
                .iter()
                .filter(|p| !matches!(p, Passed::Granted { .. }));
            let mut params = Vec::new();
            for (i, ((name, ty), p)) in values.zip(passed).enumerate() {
                let pass = match p {
                    Passed::Register(f) => Pass::Value(r.ty(ty, f)),
                    Passed::View(None) => Pass::Text,
                    Passed::View(Some(f)) => {
                        let (of, written) = element(ty);
                        Pass::View {
                            of: r.ty(of, f),
                            written,
                        }
                    }
                    Passed::Address { of, taken } => Pass::Address {
                        of: r.ty(ty, of),
                        taken: *taken,
                    },
                    Passed::Granted { .. } => unreachable!("left out above"),
                };
                let name = if name == "_" {
                    format!("arg{}", i + 1)
                } else {
                    name.clone()
                };
                params.push((name, pass));
            }
            let ret = r.ty(&e.f.ret, &x.ret);
            let fails = match (&e.f.fail, &x.fails) {
                (Some(t), Some(f)) => Some(r.ty(t, f)),
                _ => None,
            };
            let each = frees(e.symbol, &x).into_iter().map(|(n, f)| {
                let of = if f == x.ret && !n.ends_with("_err") {
                    &ret
                } else {
                    fails.as_ref().unwrap_or(&ret)
                };
                (n, of.clone())
            });
            let frees = each.collect();
            r.library.functions.push(Function {
                symbol: e.symbol.to_owned(),
                doc: docs(&e.f.path.join(".")),
                world: x.takes_world(),
                params,
                writes: (x.writes_ret(), x.writes_err()),
                ret,
                fails,
                frees,
            });
        }
        Ok(r.library)
    }
}

/// The element of the view `t`, and whether the function writes it.
fn element(t: &y::Type) -> (&y::Type, bool) {
    match t {
        y::Type::Named(n) => match n.args.as_slice() {
            [y::TArg::Type(e)] => (e, n.path[0] == "MutView"),
            _ => (t, false),
        },
        _ => (t, false),
    }
}

impl Reader<'_> {
    /// `t`, whose form is `f`.
    fn ty(&mut self, t: &y::Type, f: &Form) -> Ty {
        let arg = || match t {
            y::Type::Named(n) => match n.args.as_slice() {
                [y::TArg::Type(a)] => a,
                _ => t,
            },
            _ => t,
        };
        if let y::Type::Named(n) = t
            && let Some(d) = self.decls.get(&n.path.join("."))
        {
            return self.def(t, &n.path, d.at(&n.args), f);
        }
        match f {
            Form::Unit => Ty::Unit,
            Form::Scalar(Scalar::Int(i) | Scalar::Enum(i)) => Ty::Int(*i),
            Form::Scalar(Scalar::Bool) => Ty::Bool,
            Form::Scalar(Scalar::F64) => Ty::Float,
            Form::Scalar(_) => Ty::Ptr(self.pointee(t)),
            Form::Char => Ty::Char,
            Form::Tag(_) => Ty::Int(yan_mir::ffi::form::U32),
            Form::Text => Ty::Str,
            Form::List(e) => Ty::List(Box::new(self.ty(arg(), e))),
            Form::Option(e) => Ty::Option(Box::new(self.ty(arg(), e))),
            Form::Struct(fs) => match t {
                y::Type::Tuple(ts) => {
                    Ty::Tuple(ts.iter().zip(fs).map(|(t, f)| self.ty(t, f)).collect())
                }
                _ => Ty::Unit,
            },
            Form::Sum(vs) => match t {
                y::Type::Union(ts) => {
                    Ty::Either(ts.iter().zip(vs).map(|(t, f)| self.ty(t, &f[0])).collect())
                }
                _ => Ty::Unit,
            },
        }
    }

    /// What a pointer of type `t` points to, where that is a number.
    fn pointee(&mut self, t: &y::Type) -> Option<Box<Ty>> {
        let mut t = t;
        loop {
            let y::Type::Named(n) = t else { return None };
            let [y::TArg::Type(a)] = n.args.as_slice() else {
                return None;
            };
            if n.path == ["Ptr"] {
                let f = Form::of(self.decls, a).ok()?;
                let number = matches!(f, Form::Scalar(Scalar::Int(_) | Scalar::F64 | Scalar::Bool));
                return number.then(|| Box::new(self.ty(a, &f)));
            }
            t = a;
        }
    }

    fn def(&mut self, t: &y::Type, path: &[String], body: Body, f: &Form) -> Ty {
        let key = yan_core::type_text(t);
        if let Some(i) = self.of.get(&key) {
            return Ty::Def(*i);
        }
        let mut fields = |fs: Vec<(String, y::Type)>, forms: &[Form]| -> Vec<(String, Ty)> {
            fs.into_iter()
                .zip(forms)
                .map(|((n, t), f)| (n, self.ty(&t, f)))
                .collect()
        };
        let body = match (body, f) {
            (Body::Record(fs), Form::Struct(forms)) => Of::Record(fields(fs, forms)),
            (Body::Sum(vs), Form::Sum(forms)) => Of::Sum(
                vs.into_iter()
                    .zip(forms)
                    .map(|((n, fs), f)| (n, fields(fs, f)))
                    .collect(),
            ),
            (Body::Sum(vs), Form::Scalar(Scalar::Enum(i))) => {
                Of::Enum(*i, vs.into_iter().map(|v| v.0).collect())
            }
            (Body::Sum(vs), _) => Of::Enum(
                yan_mir::ffi::form::U32,
                vs.into_iter().map(|v| v.0).collect(),
            ),
            (Body::Newtype(t), _) => Of::Newtype(self.ty(&t, f)),
            _ => return Ty::Unit,
        };
        // A type of another module has the module in its name, and every one that of the library: C has one space of
        // names for all of a program.
        let mut name = format!("{}_{}", self.library.name, word(&path.join(".")));
        if let y::Type::Named(n) = t {
            for a in &n.args {
                if let y::TArg::Type(a) = a {
                    name += "_";
                    name += &word(&yan_core::type_text(a));
                }
            }
        }
        while !self.taken.insert(name.clone()) {
            name.push('_');
        }
        let i = self.library.defs.len();
        self.library.defs.push(Def {
            doc: (self.docs)(&path.join(".")),
            name,
            body,
            form: f.clone(),
        });
        self.of.insert(key, i);
        Ty::Def(i)
    }
}

/// `text` as a part of a name.
fn word(text: &str) -> String {
    let parts = text
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|p| !p.is_empty());
    parts.collect::<Vec<_>>().join("_")
}
