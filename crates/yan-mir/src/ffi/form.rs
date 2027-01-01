//! What a value looks like in memory that C reads and writes (12.7, RFC 0265): the C profile of a
//! type that no register holds.

use std::collections::HashMap;

use yan_core::ast as y;
use yan_core::facts::{Base, Body, Decl};

use super::{Scalar, crossing};
use crate::IntTy;

/// The form in C of a value of a type of the C profile.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Form {
    /// No bytes.
    Unit,
    Scalar(Scalar),
    /// A code point, as `uint32_t`.
    Char,
    /// The number of a variant below this many, as `uint32_t`: a sum without fields.
    Tag(u32),
    /// `{char *ptr; int64_t len; int64_t cap}`: UTF-8, with a NUL after it that `len` leaves out.
    Text,
    /// `{T *ptr; int64_t len; int64_t cap}`.
    List(Box<Form>),
    /// `{bool has; T value}`.
    Option(Box<Form>),
    /// A record's or a tuple's fields, in order.
    Struct(Vec<Form>),
    /// `{uint32_t tag; union { struct {..} ..; } of}`, with the fields of each variant.
    Sum(Vec<Vec<Form>>),
}

/// The bytes of a pointer, then a length, then a capacity.
pub const LEN: u32 = 8;
pub const CAP: u32 = 16;

fn aligned(at: u32, to: u32) -> u32 {
    at.next_multiple_of(to)
}

/// The offsets of `fs` laid out one after the other from `at`, and where the last one ends.
pub fn offsets(fs: &[Form], at: u32) -> (Vec<u32>, u32) {
    let mut end = at;
    let each = fs.iter().map(|f| {
        let (size, align) = f.layout();
        let at = aligned(end, align);
        end = at + size;
        at
    });
    (each.collect(), end)
}

impl Form {
    /// The size and the alignment that C gives it.
    pub fn layout(&self) -> (u32, u32) {
        let whole = |end: u32, align: u32| (aligned(end, align), align);
        let align = |fs: &[Form]| fs.iter().map(|f| f.layout().1).max().unwrap_or(1);
        match self {
            Form::Unit => (0, 1),
            Form::Scalar(Scalar::Int(t) | Scalar::Enum(t)) => {
                let n = t.storage_bytes() as u32;
                (n, n)
            }
            Form::Scalar(Scalar::Bool) => (1, 1),
            Form::Scalar(_) => (8, 8),
            Form::Char | Form::Tag(_) => (4, 4),
            Form::Text | Form::List(_) => (24, 8),
            Form::Option(f) => {
                let a = f.layout().1;
                whole(offsets(std::slice::from_ref(f), 1).1, a)
            }
            Form::Struct(fs) => whole(offsets(fs, 0).1, align(fs)),
            Form::Sum(vs) => {
                let a = vs.iter().map(|fs| align(fs)).max().unwrap_or(1).max(4);
                let at = self.union_at();
                let ends = vs.iter().map(|fs| offsets(fs, at).1);
                whole(ends.max().unwrap_or(at), a)
            }
        }
    }

    /// Where the union of a sum starts, after its tag.
    pub fn union_at(&self) -> u32 {
        let Form::Sum(vs) = self else { return 0 };
        let fields = vs.iter().flatten().map(|f| f.layout().1);
        aligned(4, fields.max().unwrap_or(1))
    }

    /// Whether it holds memory that someone must free.
    pub fn owns(&self) -> bool {
        match self {
            Form::Text | Form::List(_) => true,
            Form::Option(f) => f.owns(),
            Form::Struct(fs) => fs.iter().any(Form::owns),
            Form::Sum(vs) => vs.iter().flatten().any(Form::owns),
            _ => false,
        }
    }

    /// The bytes of a list of them are those of C's array, and any bytes are a value.
    pub fn is_plain(&self) -> bool {
        matches!(
            self,
            Form::Scalar(Scalar::Int(_) | Scalar::F64 | Scalar::Ptr)
        )
    }

    /// Whether it crosses in a register, as the C type that it is.
    pub fn in_register(&self) -> bool {
        matches!(self, Form::Scalar(_) | Form::Char | Form::Tag(_))
    }

    /// The form of `t`, or why it has none yet.
    pub fn of(decls: &HashMap<String, Decl>, t: &y::Type) -> Result<Form, String> {
        form(decls, t, &mut Vec::new())
    }
}

fn form(
    decls: &HashMap<String, Decl>,
    t: &y::Type,
    inside: &mut Vec<String>,
) -> Result<Form, String> {
    let no = || Err(format!("a `{}`", yan_core::type_text(t)));
    let n = match t {
        y::Type::Tuple(ts) => {
            let fs = ts.iter().map(|t| form(decls, t, inside));
            return Ok(Form::Struct(fs.collect::<Result<_, _>>()?));
        }
        y::Type::Union(ts) => {
            let vs = ts.iter().map(|t| Ok(vec![form(decls, t, inside)?]));
            return Ok(Form::Sum(vs.collect::<Result<_, String>>()?));
        }
        y::Type::Refined { .. } | y::Type::Dyn(_) | y::Type::Fn(_) => return no(),
        y::Type::Named(n) => n,
    };
    match crossing(decls, t) {
        Ok(Scalar::CStr | Scalar::View(_)) => return no(),
        Ok(s) => return Ok(Form::Scalar(s)),
        Err(_) => {}
    }
    let name = n.path.join(".");
    let mut arg = || match n.args.as_slice() {
        [y::TArg::Type(t)] => Ok(Box::new(form(decls, t, inside)?)),
        _ => no().map(Box::new),
    };
    match name.as_str() {
        "Unit" => return Ok(Form::Unit),
        "char" => return Ok(Form::Char),
        "Str" => return Ok(Form::Text),
        "List" => return Ok(Form::List(arg()?)),
        "Option" => return Ok(Form::Option(arg()?)),
        _ => {}
    }
    let Some(d) = decls.get(&name) else {
        return no();
    };
    // C has no struct that holds itself.
    if inside.contains(&name) {
        return no();
    }
    // Its fields lie elsewhere than C puts them in a plain struct.
    if let Some(r) = &d.repr
        && (r.packed.is_some() || r.align.is_some() || !matches!(r.base, Base::C { .. }))
    {
        return no();
    }
    inside.push(name);
    let f = match d.at(&n.args) {
        Body::Record(fs) => {
            let fs = fs.iter().map(|(_, t)| form(decls, t, inside));
            Form::Struct(fs.collect::<Result<_, _>>()?)
        }
        Body::Sum(vs) if vs.iter().all(|(_, fs)| fs.is_empty()) => Form::Tag(vs.len() as u32),
        Body::Sum(vs) => {
            let mut out = Vec::new();
            for (_, fs) in &vs {
                let fs = fs.iter().map(|(_, t)| form(decls, t, inside));
                out.push(fs.collect::<Result<_, _>>()?);
            }
            Form::Sum(out)
        }
        Body::Newtype(t) => form(decls, &t, inside)?,
        Body::Capability { .. } => return no(),
    };
    inside.pop();
    Ok(f)
}

/// What C passes for one parameter of an export.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Passed {
    /// In one register.
    Register(Form),
    /// A view: the address of its elements, then how many there are. `None` is a `StrView`.
    View(Option<Form>),
    /// The address of it. C gives up what it holds where `taken`.
    Address { of: Form, taken: bool },
    /// Nothing: a capability, which has a handler in native code where `served`. The `yan_world` must
    /// grant it under the name `cap`, which one that reaches nothing of the host's does not have.
    Granted { cap: Option<String>, served: bool },
}

/// The C function that calls an export.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Export {
    pub params: Vec<Passed>,
    pub ret: Form,
    /// The form of the error, when the function fails.
    pub fails: Option<Form>,
}

impl Export {
    /// What the function writes where C says: its result when no register holds it or the function
    /// can fail, then its error when that is more than its number.
    pub fn by_address(&self) -> impl Iterator<Item = &Form> {
        let ret = self.writes_ret().then_some(&self.ret);
        let err = self.fails.as_ref().filter(|_| self.writes_err());
        ret.into_iter().chain(err)
    }

    pub fn writes_ret(&self) -> bool {
        self.ret != Form::Unit && (self.fails.is_some() || !self.ret.in_register())
    }

    pub fn writes_err(&self) -> bool {
        (self.fails.as_ref()).is_some_and(|f| !matches!(f, Form::Tag(_)))
    }

    /// Whether C passes a `yan_world` first.
    pub fn takes_world(&self) -> bool {
        (self.params.iter()).any(|p| matches!(p, Passed::Granted { .. }))
    }

    /// The integer and the floating registers that C passes.
    pub fn registers(&self) -> (usize, usize) {
        let mut ints = self.by_address().count() + usize::from(self.takes_world());
        let mut floats = 0;
        for p in &self.params {
            match p {
                Passed::Register(Form::Scalar(Scalar::F64)) => floats += 1,
                Passed::View(_) => ints += 2,
                Passed::Granted { .. } => {}
                _ => ints += 1,
            }
        }
        (ints, floats)
    }
}

/// The integer of a status, a tag or a code point.
pub const U32: IntTy = IntTy {
    bits: 32,
    signed: false,
};
