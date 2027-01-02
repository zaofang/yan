//! Extern functions (12.1) that both backends can call: integer, `f64`, `Ptr[T]`, `CStr`,
//! `View[T]` and `MutView[T]` parameters, integer, `f64` and `Ptr[T]` results, bound to the
//! symbol of the declaring block's library.
//!
//! A view crosses as one C argument, its data pointer; its length crosses only through a count
//! parameter bound to it with `= len(v, ...)`, which the call never passes (12.5, #2191 D1). The
//! binding is read here once, into the [`views::Plan`] both backends follow.

use std::collections::HashMap;

use yan_core::ast as y;
use yan_core::facts::{self, Base, Body, Decl};
use yan_core::target::Target;
use yan_rt::ffi::views;
use yan_rt::ffi::{CALLBACK_INTS, FLOATS, INTS};

use self::form::{Export, Form, Passed};
use crate::IntTy;

pub mod abi;
pub mod form;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Scalar {
    Int(IntTy),
    F64,
    /// `Ptr[T]` (12.3): the address crosses; a returned pointer has no provenance (6.6).
    Ptr,
    /// `Option[Ptr[T]]` (12.4): as `Ptr`, with `None` as NULL.
    NullablePtr,
    /// C's `_Bool`.
    Bool,
    /// A C enum, as its integer (12.3); its variants are in [`ExternFn::enums`].
    Enum(IntTy),
    /// `CStr` (12.3), a parameter only: a NUL-terminated copy of the text lives for the call.
    CStr,
    /// `View[T]` (false) or `MutView[T]` (true), a parameter only: the address of a C array of
    /// the elements crosses (12.5); its element is in [`ExternFn::plan`].
    View(bool),
    /// A C integer bound to views' common length (`= len(v, ...)`): filled, never passed.
    Count(IntTy),
    /// `scoped fn` or `escaping fn`, a parameter only (12.5, 12.7): a C function and its context,
    /// then for `escaping` the function that drops the context. Its signature is in
    /// [`ExternFn::callbacks`].
    Callback {
        escaping: bool,
    },
    /// A `@layout(c)` record by value (12.5): [`ExternFn::by_value`] has its C layout and says
    /// where it goes.
    Record,
}

/// What a C function that calls back into Yan passes and gets. The context comes last.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Callback {
    pub params: Vec<Scalar>,
    pub ret: Option<Scalar>,
}

impl Scalar {
    /// The integer it crosses as.
    pub fn int(self) -> Option<IntTy> {
        match self {
            Scalar::Int(t) | Scalar::Enum(t) => Some(t),
            _ => None,
        }
    }

    /// Passed in an integer register.
    pub fn is_int_class(self) -> bool {
        self.int_slots() > 0
    }

    /// The integer registers it takes.
    pub fn int_slots(self) -> usize {
        match self {
            Scalar::F64 | Scalar::Record => 0,
            Scalar::Callback { escaping } => 2 + usize::from(escaping),
            _ => 1,
        }
    }
}

/// When an `@errno` or `@last_error` call failed (RFC 0135 D1, D2).
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Fails {
    /// `@errno(v)`: the result is `v`.
    When(i64),
    /// `@errno(null)`: the result is NULL.
    Null,
    /// `@errno`: the slot, cleared before the call, is set after it.
    Set,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Check {
    pub fails: Fails,
    /// `GetLastError`, not `errno`.
    pub last_error: bool,
}

/// How a call crosses that passes or returns a record by value, or C's variable arguments, or more
/// arguments than there are registers.
#[derive(Clone, Debug)]
pub struct ByValue {
    pub places: abi::Places,
    /// The C layouts of the [`Scalar::Record`] parameters, in order, and of such a result.
    pub params: Vec<views::Elem>,
    pub ret: Option<(views::Elem, Nest)>,
}

/// The names of a record and of its fields, with those of each field that is a record itself.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Nest {
    pub name: String,
    pub fields: Vec<(String, Option<Nest>)>,
}

impl Nest {
    fn of(decls: &HashMap<String, Decl>, t: &y::Type) -> Option<Nest> {
        let y::Type::Named(n) = t else { return None };
        let name = n.path.join(".");
        let Body::Record(fields) = decls.get(&name)?.at(&n.args) else {
            return None;
        };
        let fields = fields.iter().map(|(f, t)| (f.clone(), Nest::of(decls, t)));
        Some(Nest {
            name,
            fields: fields.collect(),
        })
    }
}

#[derive(Clone, Debug)]
pub struct ExternFn {
    pub capability: Option<y::Named>,
    pub link: String,
    /// The C symbol: the declared name, without the module path that a package link qualifies a
    /// copied declaration with (`ffi.c.abs` binds `abs`).
    pub symbol: String,
    /// The C parameters in order; a call passes an argument for each but a [`Scalar::Count`].
    pub params: Vec<Scalar>,
    /// The variants of each C enum among `params`, then of such a result, in C's order.
    pub enums: Vec<Vec<String>>,
    /// The signatures of the callbacks among `params`, in order.
    pub callbacks: Vec<Callback>,
    /// `None` for a function with no result.
    pub ret: Option<Scalar>,
    /// The error slot the call reads; such a call fails with `SysError`.
    pub check: Option<Check>,
    /// The views and counts by integer slot, when a view crosses (12.5).
    pub plan: Option<views::Plan>,
    /// Set where `yan_rt::ffi::call` has no form for the call.
    pub by_value: Option<ByValue>,
    /// C takes further arguments after `params` (12.3): [`ExternFn::further`].
    pub variadic: bool,
    /// The extern function that frees an `Owned` result (12.5).
    pub free: Option<String>,
    /// The item is a static: a call loads it (12.1).
    pub is_static: bool,
}

impl ExternFn {
    /// The result type code of `yan_rt::ffi::call`; 0 for no result or a full-width one.
    pub fn kind(&self) -> u8 {
        match self.ret {
            Some(Scalar::Int(t) | Scalar::Enum(t)) => yan_rt::ffi::int_kind(t.bits, t.signed),
            Some(Scalar::Bool) => yan_rt::ffi::int_kind(8, false),
            _ => 0,
        }
    }

    /// The `check` bits of `yan_rt::ffi::call`.
    pub fn check_bits(&self) -> i64 {
        use yan_rt::ffi::{CLEAR, LAST_ERROR, READ, SAVE};
        let read = if self.is_static { READ } else { 0 };
        self.check.map_or(read, |c| {
            SAVE | if c.fails == Fails::Set { CLEAR } else { 0 }
                | if c.last_error { LAST_ERROR } else { 0 }
        })
    }

    /// The integer-register slots that hold a `CStr` argument.
    pub fn cstr_mask(&self) -> u32 {
        let slots = self.int_slots().into_iter();
        let cstrs = slots.filter(|(_, p)| *p == Scalar::CStr);
        cstrs.fold(0, |m, (i, _)| m | 1 << i)
    }

    /// The integer-register slots that hold a callback's code: its function and, when it
    /// escapes, the function that drops its context.
    pub fn code_mask(&self) -> u32 {
        self.int_slots().into_iter().fold(0, |m, (i, p)| match p {
            Scalar::Callback { escaping: false } => m | 1 << i,
            Scalar::Callback { escaping: true } => m | 0b101 << i,
            _ => m,
        })
    }

    /// The stack words that hold a `CStr` argument.
    pub fn stack_cstrs(&self) -> u32 {
        let args = self.by_value.iter().flat_map(|b| &b.places.args);
        args.zip(&self.params).fold(0, |m, (a, p)| match (a, p) {
            (abi::Arg::At(abi::Loc::Stack(i)), Scalar::CStr) => m | 1 << i,
            _ => m,
        })
    }

    /// This function as one call of it passes `args` after its parameters.
    pub fn further(&self, args: &[Scalar]) -> Result<ExternFn, String> {
        let mut f = self.clone();
        if let Some(by) = f.by_value.as_mut().filter(|_| self.variadic) {
            f.params.extend(args);
            let back = by.ret.as_ref().map(|(e, _)| e);
            by.places = places(&f.params, self.params.len(), &by.params, back, f.ret)?;
        }
        Ok(f)
    }

    /// The arguments a call passes: every parameter but a bound count.
    pub fn args(&self) -> usize {
        let counts = self.params.iter().filter(|p| matches!(p, Scalar::Count(_)));
        self.params.len() - counts.count()
    }

    /// The word of the block of `yan_rt::ffi::record` that each parameter starts at: an integer
    /// register, a floating one, or the stack. A [`Scalar::Record`] has none.
    pub fn words(&self) -> Vec<usize> {
        let floats = std::cell::Cell::new(0);
        let ints = int_slots(&self.params, None);
        let word = |(k, int): (usize, Option<usize>)| match self.by_value.as_ref() {
            Some(b) => match &b.places.args[k] {
                abi::Arg::At(l) => l.word(),
                _ => 0,
            },
            None => int.unwrap_or_else(|| abi::Loc::Float(floats.replace(floats.get() + 1)).word()),
        };
        ints.into_iter().enumerate().map(word).collect()
    }

    /// The parameters passed in integer registers, each with its first one.
    pub fn int_slots(&self) -> Vec<(usize, Scalar)> {
        let slots = int_slots(&self.params, self.by_value.as_ref().map(|b| &b.places));
        let slots = slots.into_iter().zip(&self.params);
        slots.filter_map(|(at, p)| Some((at?, *p))).collect()
    }
}

/// The first integer register of each parameter that has one.
fn int_slots(params: &[Scalar], places: Option<&abi::Places>) -> Vec<Option<usize>> {
    let mut next = 0;
    let slot = |(k, p): (usize, &Scalar)| {
        let at = next;
        next += p.int_slots();
        match places.map(|p| &p.args[k]) {
            _ if !p.is_int_class() => None,
            None => Some(at),
            Some(abi::Arg::At(abi::Loc::Int(at))) => Some(*at),
            Some(_) => None,
        }
    };
    params.iter().enumerate().map(slot).collect()
}

fn int(name: &str) -> Option<IntTy> {
    let (bits, signed) = match name {
        "i8" => (8, true),
        "i16" => (16, true),
        "i32" => (32, true),
        "i64" | "int" => (64, true),
        "u8" => (8, false),
        "u16" => (16, false),
        "u32" => (32, false),
        "u64" => (64, false),
        _ => return None,
    };
    Some(IntTy { bits, signed })
}

fn scalar(t: &y::Type) -> Result<Scalar, String> {
    if let y::Type::Named(n) = t
        && let [name] = n.path.as_slice()
    {
        match (name.as_str(), n.args.as_slice()) {
            ("Ptr", [_]) => return Ok(Scalar::Ptr),
            ("CStr", []) => return Ok(Scalar::CStr),
            ("View", [_]) => return Ok(Scalar::View(false)),
            ("MutView", [_]) => return Ok(Scalar::View(true)),
            ("Option", [y::TArg::Type(p)]) if scalar(p) == Ok(Scalar::Ptr) => {
                return Ok(Scalar::NullablePtr);
            }
            ("bool", []) => return Ok(Scalar::Bool),
            _ if !n.args.is_empty() => {
                return Err(format!("extern type `{}`", yan_core::type_text(t)));
            }
            _ => {}
        }
        if let Some(t) = int(name) {
            return Ok(Scalar::Int(t));
        }
        if matches!(name.as_str(), "f64" | "float") {
            return Ok(Scalar::F64);
        }
    }
    Err(format!("extern type `{}`", yan_core::type_text(t)))
}

/// The callable externs of `m` by name, or why one cannot be called yet on either backend.
pub fn collect(m: &y::Module) -> HashMap<String, Result<ExternFn, String>> {
    let decls = facts::decls(&m.items);
    let mut out = HashMap::new();
    for it in &m.items {
        let y::ItemKind::Extern(x) = &it.kind else {
            continue;
        };
        for xi in &x.items {
            let (attrs, name, params, variadic, uses_none, ret) = match xi {
                y::XItem::Fn {
                    attrs,
                    name,
                    params,
                    variadic,
                    uses_none,
                    ret,
                    ..
                } => (&attrs[..], name, &params[..], variadic, uses_none, ret),
                y::XItem::Static { name, ty, .. } => {
                    out.insert(name.clone(), static_read(&decls, x, name, ty));
                    continue;
                }
                y::XItem::Type { .. } => continue,
            };
            let symbol = name.rsplit('.').next().unwrap_or(name);
            let free = facts::owned_type(ret).map(|(_, free)| free);
            let f = signature(&decls, x, symbol, params, *variadic, ret).and_then(|mut f| {
                f.free = free;
                f.capability = facts::foreign_capability(&x.lib, *uses_none);
                f.check = check(attrs)?;
                Ok(f)
            });
            out.insert(name.clone(), f);
        }
    }
    out
}

/// The call that reads the extern static `name` of type `ty` (12.1): no argument, and what the
/// static holds as the result.
fn static_read(
    decls: &HashMap<String, Decl>,
    x: &y::Extern,
    name: &str,
    ty: &y::Type,
) -> Result<ExternFn, String> {
    let symbol = name.rsplit('.').next().unwrap_or(name);
    let f = signature(decls, x, symbol, &[], false, ty)?;
    if f.by_value.is_some() {
        let t = yan_core::type_text(ty);
        return Err(format!(
            "an extern static of type `{t}` (give a C shim that returns it instead)"
        ));
    }
    Ok(ExternFn {
        capability: facts::foreign_capability(&x.lib, false),
        is_static: true,
        ..f
    })
}

/// The `@errno` or `@last_error` marker among `attrs`, which elaboration checked (D6).
fn check(attrs: &[y::Attr]) -> Result<Option<Check>, String> {
    let Some(a) = attrs
        .iter()
        .find(|a| a.name == "errno" || a.name == "last_error")
    else {
        return Ok(None);
    };
    let fails = match a.args.as_deref() {
        None | Some([]) => Fails::Set,
        Some([y::AttrArg { name: None, value }]) => match value {
            y::ConstVal::Lit(y::Literal::Int(v)) => Fails::When(
                crate::lower::parse_int(v)?
                    .try_into()
                    .map_err(|_| format!("`@{}({v})`", a.name))?,
            ),
            y::ConstVal::Path { path, fields: None } if path == &["null"] => Fails::Null,
            _ => return Err(format!("a malformed `@{}`", a.name)),
        },
        Some(_) => return Err(format!("a malformed `@{}`", a.name)),
    };
    Ok(Some(Check {
        fails,
        last_error: a.name == "last_error",
    }))
}

/// The C scalar that a parameter or result of type `t` crosses as, or its layout when it is a
/// record that crosses by value.
fn by_value(
    decls: &HashMap<String, Decl>,
    t: &y::Type,
    records: &mut Vec<views::Elem>,
) -> Result<Scalar, String> {
    if let y::Type::Named(n) = t
        && decls.contains_key(&n.path.join("."))
        && c_enum(decls, t).is_none()
        && let Ok(e) = elem(decls, t)
        && !e.fields.is_empty()
    {
        records.push(e);
        return Ok(Scalar::Record);
    }
    crossing(decls, t)
}

/// The integer and the variants of the C enum `t`.
fn c_enum(decls: &HashMap<String, Decl>, t: &y::Type) -> Option<(IntTy, Vec<String>)> {
    let y::Type::Named(n) = t else { return None };
    let d = decls.get(&n.path.join("."))?;
    let (int, Body::Sum(vs)) = (d.c_enum()?, &d.body) else {
        return None;
    };
    let named = vs.iter().map(|(n, _)| n).filter(|n| *n != facts::UNNAMED);
    let int = IntTy {
        bits: int.bits as u8,
        signed: int.signed,
    };
    Some((int, named.cloned().collect()))
}

/// The C scalar that `t` crosses as. A record or a sum with fields is refused with the way around
/// it.
fn crossing(decls: &HashMap<String, Decl>, t: &y::Type) -> Result<Scalar, String> {
    if let Some((int, _)) = c_enum(decls, t) {
        return Ok(Scalar::Enum(int));
    }
    if let y::Type::Named(n) = t
        && decls.contains_key(&n.path.join("."))
    {
        let t = yan_core::type_text(t);
        return Err(format!(
            "an extern call with `{t}` by value (give a C shim a `Ptr[{t}]` instead)"
        ));
    }
    scalar(t)
}

/// The C signature of a callback of type `f`. C passes and gets what fits a register.
fn callback(decls: &HashMap<String, Decl>, f: &y::FnType) -> Result<Callback, String> {
    let one = |t: &y::Type| match crossing(decls, t)? {
        Scalar::CStr | Scalar::View(_) => Err(format!(
            "an extern callback with a `{}` (take a `Ptr` instead)",
            yan_core::type_text(t)
        )),
        s => Ok(s),
    };
    let params = f.params.iter().map(|(_, t)| one(t));
    let params = params.collect::<Result<Vec<_>, _>>()?;
    let ints = params.iter().filter(|p| p.is_int_class()).count();
    if ints > CALLBACK_INTS || params.len() - ints > FLOATS {
        return Err("an extern callback with this many parameters".into());
    }
    let ret = match &*f.ret {
        y::Type::Named(n) if n.path == ["Unit"] => None,
        t => Some(one(t)?),
    };
    Ok(Callback { params, ret })
}

/// The C function of `f`, which C calls by name (12.7).
pub(crate) fn exported(decls: &HashMap<String, Decl>, f: &y::FnDef) -> Result<Export, String> {
    let of = |what: &str| Err(format!("an exported function that {what}"));
    let form =
        |t: &y::Type| Form::of(decls, t).map_err(|what| format!("{what} in an exported function"));
    let mut params = Vec::new();
    for p in &f.params {
        let (conv, ty) = match p {
            y::Param::Value { conv, ty, .. } if *conv != y::Conv::Inout => (*conv, ty),
            y::Param::Value { .. } => return of("changes an argument in place"),
            y::Param::Cap { ty, .. } => {
                let name = ty.path.join(".");
                let served = crate::lower::built_in_handler(&name).is_some();
                // These reach nothing of the host's: two have no operation (7.3), and memory is the
                // library's own.
                let free = matches!(name.as_str(), "Nondet" | "Shield" | "Allocator");
                let cap = (!free).then(|| yan_core::facts::capability_binding(&name));
                params.push(Passed::Granted { cap, served });
                continue;
            }
        };
        let taken = conv == y::Conv::Sink;
        params.push(match viewed(ty) {
            Some(None) => Passed::View(None),
            Some(Some((e, mutable))) => match form(e)? {
                e if mutable && !e.is_plain() => {
                    return of("changes elements that C keeps in another form");
                }
                e => Passed::View(Some(e)),
            },
            None => match form(ty)? {
                f if f.in_register() => Passed::Register(f),
                of => Passed::Address { of, taken },
            },
        });
    }
    let x = Export {
        params,
        ret: form(&f.ret)?,
        fails: f.fail.as_ref().map(form).transpose()?,
    };
    // macOS packs the arguments that the registers do not hold.
    let (ints, floats) = x.registers();
    if ints > INTS || floats > FLOATS {
        return of("has more parameters than registers hold");
    }
    Ok(x)
}

/// The element of the view `t` and whether it is written; `None` in it for a `StrView`.
fn viewed(t: &y::Type) -> Option<Option<(&y::Type, bool)>> {
    let y::Type::Named(n) = t else { return None };
    let [name] = n.path.as_slice() else {
        return None;
    };
    match (name.as_str(), n.args.as_slice()) {
        ("StrView", []) => Some(None),
        ("View", [y::TArg::Type(e)]) => Some(Some((e, false))),
        ("MutView", [y::TArg::Type(e)]) => Some(Some((e, true))),
        _ => None,
    }
}

fn signature(
    decls: &HashMap<String, Decl>,
    x: &y::Extern,
    symbol: &str,
    params: &[y::XParam],
    variadic: bool,
    ret: &y::Type,
) -> Result<ExternFn, String> {
    let mut records = Vec::new();
    let ps = params
        .iter()
        .map(|p| match p {
            y::XParam::Value { ty, .. } => by_value(decls, ty, &mut records),
            y::XParam::Count { ty, .. } => match scalar(ty)? {
                Scalar::Int(t) => Ok(Scalar::Count(t)),
                _ => Err(format!("a count of type `{}`", yan_core::type_text(ty))),
            },
            y::XParam::Callback { escaping, .. } => Ok(Scalar::Callback {
                escaping: *escaping,
            }),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let callbacks = params.iter().filter_map(|p| match p {
        y::XParam::Callback { ty, .. } => Some(callback(decls, ty)),
        _ => None,
    });
    let callbacks = callbacks.collect::<Result<Vec<_>, _>>()?;
    let mut back = Vec::new();
    let ret_type = ret;
    let ret = match ret {
        y::Type::Named(n) if n.path == ["Unit"] => None,
        // An `Owned` is a result only: C makes one, and gets it back as the `Ptr` of `into_raw`.
        t if let Some((owned, _)) = facts::owned_type(t) => Some(match owned == t {
            true => Scalar::Ptr,
            false => Scalar::NullablePtr,
        }),
        t => match by_value(decls, t, &mut back)? {
            Scalar::CStr => return Err("a `CStr` result".into()),
            Scalar::View(_) => return Err("a view result".into()),
            s => Some(s),
        },
    };
    let back = back.pop();
    let many = ps.iter().map(|p| p.int_slots()).sum::<usize>() > INTS
        || ps.iter().filter(|p| matches!(p, Scalar::F64)).count() > FLOATS;
    // The plain call fills the registers of a convention that has one file for each kind.
    let by_place = abi::Abi::current() == Some(abi::Abi::Win64) && ps.contains(&Scalar::F64);
    let by_value = match variadic || many || by_place || !records.is_empty() || back.is_some() {
        false => None,
        true => Some(ByValue {
            places: places(&ps, ps.len(), &records, back.as_ref(), ret)?,
            params: records,
            ret: back.zip(Nest::of(decls, ret_type)),
        }),
    };
    let values = params.iter().filter_map(|p| match p {
        y::XParam::Value { ty, .. } => Some(ty),
        _ => None,
    });
    let enums = values.chain([ret_type]).filter_map(|t| c_enum(decls, t));
    let enums = enums.map(|(_, vs)| vs).collect();
    let slots = int_slots(&ps, by_value.as_ref().map(|b| &b.places));
    let plan = plan(decls, params, &ps, &slots)?;
    Ok(ExternFn {
        capability: None,
        link: x.link.clone().unwrap_or_else(|| x.lib.clone()),
        symbol: symbol.to_owned(),
        params: ps,
        enums,
        callbacks,
        ret,
        check: None,
        plan,
        by_value,
        variadic,
        free: None,
        is_static: false,
    })
}

/// Where the arguments `ps` of a call go, the first `declared` of which are C's parameters, with
/// `records` among them, and its result.
fn places(
    ps: &[Scalar],
    declared: usize,
    records: &[views::Elem],
    back: Option<&views::Elem>,
    ret: Option<Scalar>,
) -> Result<abi::Places, String> {
    let to = abi::Abi::current().ok_or("this extern call on this target")?;
    let mut records = records.iter();
    let one = |p: &Scalar| match p {
        Scalar::Record => abi::Param::Record(records.next().expect("one for each")),
        Scalar::F64 => abi::Param::Float,
        p => abi::Param::Int(p.int_slots()),
    };
    let params: Vec<_> = ps.iter().map(one).collect();
    let places = abi::places(to, &params, declared, back, ret == Some(Scalar::F64))?;
    // yan-rt or the plan of the views finds these by their register.
    for (p, a) in ps.iter().zip(&places.args) {
        if matches!(
            p,
            Scalar::View(_) | Scalar::Count(_) | Scalar::Callback { .. }
        ) && !matches!(a, abi::Arg::At(abi::Loc::Int(i)) if i + p.int_slots() <= to.int_regs())
        {
            return Err("an extern call with this many arguments".into());
        }
    }
    Ok(places)
}

/// The views and bound counts of an extern, by integer slot; `None` when nothing is a view.
/// `slots` holds that of each parameter, if it has one.
fn plan(
    decls: &HashMap<String, Decl>,
    params: &[y::XParam],
    ps: &[Scalar],
    slots: &[Option<usize>],
) -> Result<Option<views::Plan>, String> {
    let mut slot = HashMap::new();
    for (p, at) in params.iter().zip(slots) {
        if let Some(at) = at {
            let name = match p {
                y::XParam::Value { name, .. }
                | y::XParam::Count { name, .. }
                | y::XParam::Callback { name, .. } => name,
            };
            slot.insert(name.as_str(), *at);
        }
    }
    let mut out = views::Plan::default();
    for (p, s) in params.iter().zip(ps) {
        match (p, s) {
            (y::XParam::Value { name, ty }, Scalar::View(mutable)) => {
                let y::Type::Named(n) = ty else {
                    unreachable!("a view is a named type")
                };
                let [y::TArg::Type(t)] = n.args.as_slice() else {
                    return Err(format!("extern type `{}`", yan_core::type_text(ty)));
                };
                out.slots.push((
                    slot[name.as_str()],
                    views::Slot::View {
                        elem: elem(decls, t)?,
                        mutable: *mutable,
                    },
                ));
            }
            (
                y::XParam::Count {
                    name, views: vs, ..
                },
                Scalar::Count(t),
            ) => {
                let mut bound = Vec::new();
                for v in vs {
                    let is_view = params.iter().zip(ps).any(|(q, s)| {
                        matches!((q, s), (y::XParam::Value { name, .. }, Scalar::View(_)) if name == v)
                    });
                    if !is_view {
                        return Err(format!("`{name}` bound to `{v}`, which is not a view"));
                    }
                    bound.push(slot[v.as_str()]);
                }
                out.slots.push((
                    slot[name.as_str()],
                    views::Slot::Count {
                        kind: yan_rt::ffi::int_kind(t.bits, t.signed),
                        views: bound,
                    },
                ));
            }
            _ => {}
        }
    }
    Ok(out
        .slots
        .iter()
        .any(|(_, s)| matches!(s, views::Slot::View { .. }))
        .then_some(out))
}

/// The element of a view as C lays it out (12.5): a C integer, `f64`, `Ptr[T]`, or a
/// `@layout(c)` record of those, at the offsets `crate::layout::fixed` gives.
fn elem(decls: &HashMap<String, Decl>, t: &y::Type) -> Result<views::Elem, String> {
    let mut fields = Vec::new();
    let (words, size, align) = flat(decls, t, 0, 0, &mut Vec::new(), &mut fields)?;
    if align > 8 {
        return Err(format!(
            "a view of `{}`, aligned to {align} bytes",
            yan_core::type_text(t)
        ));
    }
    Ok(views::Elem {
        words,
        size,
        fields,
    })
}

/// Appends the C scalars of `t`, at Yan word `word` and C byte `offset`, to `out`; returns its
/// Yan words, C size and C alignment.
fn flat(
    decls: &HashMap<String, Decl>,
    t: &y::Type,
    word: usize,
    offset: usize,
    path: &mut Vec<String>,
    out: &mut Vec<views::Field>,
) -> Result<(usize, usize, usize), String> {
    let no = || format!("extern view element `{}`", yan_core::type_text(t));
    if let Some((t, variants)) = c_enum(decls, t) {
        let bytes = t.storage_bytes() as u8;
        let c = views::CScalar::Int {
            bytes,
            signed: t.signed,
        };
        // Its tag is the word before its integer.
        out.push(views::Field {
            word: word + 1,
            offset,
            c,
            path: path.clone(),
            variants,
        });
        return Ok((2, bytes.into(), bytes.into()));
    }
    if let y::Type::Named(n) = t
        && let Some(d) = decls.get(&n.path.join("."))
    {
        let Body::Record(fs) = d.at(&n.args) else {
            return Err(no());
        };
        if !d
            .repr
            .as_ref()
            .is_some_and(|r| matches!(r.base, Base::C { .. }))
        {
            return Err(no());
        }
        let lookup = |name: &str| decls.get(name).cloned();
        let lay = crate::layout::fixed(&lookup, Target::current(), t).map_err(|_| no())?;
        let mut words = 0;
        for ((f, ft), off) in fs.iter().zip(&lay.offsets) {
            path.push(f.clone());
            let (w, ..) = flat(decls, ft, word + words, offset + *off as usize, path, out)?;
            path.pop();
            words += w;
        }
        return Ok((words, lay.size as usize, lay.align as usize));
    }
    let (c, words, bytes) = match scalar(t).map_err(|_| no())? {
        Scalar::Int(i) => {
            let bytes = i.storage_bytes() as u8;
            let c = views::CScalar::Int {
                bytes,
                signed: i.signed,
            };
            (c, 1, usize::from(bytes))
        }
        Scalar::F64 => (views::CScalar::F64, 1, 8),
        Scalar::Ptr => (views::CScalar::Ptr, 1, 8),
        Scalar::Bool => (views::CScalar::Bool, 1, 1),
        _ => return Err(no()),
    };
    out.push(views::Field {
        word,
        offset,
        c,
        path: path.clone(),
        variants: Vec::new(),
    });
    Ok((words, bytes, bytes))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_copied_declaration_binds_its_declared_symbol() {
        let src = "module m\n\nunsafe extern \"C\" lib libc link \"c\" {\n    unsafe fn abs(x: i32) -> i32\n}\n";
        let (m, d) = yan_core::parse("m.yir", src);
        let mut m = m.unwrap_or_else(|| panic!("{d:?}"));
        let own = collect(&m);
        let abs = own["abs"].as_ref().expect("callable");
        assert_eq!((abs.symbol.as_str(), abs.link.as_str()), ("abs", "c"));
        // The package linker names a copy from module `ffi.c` by its qualified name.
        let y::ItemKind::Extern(x) = &mut m.items[0].kind else {
            panic!("an extern block");
        };
        let y::XItem::Fn { name, .. } = &mut x.items[0] else {
            panic!("an extern function");
        };
        *name = "ffi.c.abs".into();
        let copied = collect(&m);
        let abs = copied["ffi.c.abs"].as_ref().expect("callable");
        assert_eq!((abs.symbol.as_str(), abs.link.as_str()), ("abs", "c"));
    }

    fn one(decl: &str) -> Result<ExternFn, String> {
        let src = format!(
            "module m\n\n@layout(c)\nrecord Pair {{ a: i8, b: Ptr[i8], c: i32 }}\n\nunsafe extern \"C\" lib c link \"c\" {{\n    {decl}\n}}\n"
        );
        let (m, d) = yan_core::parse("m.yir", &src);
        let m = m.unwrap_or_else(|| panic!("{d:?}"));
        collect(&m).remove("f").expect("declared")
    }

    /// A C enum crosses as its integer, alone or as a field (12.3).
    #[test]
    fn a_c_enum_crosses_as_its_integer() {
        let src = "module m\n\n@layout(c(tag = i8))\nsum E { A, B }\n\n@layout(c)\nrecord P { x: i32, e: E }\n\nunsafe extern \"C\" lib c link \"c\" {\n    unsafe fn f(e: E, n: i32) -> E\n    unsafe fn g(p: P) -> Unit\n}\n";
        let (m, d) = yan_core::parse("m.yir", src);
        let fns = collect(&m.unwrap_or_else(|| panic!("{d:?}")));
        let i8 = IntTy {
            bits: 8,
            signed: true,
        };
        let f = fns["f"].as_ref().expect("callable");
        assert_eq!(f.params[0], Scalar::Enum(i8));
        assert_eq!(f.ret, Some(Scalar::Enum(i8)));
        assert_eq!(f.enums, [["A", "B"], ["A", "B"]]);
        let g = fns["g"].as_ref().expect("callable");
        let e = &g.by_value.as_ref().expect("a record").params[0];
        // The enum's own word comes after the word of its tag.
        let places: Vec<_> = e.fields.iter().map(|f| (f.word, f.offset)).collect();
        assert_eq!((e.words, e.size, places), (3, 8, vec![(0, 0), (2, 4)]));
        assert_eq!(e.fields[1].variants, ["A", "B"]);
    }

    /// A view takes one integer slot, a bound count another that the call never passes, and the
    /// plan names both (#2191 D1).
    #[test]
    fn a_bound_count_fills_its_slot_and_takes_no_argument() {
        let f = one("unsafe fn f(x: f64, d: MutView[u8], s: View[u8], n: u32 = len(d, s)) -> i32")
            .expect("callable");
        assert_eq!(
            f.params,
            [
                Scalar::F64,
                Scalar::View(true),
                Scalar::View(false),
                Scalar::Count(IntTy {
                    bits: 32,
                    signed: false
                })
            ]
        );
        assert_eq!(f.args(), 3);
        let plan = f.plan.expect("a plan");
        let byte = views::Elem {
            words: 1,
            size: 1,
            fields: vec![views::Field {
                word: 0,
                offset: 0,
                c: views::CScalar::Int {
                    bytes: 1,
                    signed: false,
                },
                path: vec![],
                variants: Vec::new(),
            }],
        };
        assert_eq!(
            plan.slots,
            [
                (
                    0,
                    views::Slot::View {
                        elem: byte.clone(),
                        mutable: true
                    }
                ),
                (
                    1,
                    views::Slot::View {
                        elem: byte,
                        mutable: false
                    }
                ),
                (
                    2,
                    views::Slot::Count {
                        kind: yan_rt::ffi::int_kind(32, false),
                        views: vec![0, 1]
                    }
                ),
            ]
        );
    }

    /// A `@layout(c)` record element is flattened at its C offsets, a word for each field.
    #[test]
    fn a_record_element_is_laid_out_as_c_lays_it_out() {
        let f = one("unsafe fn f(p: MutView[Pair]) -> i32").expect("callable");
        let plan = f.plan.expect("a plan");
        let [
            (
                0,
                views::Slot::View {
                    elem,
                    mutable: true,
                },
            ),
        ] = plan.slots.as_slice()
        else {
            panic!("{plan:?}");
        };
        assert_eq!((elem.words, elem.size), (3, 24));
        let at: Vec<_> = elem
            .fields
            .iter()
            .map(|f| (f.word, f.offset, f.c, f.path.join(".")))
            .collect();
        assert_eq!(
            at,
            [
                (
                    0,
                    0,
                    views::CScalar::Int {
                        bytes: 1,
                        signed: true
                    },
                    "a".to_owned()
                ),
                (1, 8, views::CScalar::Ptr, "b".to_owned()),
                (
                    2,
                    16,
                    views::CScalar::Int {
                        bytes: 4,
                        signed: true
                    },
                    "c".to_owned()
                ),
            ]
        );
        // An unbound view crosses as a bare pointer: a plan with no count.
        assert!(
            !plan
                .slots
                .iter()
                .any(|(_, s)| matches!(s, views::Slot::Count { .. }))
        );
    }

    /// What neither backend can pass is refused by name, never passed some other way (13).
    #[test]
    fn an_uncrossable_view_signature_names_its_reason() {
        let why = |decl: &str| one(decl).expect_err("refused");
        assert_eq!(why("unsafe fn f(s: View[u8]) -> CStr"), "a `CStr` result");
        assert_eq!(
            why("unsafe fn f(s: Ptr[u8], n: u64 = len(s)) -> i32"),
            "`n` bound to `s`, which is not a view"
        );
        assert!(why("unsafe fn f(s: View[str]) -> i32").contains("extern view element"));
    }
}
