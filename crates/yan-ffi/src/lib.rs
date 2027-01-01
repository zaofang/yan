//! `yan ffi import HEADER --lib NAME` (12.6, RFC 0270): the Yan side of a C library, from its header.
//!
//! What a header says of a pointer decides what its parameter is. One that is counted and not kept is a view, and a
//! function whose every pointer is such may be called from safe code. Anything less said is a `Ptr`, and `unsafe`.

mod annotations;
pub mod bind;
#[allow(unsafe_code)]
mod clang;
mod overlay;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

use annotations::{Of, Said};
pub use clang::Clang;
use clang::{Constant, Cursor, Kind, Nullability, Shape, Type, Unit};
use overlay::Overlay;
use yan_yn::ident;

pub struct Options {
    pub headers: Vec<PathBuf>,
    pub lib: String,
    /// The name to link, where it is not that of the library.
    pub link: Option<String>,
    pub include: Vec<PathBuf>,
    pub define: Vec<String>,
    /// The name and the text of the overlay.
    pub overlay: Option<(String, String)>,
}

/// The module for the headers of `o`, and what of them has no form in it, a line each.
pub fn import(clang: &Clang, o: &Options) -> Result<(String, Vec<String>), String> {
    let mut args = vec![
        "-xc".to_owned(),
        "-std=gnu17".to_owned(),
        "-fparse-all-comments".to_owned(),
    ];
    for d in &o.include {
        args.push(format!("-I{}", d.display()));
    }
    args.extend(o.define.iter().map(|d| format!("-D{d}")));
    let mut text = String::from(annotations::KNOWN);
    for h in &o.headers {
        let h = h
            .canonicalize()
            .map_err(|e| format!("{}: {e}", h.display()))?;
        writeln!(text, "#include \"{}\"", h.display()).expect("a string");
    }
    let unit = clang.parse(Path::new("yan_ffi_import.h"), &text, &args)?;
    let mut m = Module::new(o, &unit)?;
    if let Some((name, text)) = &o.overlay {
        m.overlay = Overlay::parse(name, text)?;
    }
    m.read()?;
    let values = m.macros(clang, &text, &args)?;
    m.constants(values);
    let src = m.print();
    let (formatted, diags) = yan_yn::format("import.yn", &src);
    let Some(out) = formatted else {
        let first = diags.first().map(|d| format!("{d:?}")).unwrap_or_default();
        return Err(format!(
            "the module that `yan ffi import` wrote is not Yan: {first}\n{src}"
        ));
    };
    Ok((out, m.notes))
}

struct Module<'u> {
    o: &'u Options,
    unit: &'u Unit<'u>,
    files: HashSet<PathBuf>,
    overlay: Overlay,
    /// What is said of each function.
    said: HashMap<String, Said>,
    /// The functions that free what others give.
    frees: HashSet<String>,
    /// The names that the module gives, so that no two are alike.
    taken: HashSet<String>,
    /// The first typedef of each record and enum, which is how its library names it.
    typedefs: HashMap<Declaration, String>,
    /// The record and enum names, by the place of the declaration.
    named: HashMap<Declaration, Form>,
    types: Vec<String>,
    consts: Vec<String>,
    items: Vec<String>,
    functions: Vec<String>,
    uses: BTreeMap<&'static str, ()>,
    notes: Vec<String>,
}

/// The place of the declaration of a record or an enum, and its tag.
type Declaration = (PathBuf, u32, String);

/// What a record or an enum of C is in Yan.
#[derive(Clone)]
enum Form {
    /// A type of this name, which has C's layout.
    Type(String),
    /// An integer of this type.
    Integer(&'static str),
    /// Memory that only C knows the parts of, or that Yan reaches through functions.
    Opaque,
}

/// A parameter or a result.
struct Crossing {
    ty: String,
    /// Whether no argument of this type can go wrong.
    safe: bool,
}

/// A function as the extern block declares it.
struct Declared<'a> {
    name: &'a str,
    params: &'a [String],
    types: &'a [String],
    /// Which parameters C writes one element of.
    outs: &'a [bool],
    /// With its arrow, or empty.
    result: &'a str,
    /// Whether the out-parameters are all that keep it from being safe.
    safe: bool,
    pure: bool,
}

/// Whether a value of `t` has a pointer in it, of which C's words say nothing.
fn holds_pointer(t: Type) -> bool {
    let t = t.canonical();
    match t.shape() {
        Shape::Pointer => true,
        Shape::Array => holds_pointer(t.element()),
        Shape::Record => (t.declaration().children().iter())
            .any(|f| f.kind() == Kind::Field && holds_pointer(f.ty())),
        _ => false,
    }
}

impl<'u> Module<'u> {
    fn new(o: &'u Options, unit: &'u Unit<'u>) -> Result<Module<'u>, String> {
        let files = (o.headers.iter())
            .map(|h| {
                h.canonicalize()
                    .map_err(|e| format!("{}: {e}", h.display()))
            })
            .collect::<Result<_, _>>()?;
        Ok(Module {
            o,
            unit,
            files,
            overlay: Overlay::none(),
            said: HashMap::new(),
            frees: HashSet::new(),
            taken: KNOWN.map(str::to_owned).into(),
            typedefs: HashMap::new(),
            named: HashMap::new(),
            types: Vec::new(),
            consts: Vec::new(),
            items: Vec::new(),
            functions: Vec::new(),
            uses: BTreeMap::new(),
            notes: Vec::new(),
        })
    }

    fn mine(&self, c: &Cursor) -> bool {
        c.place().is_some_and(|p| {
            self.files.contains(&p.file)
                || p.file.canonicalize().is_ok_and(|f| self.files.contains(&f))
        })
    }

    fn read(&mut self) -> Result<(), String> {
        let mut done = HashSet::new();
        for c in self.unit.root().children() {
            if c.kind() == Kind::Function && self.mine(&c) {
                let mut said = Said::of(&c);
                self.overlay
                    .add(&snake(&c.name()), &parameter_names(&c), &mut said)?;
                self.frees.extend(said.freed_by.clone());
                self.said.insert(c.name(), said);
            }
            if c.kind() == Kind::Typedef
                && let t = c.underlying().plain()
                && matches!(t.shape(), Shape::Record | Shape::Enum)
                && let Some(k) = declaration(&t.canonical().declaration())
            {
                self.typedefs.entry(k).or_insert_with(|| c.name());
            }
        }
        if let Some(first) = self.overlay.unused().into_iter().next() {
            return Err(first);
        }
        for c in self.unit.root().children() {
            if !self.mine(&c) {
                continue;
            }
            match c.kind() {
                Kind::Struct | Kind::Union | Kind::Enum => drop(self.declared(&c)),
                Kind::Typedef => {
                    let t = c.underlying().plain();
                    if matches!(t.shape(), Shape::Record | Shape::Enum) {
                        self.declared(&t.canonical().declaration());
                    }
                }
                Kind::Function if done.insert(c.name()) => self.function(&c),
                Kind::Variable if done.insert(c.name()) => self.variable(&c),
                _ => {}
            }
        }
        Ok(())
    }

    fn skip(&mut self, what: &str, why: &str) {
        self.notes.push(format!("{what}: {why}"));
    }

    /// `name`, or with a number where the module has it already.
    fn fresh(&mut self, name: String) -> String {
        let mut out = name.clone();
        let mut n = 2;
        while !self.taken.insert(out.clone()) {
            out = format!("{name}{n}");
            n += 1;
        }
        out
    }

    /// The form of the record or enum that `c` declares.
    fn declared(&mut self, c: &Cursor<'u>) -> Form {
        let c = &c.definition().unwrap_or(*c);
        let Some(key) = declaration(c) else {
            return Form::Opaque;
        };
        if let Some(f) = self.named.get(&key) {
            return f.clone();
        }
        let name = self.typedefs.get(&key).unwrap_or(&key.2).clone();
        self.named.insert(key.clone(), Form::Opaque);
        let form = match c.kind() {
            Kind::Enum => self.an_enum(c, &name),
            Kind::Struct | Kind::Union if c.definition().is_some() => {
                self.record(c, &name, key.clone())
            }
            _ => Form::Opaque,
        };
        self.named.insert(key, form.clone());
        form
    }

    fn an_enum(&mut self, c: &Cursor<'u>, name: &str) -> Form {
        let of: Vec<_> = (c.children().into_iter())
            .filter(|c| c.kind() == Kind::EnumConstant)
            .map(|c| (c.name(), c.value()))
            .collect();
        let held = match c.integer().canonical().shape() {
            Shape::Number(n) => n,
            _ => "c_int",
        };
        let counts = !name.is_empty()
            && of.iter().enumerate().all(|(i, (_, v))| *v == i as i64)
            && of.len() > 1;
        if counts && matches!(held, "c_uint" | "c_int") {
            let ty = self.fresh(camel(name));
            let common = shared_start(of.iter().map(|(n, _)| n.as_str()));
            let variants: Vec<_> = (of.iter())
                .map(|(n, _)| match camel(&n[common..]) {
                    // A name that Yan or another enum has is this enum's with the enum's before it.
                    v if self.taken.contains(&v) => self.fresh(ty.clone() + &v) + "()",
                    v => self.fresh(v) + "()",
                })
                .collect();
            self.types.push(format!(
                "@layout(c)\npkg type {ty} = {}",
                variants.join(" | ")
            ));
            return Form::Type(ty);
        }
        self.uses.insert(held, ());
        for (n, v) in of {
            let n = self.fresh(snake(&n));
            self.consts
                .push(format!("pkg let {}: {held} = {v}", ident(&n)));
        }
        Form::Integer(held)
    }

    fn record(&mut self, c: &Cursor<'u>, name: &str, key: Declaration) -> Form {
        let fields = fields(c);
        if name.is_empty() {
            return Form::Opaque;
        }
        if !has_form(c) {
            self.parts(c, name, &fields);
            return Form::Opaque;
        }
        let ty = self.fresh(camel(name));
        // A record that names itself through a pointer finds this.
        self.named.insert(key, Form::Type(ty.clone()));
        let of: Vec<_> = (fields.iter())
            .filter_map(|f| {
                let t = self.stored(f.ty())?;
                Some(format!("pkg {}: {t}", ident(&snake(&f.name()))))
            })
            .collect();
        self.types.push(format!(
            "@layout(c)\npkg type {ty} = {{ {} }}",
            of.join(", ")
        ));
        Form::Type(ty)
    }

    /// Functions that read and write the parts of a record that has no Yan type: a union, or one with a bit field, an
    /// array or a part that is such.
    fn parts(&mut self, c: &Cursor<'u>, name: &str, fields: &[Cursor<'u>]) {
        let Some(size) = c.ty().size().filter(|n| *n > 0) else {
            return;
        };
        let base = snake(name);
        let n = self.fresh(format!("{base}_size"));
        self.uses.insert("c_size", ());
        self.consts.push(format!(
            "-- The bytes of a `{}`.\npkg let {}: c_size = {size}",
            c.ty().text(),
            ident(&n)
        ));
        for f in fields {
            let Some(at) = f.offset() else { continue };
            let what = format!("`{}` of `{}`", f.name(), c.ty().text());
            if f.name().is_empty() {
                self.skip(&what, "a part without a name is not reached");
            } else if let Some(bits) = f.bits() {
                self.bit_field(&base, f, at, bits);
            } else {
                let (t, count) = match f.ty().canonical().shape() {
                    Shape::Array => (
                        f.ty().canonical().element(),
                        Some(f.ty().canonical().length()),
                    ),
                    _ => (f.ty(), None),
                };
                match (self.stored(t), t.size()) {
                    (Some(ty), Some(_)) => self.part(&base, &f.name(), &ty, at / 8, count),
                    _ => self.skip(&what, "its type has no form in Yan"),
                }
            }
        }
    }

    fn part(&mut self, base: &str, field: &str, ty: &str, at: u64, count: Option<u64>) {
        let n = self.fresh(format!("{base}_{}", snake(field)));
        let set = self.fresh(format!("set_{n}"));
        let (n, set) = (ident(&n), ident(&set));
        let (arg, pre, by) = match count {
            Some(c) => (
                ", i: int",
                format!("  pre 0 <= i and i < {c}\n"),
                ".offset(i)",
            ),
            None => ("", String::new(), ""),
        };
        // A type argument has no `?`.
        let of = ty
            .strip_suffix('?')
            .map_or_else(|| ty.to_owned(), |t| format!("Option[{t}]"));
        let place = format!("p.cast[u8]().offset({at}).cast[{of}](){by}");
        self.functions.push(format!(
            "pkg unsafe {n}(p: Ptr[c_void]{arg}) -> {ty} uses none =\n{pre}  \
             unsafe  -- safety: the caller's pointer is to such a record (6.8: targets live)\n    {place}.read()\n\n\
             pkg unsafe {set}(p: Ptr[c_void]{arg}, to: {ty}) -> () uses none =\n{pre}  \
             unsafe  -- safety: the caller's pointer is to such a record (6.8: targets live)\n    {place}.write(to)"
        ));
    }

    /// Bit fields lie in the bytes of their record lowest bit first, on every target that Yan has.
    fn bit_field(&mut self, base: &str, f: &Cursor<'u>, at: u64, bits: u32) {
        let held = match f.ty().canonical().shape() {
            Shape::Number(n) => n,
            Shape::Bool => "bool",
            _ => "c_uint",
        };
        if bits == 0 || bits > 57 {
            return self.skip(
                &format!("`{}`", f.name()),
                "a bit field of more than 57 bits is not reached",
            );
        }
        let n = self.fresh(format!("{base}_{}", snake(&f.name())));
        let set = self.fresh(format!("set_{n}"));
        let (n, set) = (ident(&n).into_owned(), ident(&set).into_owned());
        let (byte, low) = (at / 8, at % 8);
        let bytes = (low + u64::from(bits)).div_ceil(8);
        let signed = matches!(
            held,
            "c_int" | "c_schar" | "c_short" | "c_long" | "c_longlong" | "c_char"
        );
        if held != "bool" {
            self.uses.insert(held, ());
        }
        // A conversion names an integer by its width, which the C name is another name of.
        let sized = format!(
            "{}{}",
            if signed { "i" } else { "u" },
            8 * f.ty().size().unwrap_or(4)
        );
        let back = match held {
            "bool" => "v != 0".to_owned(),
            _ if signed => format!(
                "wrap_as[{sized}]((wrap_as[i64](v << {}) >> {}))",
                64 - bits,
                64 - bits
            ),
            _ => format!("wrap_as[{sized}](v)"),
        };
        let given = if held == "bool" {
            "if to then 1 else 0"
        } else {
            "wrap_as[u64](to)"
        };
        let mask = (1u128 << bits) - 1;
        self.functions.push(format!(
            "pkg unsafe {n}(p: Ptr[c_void]) -> {held} uses none =\n  \
             unsafe  -- safety: the caller's pointer is to such a record (6.8: targets live)\n    \
             let v = bits_at(p, at: {byte}, bytes: {bytes}, low: {low}, mask: {mask})\n    {back}\n\n\
             pkg unsafe {set}(p: Ptr[c_void], to: {held}) -> () uses none =\n  \
             unsafe  -- safety: as above\n    \
             set_bits_at(p, at: {byte}, bytes: {bytes}, low: {low}, mask: {mask}, to: {given})"
        ));
        self.taken.insert("bits_at".to_owned());
        self.taken.insert("set_bits_at".to_owned());
    }

    /// The type of a field or of what a pointer points to, or `None` where Yan has none.
    fn stored(&mut self, t: Type<'u>) -> Option<String> {
        if let Some(n) = self.by_name(&t) {
            return Some(n);
        }
        match t.shape() {
            Shape::Bool => Some("bool".to_owned()),
            Shape::Number(n) => {
                self.uses.insert(n, ());
                Some(n.to_owned())
            }
            Shape::Typedef => {
                let d = t.plain().declaration();
                let under = d.underlying().plain();
                if matches!(under.shape(), Shape::Record | Shape::Enum) {
                    let form = self.declared(&under.canonical().declaration());
                    return self.of_form(form);
                }
                self.stored(under)
            }
            Shape::Record | Shape::Enum => {
                let form = self.declared(&t.canonical().declaration());
                self.of_form(form)
            }
            Shape::Pointer => {
                let to = self.pointer(t);
                Some(if t.nullability() == Nullability::NonNull {
                    to
                } else {
                    format!("{to}?")
                })
            }
            _ => None,
        }
    }

    fn of_form(&mut self, f: Form) -> Option<String> {
        match f {
            Form::Type(n) => Some(n),
            Form::Integer(n) => {
                self.uses.insert(n, ());
                Some(n.to_owned())
            }
            Form::Opaque => None,
        }
    }

    /// The C names of integers whose size is part of the name, and those that count bytes.
    fn by_name(&mut self, t: &Type<'u>) -> Option<String> {
        if t.shape() != Shape::Typedef {
            return None;
        }
        let d = t.plain().declaration();
        let n = match d.name().as_str() {
            "size_t" | "uintptr_t" => "c_size",
            "ssize_t" | "intptr_t" => "c_ssize",
            "ptrdiff_t" => "c_ptrdiff",
            "int8_t" => return Some("i8".to_owned()),
            "int16_t" => return Some("i16".to_owned()),
            "int32_t" => return Some("i32".to_owned()),
            "int64_t" => return Some("i64".to_owned()),
            "uint8_t" => return Some("u8".to_owned()),
            "uint16_t" => return Some("u16".to_owned()),
            "uint32_t" => return Some("u32".to_owned()),
            "uint64_t" => return Some("u64".to_owned()),
            _ => return None,
        };
        self.uses.insert(n, ());
        Some(n.to_owned())
    }

    /// `Ptr[T]` for the pointer type `t`.
    fn pointer(&mut self, t: Type<'u>) -> String {
        let to = t.canonical().pointee();
        // The names of a typedef are in the type as it is written.
        let written = if t.shape() == Shape::Pointer {
            t.plain().pointee()
        } else {
            to
        };
        let of = match to.shape() {
            Shape::Void | Shape::Function => None,
            _ => self.stored(written),
        };
        format!("Ptr[{}]", of.unwrap_or_else(|| self.void()))
    }

    fn void(&mut self) -> String {
        self.uses.insert("c_void", ());
        "c_void".to_owned()
    }

    fn variable(&mut self, c: &Cursor<'u>) {
        if c.is_local() {
            return;
        }
        let what = format!("`{}`", c.name());
        match self.stored(c.ty()) {
            Some(t) => {
                let n = c.name();
                self.taken.insert(n.clone());
                self.items.push(format!("unsafe static {}: {t}", ident(&n)));
            }
            None => self.skip(&what, "a variable of this type has no form in Yan"),
        }
    }

    fn function(&mut self, c: &Cursor<'u>) {
        let name = c.name();
        let what = format!("`{name}`");
        if c.is_local() {
            return self.skip(
                &what,
                "a `static` or `inline` function has no symbol to link",
            );
        }
        if matches!(
            name.as_str(),
            "setjmp" | "_setjmp" | "sigsetjmp" | "__sigsetjmp" | "vfork"
        ) {
            return self.skip(&what, "it returns twice (E906)");
        }
        let mut said = self.said.remove(&name).unwrap_or_else(|| Said::of(c));
        if self.frees.contains(&name) && said.params.len() == 1 {
            // What an `Owned` is dropped by gets no NULL (12.5).
            said.params[0].nonnull = true;
        }
        let ty = c.ty().canonical();
        let mut safe = !ty.is_variadic();
        let params = c.parameters();
        let names = parameter_names(c);
        let mut of = Vec::new();
        // Whether what is wrong with the call is at most that an out-parameter has no element.
        let mut but_outs = safe;
        for (i, p) in params.iter().enumerate() {
            let Some(x) = self.crossing(&p.ty(), &said.params[i]) else {
                return self.skip(
                    &what,
                    &format!(
                        "its parameter `{}` has a type with no form in Yan",
                        names[i]
                    ),
                );
            };
            safe &= x.safe;
            but_outs &= x.safe || said.params[i].of == Of::Out && x.ty.starts_with("MutView[");
            of.push(x.ty);
        }
        // A count is C's only once the view that it counts is one.
        for (i, s) in said.params.iter().enumerate() {
            if let Of::Counted(by) | Of::Sized(by) = &s.of
                && of[i].contains("View[")
                && let Some(k) = names.iter().position(|n| n == by || *n == snake(by))
            {
                let seen = of[k]
                    .find(" = len(")
                    .map(|at| of[k][at + 7..of[k].len() - 1].to_owned());
                let views = seen.map_or_else(String::new, |v| v + ", ") + &ident(&names[i]);
                let count = of[k].split(" = ").next().unwrap_or_default().to_owned();
                of[k] = format!("{count} = len({views})");
            }
        }
        let result = match ty.result().shape() {
            Shape::Void => String::new(),
            _ => {
                let Some(x) = self.result(&c.ty().result(), &said) else {
                    return self.skip(&what, "its result has a type with no form in Yan");
                };
                safe &= x.safe;
                format!(" -> {}", x.ty)
            }
        };
        if !ty.is_variadic() {
            let outs: Vec<_> = (said.params.iter())
                .map(|s| s.of == Of::Out && s.noescape)
                .collect();
            self.outs(&Declared {
                name: &name,
                params: &names,
                types: &of,
                outs: &outs,
                result: &result,
                safe: but_outs,
                pure: said.pure,
            });
        }
        let mut of: Vec<_> = names
            .iter()
            .zip(&of)
            .map(|(n, t)| format!("{}: {t}", ident(n)))
            .collect();
        if ty.is_variadic() {
            of.push("...".to_owned());
        }
        self.taken.insert(name.clone());
        let item = format!(
            "{} {}({}){result}{}",
            if safe { "safe" } else { "unsafe" },
            ident(&name),
            of.join(", "),
            if said.pure { " uses none" } else { "" }
        );
        self.items.push(item);
    }

    /// For a function with out-parameters, one of Yan that returns what it writes there after its result (12.5).
    fn outs(&mut self, d: &Declared) {
        let (name, names, of) = (d.name, d.params, d.types);
        let out = |t: &String| {
            t.strip_prefix("MutView[")
                .map(|t| t[..t.len() - 1].to_owned())
        };
        let outs: Vec<_> = (names.iter().zip(of).zip(d.outs))
            .filter(|(_, is)| **is)
            .filter_map(|((n, t), _)| Some((ident(n).into_owned(), out(t)?)))
            .collect();
        let start = |t: &str| match t {
            "bool" => Some("False"),
            "c_float" | "c_double" => Some("0.0"),
            t if t.ends_with('?') => Some("None"),
            t if t.starts_with("c_") || t.starts_with(['i', 'u']) => Some("0"),
            _ => None,
        };
        let Some(starts) = (outs.iter())
            .map(|(n, t)| Some(format!("  var {n}: List[{t}] = [{}]\n", start(t)?)))
            .collect::<Option<String>>()
        else {
            return;
        };
        if outs.is_empty() {
            return;
        }
        let (mut params, mut args) = (Vec::new(), Vec::new());
        for (n, t) in names.iter().zip(of) {
            let n = ident(n);
            if outs.iter().any(|(o, _)| *o == n) {
                args.push(format!("&{n}"));
            } else if !t.contains(" = len(") {
                params.push(format!("{n}: {t}"));
                args.push(n.into_owned());
            }
        }
        let mut gives: Vec<_> = (d.result)
            .strip_prefix(" -> ")
            .map(str::to_owned)
            .into_iter()
            .collect();
        gives.extend(outs.iter().map(|(_, t)| t.clone()));
        let mut result = "result".to_owned();
        while names.contains(&result) {
            result.push('_');
        }
        let mut values: Vec<_> = if d.result.is_empty() {
            vec![]
        } else {
            vec![result.clone()]
        };
        values.extend(outs.iter().map(|(n, _)| format!("{n}[0]")));
        let tuple = |xs: &[String]| match xs {
            [x] => x.clone(),
            xs => format!("({})", xs.join(", ")),
        };
        let own = self.fresh(format!("{}_out", snake(name)));
        let (mark, why) = if d.safe {
            ("", "each out-parameter has the one element that C writes")
        } else {
            ("unsafe ", "the caller's pointers are what C asks for")
        };
        let bind = if d.result.is_empty() {
            String::new()
        } else {
            format!("let {result} = ")
        };
        self.functions.push(format!(
            "--- `{name}`, with what it writes to its out-parameters after its result.\n\
             pkg {mark}{}({}) -> {} uses {} =\n{starts}  unsafe  -- safety: {why}\n    \
             {bind}{}({})\n    {}",
            ident(&own),
            params.join(", "),
            tuple(&gives),
            if d.pure { "none" } else { &self.o.lib },
            ident(name),
            args.join(", "),
            tuple(&values),
        ));
    }

    fn crossing(&mut self, t: &Type<'u>, said: &annotations::Param) -> Option<Crossing> {
        let whole = t.canonical();
        if whole.shape() != Shape::Pointer {
            return Some(Crossing {
                ty: self.stored(*t)?,
                safe: !holds_pointer(whole),
            });
        }
        let to = whole.pointee();
        let null = t.nullability() != Nullability::NonNull && !said.nonnull;
        // A view has no null; an empty one is an address of no bytes.
        let lent = said.noescape;
        let view = if to.is_const() { "View" } else { "MutView" };
        let written = if t.shape() == Shape::Pointer {
            t.plain().pointee()
        } else {
            to
        };
        let of = match &said.of {
            Of::Text if to.is_const() && to.shape() == Shape::Number("c_char") => {
                self.uses.insert("CStr", ());
                Some("CStr".to_owned())
            }
            Of::Counted(_) | Of::Array(_) if to.shape() != Shape::Void => {
                self.stored(written).map(|t| format!("{view}[{t}]"))
            }
            Of::Sized(_) => Some(format!("{view}[u8]")),
            Of::One | Of::Out if !to.is_const() && to.shape() != Shape::Void => {
                self.stored(written).map(|t| format!("MutView[{t}]"))
            }
            _ => None,
        };
        if let Some(ty) = of.filter(|_| lent) {
            // A fixed number of elements is C's to trust, and of a pointer inside an element nothing is said.
            let safe = !matches!(said.of, Of::Array(_) | Of::One | Of::Out) && !holds_pointer(to);
            return Some(Crossing { ty, safe });
        }
        let ty = self.pointer(*t);
        Some(Crossing {
            ty: if null { ty + "?" } else { ty },
            safe: false,
        })
    }

    fn result(&mut self, t: &Type<'u>, said: &Said) -> Option<Crossing> {
        if t.canonical().shape() != Shape::Pointer {
            return Some(Crossing {
                ty: self.stored(*t)?,
                safe: true,
            });
        }
        let ptr = self.pointer(*t);
        let null = t.nullability() != Nullability::NonNull && !said.returns_nonnull;
        let Some(free) = &said.freed_by else {
            // To have a pointer is safe; only its use is not.
            return Some(Crossing {
                ty: if null { ptr + "?" } else { ptr },
                safe: true,
            });
        };
        let of = ptr.trim_start_matches("Ptr[").trim_end_matches(']');
        let ty = format!("Owned[{of}, {}]", ident(free));
        Some(Crossing {
            ty: if null { ty + "?" } else { ty },
            safe: true,
        })
    }

    /// The object-like macros of the headers, each with the value that C gives it.
    fn macros(
        &self,
        clang: &Clang,
        text: &str,
        args: &[String],
    ) -> Result<Vec<(String, String, Constant)>, String> {
        let names: Vec<String> = (self.unit.root().children().iter())
            .filter(|c| c.kind() == Kind::Macro && self.mine(c) && !c.macro_takes_arguments())
            .filter(|c| c.tokens().len() > 1)
            .map(Cursor::name)
            .filter(|n| !n.starts_with('_'))
            .collect();
        let mut out = Vec::new();
        // One that is no value is an error of its own, which the others do not share.
        for n in names {
            let Some((ty, v)) = [
                "const __auto_type yan_value = ",
                "const char yan_value[] = ",
            ]
            .iter()
            .find_map(|start| {
                let probe = format!("{text}\nstatic {start}{n};\n");
                let u = clang
                    .parse(Path::new("yan_ffi_import.h"), &probe, args)
                    .ok()?;
                let v = (u.root().children().into_iter()).rfind(|c| c.name() == "yan_value")?;
                Some((v.ty().canonical().shape(), v.constant()?))
            }) else {
                continue;
            };
            let ty = match ty {
                Shape::Number(t) => t.to_owned(),
                Shape::Bool => "bool".to_owned(),
                Shape::Pointer | Shape::Array => "str".to_owned(),
                _ => continue,
            };
            out.push((n, ty, v));
        }
        Ok(out)
    }

    fn constants(&mut self, values: Vec<(String, String, Constant)>) {
        for (n, ty, v) in values {
            let n = self.fresh(snake(&n));
            let v = match v {
                Constant::Int(v) => v.to_string(),
                Constant::Float(v) if v.is_finite() => format!("{v:?}"),
                Constant::Float(_) => continue,
                Constant::Text(t) => yan_yn::str_lit(&t),
            };
            if ty.starts_with("c_") {
                let name = NUMBERS
                    .iter()
                    .find(|t| **t == ty)
                    .expect("a type of `core.ffi`");
                self.uses.insert(name, ());
            }
            self.consts
                .push(format!("pkg let {}: {ty} = {v}", ident(&n)));
        }
    }

    fn print(&self) -> String {
        let of: Vec<_> = (self.o.headers.iter())
            .filter_map(|h| h.file_name())
            .map(|n| n.to_string_lossy())
            .collect();
        let mut out = format!(
            "--- {}, as `yan ffi import` read it. A change here is undone by the next import: `ffi/{}.overlay.yag` says \
             what the header leaves out.\n\n",
            of.join(" and "),
            self.o.lib
        );
        let mut section = |xs: &[String]| {
            for x in xs {
                out += x;
                out += "\n\n";
            }
        };
        section(&self.types);
        section(&self.consts);
        let link = self.o.link.as_ref().unwrap_or(&self.o.lib);
        let items: Vec<_> = self.items.iter().map(|i| format!("  {i}")).collect();
        if !items.is_empty() {
            section(&[format!(
                "pkg unsafe extern \"C\" lib {} link \"{link}\"\n{}",
                self.o.lib,
                items.join("\n")
            )]);
        }
        section(&self.functions);
        if self.taken.contains("bits_at") {
            section(&[BITS.to_owned()]);
        }
        out
    }
}

/// The types and variants that every module of Yan has.
const KNOWN: [&str; 24] = [
    "None", "Some", "Ok", "Err", "True", "False", "Option", "Result", "List", "Map", "Set", "View",
    "MutView", "Ptr", "Owned", "Bytes", "Less", "Equal", "Greater", "Io", "Fs", "Net", "Error",
    "Duration",
];

const NUMBERS: [&str; 13] = [
    "c_char",
    "c_schar",
    "c_uchar",
    "c_short",
    "c_ushort",
    "c_int",
    "c_uint",
    "c_long",
    "c_ulong",
    "c_longlong",
    "c_ulonglong",
    "c_float",
    "c_double",
];

const BITS: &str = "\
-- The bits of `mask` from bit `low` on, in the `bytes` bytes from byte `at` on.
unsafe bits_at(p: Ptr[c_void], at: int, bytes: int, low: int, mask: u64) -> u64 uses none =
  var v: u64 = 0
  unsafe  -- safety: the caller's record has these bytes (6.8: targets live)
    for i in range(bytes)
      v = v | (wrap_as[u64](p.cast[u8]().offset(at + i).read()) << (8 * i))
  (v >> low) & mask

unsafe set_bits_at(p: Ptr[c_void], at: int, bytes: int, low: int, mask: u64, to: u64) -> () uses none =
  unsafe  -- safety: as above
    for i in range(bytes)
      let b = p.cast[u8]().offset(at + i)
      let here = wrap_as[u8]((mask << low) >> (8 * i))
      let new = wrap_as[u8](((to & mask) << low) >> (8 * i))
      b.write((b.read() & ~here) | new)";

/// The names that a module gives to the parameters of `f`.
fn parameter_names(f: &Cursor) -> Vec<String> {
    let of = f.parameters();
    (of.iter().enumerate())
        .map(|(i, p)| match p.name() {
            n if n.is_empty() => format!("arg{}", i + 1),
            n => snake(&n),
        })
        .collect()
}

/// What tells the record or enum of `c` from the others.
fn declaration(c: &Cursor) -> Option<Declaration> {
    let c = c.definition().unwrap_or(*c);
    let at = c.place()?;
    let tag = if c.anonymous() {
        String::new()
    } else {
        c.name()
    };
    Some((at.file, at.line, tag))
}

fn fields<'u>(c: &Cursor<'u>) -> Vec<Cursor<'u>> {
    let mut of = c.children();
    of.retain(|c| c.kind() == Kind::Field);
    of
}

/// Whether the record `c` is one of Yan with C's layout: a `struct` of numbers, pointers, enums and such records.
fn has_form(c: &Cursor) -> bool {
    fn holds(t: &Type) -> bool {
        let t = t.canonical();
        match t.shape() {
            Shape::Bool | Shape::Number(_) | Shape::Pointer | Shape::Enum => true,
            Shape::Record => has_form(&t.declaration()),
            _ => false,
        }
    }
    let Some(c) = c.definition() else {
        return false;
    };
    let of = fields(&c);
    let named = |f: &Cursor| !f.name().is_empty() && f.bits().is_none();
    let anonymous = |c: &Cursor| matches!(c.kind(), Kind::Struct | Kind::Union) && c.anonymous();
    c.kind() == Kind::Struct
        && !of.is_empty()
        && !c.children().iter().any(anonymous)
        && of.iter().all(|f| named(f) && holds(&f.ty()))
}

/// `gzFile_s` and `z_stream` as the name of a type.
fn camel(c: &str) -> String {
    let c = c.strip_suffix("_t").unwrap_or(c);
    let mut out = String::new();
    for w in c.split('_').filter(|w| !w.is_empty()) {
        let upper = !w.contains(|c: char| c.is_ascii_lowercase());
        let mut cs = w.chars();
        out.extend(cs.next().map(|c| c.to_ascii_uppercase()));
        let rest = cs.as_str();
        out += &if upper {
            rest.to_ascii_lowercase()
        } else {
            rest.to_owned()
        };
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) || out.is_empty() {
        out.insert(0, 'N');
    }
    out
}

/// `Z_OK`, `avail_in`, `dictLength` and `useDTD` as the name of a value.
fn snake(c: &str) -> String {
    let mut out = String::new();
    let cs: Vec<char> = c.chars().collect();
    for (i, &ch) in cs.iter().enumerate() {
        let after = i.checked_sub(1).map(|k| cs[k]);
        let word = ch.is_ascii_uppercase()
            && (after.is_some_and(|a| a.is_ascii_lowercase() || a.is_ascii_digit())
                || after.is_some_and(|a| a.is_ascii_uppercase())
                    && cs.get(i + 1).is_some_and(char::is_ascii_lowercase));
        if (word || ch == '_') && !out.is_empty() && !out.ends_with('_') {
            out.push('_');
        }
        if ch != '_' {
            out.push(ch.to_ascii_lowercase());
        }
    }
    let out = out.trim_end_matches('_');
    if out.starts_with(|c: char| c.is_ascii_digit()) || out.is_empty() {
        return format!("n{out}");
    }
    out.to_owned()
}

/// The bytes up to the last `_` that all of `names` start with.
fn shared_start<'a>(mut names: impl Iterator<Item = &'a str>) -> usize {
    let Some(first) = names.next() else { return 0 };
    let same = names.fold(first.len(), |n, s| {
        first
            .bytes()
            .zip(s.bytes())
            .take(n)
            .take_while(|(a, b)| a == b)
            .count()
    });
    first[..same.min(first.len())]
        .rfind('_')
        .map_or(0, |i| i + 1)
}
