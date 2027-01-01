//! The C header of a library.

use std::collections::HashSet;
use std::fmt::Write;

use super::{Def, Function, Library, Of, Pass, Ty};
use yan_mir::ffi::form::{Form, offsets};

/// What C and C++ do not take as the name of a parameter or a field.
const KEYWORDS: &str = "alignas alignof and and_eq asm auto bitand bitor bool break case catch char char16_t char32_t \
    char8_t class co_await co_return co_yield compl concept const const_cast consteval constexpr constinit continue \
    decltype default delete do double dynamic_cast else enum explicit export extern false float for friend goto if \
    inline int long mutable namespace new noexcept not not_eq nullptr operator or or_eq private protected public \
    register reinterpret_cast requires restrict return short signed sizeof static static_assert static_cast struct \
    switch template this thread_local throw true try typedef typeid typename typeof typeof_unqual union unsigned using \
    virtual void volatile wchar_t while xor xor_eq linux unix";

const START: &str = "
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern \"C\" {
#endif

/* Each type is checked to lie in memory as the library has it. */
#ifndef YAN_LIES
#if defined(__cplusplus)
#define YAN_LIES(t, size, align) static_assert(sizeof(t) == size && alignof(t) == align, #t)
#define YAN_LIES_AT(t, field, at) static_assert(offsetof(t, field) == at, #t \".\" #field)
#elif defined(__STDC_VERSION__) && __STDC_VERSION__ >= 201112L
#define YAN_LIES(t, size, align) _Static_assert(sizeof(t) == size && _Alignof(t) == align, #t)
#define YAN_LIES_AT(t, field, at) _Static_assert(offsetof(t, field) == at, #t \".\" #field)
#else
#define YAN_LIES(t, size, align) extern char yan_lies[sizeof(t) == size ? 1 : -1]
#define YAN_LIES_AT(t, field, at) extern char yan_lies[offsetof(t, field) == at ? 1 : -1]
#endif
#endif
";

const WORLD: &str = "
/* What an export may do outside the library. A new world grants nothing. */
#ifndef YAN_WORLD
#define YAN_WORLD
typedef struct yan_world yan_world;
#endif
yan_world *yan_world_new(void);
/* Grants a capability whole, by the name that `uses` has for it: \"io\", \"fs\", \"env\". */
void yan_world_allow(yan_world *world, const char *cap);
/* Grants \"fs\" to read this directory and what is in it, and nothing else. */
void yan_world_allow_read(yan_world *world, const char *dir);
/* Grants \"env\" for this variable. */
void yan_world_allow_var(yan_world *world, const char *var);
void yan_world_free(yan_world *world);
";

const END: &str = "
#ifdef __cplusplus
}
#endif

#endif
";

/// The header of `l`.
pub fn header(l: &Library) -> String {
    let guard = format!("{}_H", l.name.to_uppercase());
    let mut w = Writer {
        l,
        out: format!(
            "/* What C calls of the Yan library `{}`. `yan bind --lang c` wrote it. */\n#ifndef {guard}\n#define \
             {guard}\n{START}",
            l.name
        ),
        done: HashSet::new(),
    };
    if l.functions.iter().any(|f| f.world) {
        w.out += WORLD;
    }
    for f in &l.functions {
        w.function(f);
    }
    w.out + END
}

struct Writer<'a> {
    l: &'a Library,
    out: String,
    /// The types that are written.
    done: HashSet<String>,
}

fn safe(name: &str) -> String {
    if KEYWORDS.split_whitespace().any(|k| k == name) {
        return format!("{name}_");
    }
    name.to_owned()
}

fn comment(out: &mut String, lines: &[String]) {
    if lines.is_empty() {
        return;
    }
    let lines: Vec<_> = lines.iter().map(|l| l.replace("*/", "* /")).collect();
    let _ = writeln!(out, "/* {} */", lines.join("\n * "));
}

fn doc(text: Option<&String>) -> Vec<String> {
    text.map_or_else(Vec::new, |t| {
        t.trim().lines().map(|l| l.trim_end().to_owned()).collect()
    })
}

/// `t` as the type of something with a name after it.
fn before(t: &str) -> String {
    if t.ends_with('*') {
        t.to_owned()
    } else {
        format!("{t} ")
    }
}

/// The address of a `t` that is only read.
fn read_at(t: &str) -> String {
    if t.ends_with('*') {
        format!("{t}const *")
    } else {
        format!("const {t} *")
    }
}

impl Writer<'_> {
    fn def(&self, i: usize) -> &Def {
        &self.l.defs[i]
    }

    /// The bytes and the alignment of a `t`.
    fn form(&self, t: &Ty) -> Form {
        use yan_mir::ffi::Scalar;
        let all = |ts: &[Ty]| ts.iter().map(|t| self.form(t)).collect();
        match t {
            Ty::Unit => Form::Unit,
            Ty::Int(i) => Form::Scalar(Scalar::Int(*i)),
            Ty::Float => Form::Scalar(Scalar::F64),
            Ty::Bool => Form::Scalar(Scalar::Bool),
            Ty::Char => Form::Char,
            Ty::Ptr(_) => Form::Scalar(Scalar::Ptr),
            Ty::Str => Form::Text,
            Ty::List(t) => Form::List(Box::new(self.form(t))),
            Ty::Option(t) => Form::Option(Box::new(self.form(t))),
            Ty::Tuple(ts) => Form::Struct(all(ts)),
            Ty::Either(ts) => Form::Sum(ts.iter().map(|t| vec![self.form(t)]).collect()),
            Ty::Def(i) => self.def(*i).form.clone(),
        }
    }

    fn is_nothing(&self, t: &Ty) -> bool {
        self.form(t).layout().0 == 0
    }

    /// The name of `t` in C. What has no bytes is no type there.
    fn name(&self, t: &Ty) -> String {
        if self.is_nothing(t) {
            return "void".to_owned();
        }
        match t {
            Ty::Unit => "void".to_owned(),
            Ty::Int(i) => match (i.storage_bytes() * 8, i.signed) {
                (128, true) => "__int128".to_owned(),
                (128, false) => "unsigned __int128".to_owned(),
                (n, true) => format!("int{n}_t"),
                (n, false) => format!("uint{n}_t"),
            },
            Ty::Float => "double".to_owned(),
            Ty::Bool => "bool".to_owned(),
            Ty::Char => "uint32_t".to_owned(),
            Ty::Ptr(None) => "void *".to_owned(),
            Ty::Ptr(Some(t)) => format!("{} *", self.name(t)),
            Ty::Def(i) => self.def(*i).name.clone(),
            _ => format!("yan_{}", self.word(t)),
        }
    }

    /// `t` as a part of the name of a type that has it.
    fn word(&self, t: &Ty) -> String {
        let all = |ts: &[Ty]| {
            ts.iter()
                .map(|t| self.word(t))
                .collect::<Vec<_>>()
                .join("_")
        };
        match t {
            Ty::Unit => "unit".to_owned(),
            Ty::Int(i) => format!(
                "{}{}",
                if i.signed { 'i' } else { 'u' },
                i.storage_bytes() * 8
            ),
            Ty::Float => "f64".to_owned(),
            Ty::Bool => "bool".to_owned(),
            Ty::Char => "char".to_owned(),
            Ty::Ptr(None) => "ptr".to_owned(),
            Ty::Ptr(Some(t)) => format!("ptr_{}", self.word(t)),
            Ty::Str => "str".to_owned(),
            Ty::List(t) => format!("list_{}", self.word(t)),
            Ty::Option(t) => format!("option_{}", self.word(t)),
            Ty::Tuple(ts) => format!("tuple{}_{}", ts.len(), all(ts)),
            Ty::Either(ts) => format!("union{}_{}", ts.len(), all(ts)),
            Ty::Def(i) => self.def(*i).name.clone(),
        }
    }

    /// Writes what C has to know before `t` is named.
    fn need(&mut self, t: &Ty) {
        let of: Vec<Ty> = match t {
            Ty::List(t) | Ty::Option(t) | Ty::Ptr(Some(t)) => vec![(**t).clone()],
            Ty::Tuple(ts) | Ty::Either(ts) => ts.clone(),
            Ty::Def(i) => match &self.def(*i).body {
                Of::Record(fs) => fs.iter().map(|f| f.1.clone()).collect(),
                Of::Sum(vs) => vs.iter().flat_map(|v| &v.1).map(|f| f.1.clone()).collect(),
                Of::Newtype(t) => vec![t.clone()],
                Of::Enum(..) => Vec::new(),
            },
            _ => Vec::new(),
        };
        for t in &of {
            self.need(t);
        }
        if self.is_nothing(t)
            || !matches!(
                t,
                Ty::Str | Ty::List(_) | Ty::Option(_) | Ty::Tuple(_) | Ty::Either(_) | Ty::Def(_)
            )
        {
            return;
        }
        let name = self.name(t);
        if !self.done.insert(name.clone()) {
            return;
        }
        let form = self.form(t);
        let numbered = |ts: &[Ty]| {
            ts.iter()
                .enumerate()
                .map(|(i, t)| (format!("_{i}"), t.clone()))
                .collect::<Vec<_>>()
        };
        match t {
            Ty::Str => self.shared(
                &name,
                "  char *ptr;\n  int64_t len;\n  int64_t cap;\n",
                &form,
                &[("len", 8), ("cap", 16)],
            ),
            Ty::List(e) => {
                let fields = format!(
                    "  {}*ptr;\n  int64_t len;\n  int64_t cap;\n",
                    before(&self.name(e))
                );
                self.shared(&name, &fields, &form, &[("len", 8), ("cap", 16)]);
            }
            Ty::Option(e) => {
                let mut fields = "  bool has;\n".to_owned();
                let mut at = Vec::new();
                if !self.is_nothing(e) {
                    let _ = writeln!(fields, "  {}value;", before(&self.name(e)));
                    at.push(("value", offsets(&[self.form(e)], 1).0[0]));
                }
                self.shared(&name, &fields, &form, &at);
            }
            Ty::Tuple(ts) => self.record(&name, None, &numbered(ts), &form, true),
            Ty::Either(ts) => {
                let vs: Vec<_> = (ts.iter().enumerate())
                    .map(|(i, t)| (format!("_{i}"), vec![("value".to_owned(), t.clone())]))
                    .collect();
                self.sum(&name, None, &vs, &form, true);
            }
            Ty::Def(i) => {
                let d = &self.l.defs[*i];
                match &d.body {
                    Of::Record(fs) => self.record(&name, d.doc.as_ref(), fs, &form, false),
                    Of::Sum(vs) => self.sum(&name, d.doc.as_ref(), vs, &form, false),
                    Of::Enum(int, vs) => {
                        self.out.push('\n');
                        comment(&mut self.out, &doc(d.doc.as_ref()));
                        let int = self.name(&Ty::Int(*int));
                        let _ = writeln!(self.out, "typedef {int} {name};");
                        self.numbers(&name, vs.iter());
                    }
                    Of::Newtype(t) => {
                        self.out.push('\n');
                        comment(&mut self.out, &doc(d.doc.as_ref()));
                        let t = before(&self.name(t));
                        let _ = writeln!(self.out, "typedef {t}{name};");
                    }
                }
            }
            _ => {}
        }
    }

    fn numbers<'s>(&mut self, name: &str, variants: impl Iterator<Item = &'s String>) {
        let each: Vec<_> = variants
            .enumerate()
            .map(|(i, v)| format!("{name}_{v} = {i}"))
            .collect();
        let _ = writeln!(self.out, "enum {{ {} }};", each.join(", "));
    }

    /// A type that the headers of two libraries may both have.
    fn shared(&mut self, name: &str, fields: &str, form: &Form, at: &[(&str, u32)]) {
        let (size, align) = form.layout();
        let _ = write!(
            self.out,
            "\n#ifndef {name}_IS_KNOWN\n#define {name}_IS_KNOWN\ntypedef struct {name} {{\n{fields}}} {name};\n\
             YAN_LIES({name}, {size}, {align});\n"
        );
        for (f, at) in at {
            let _ = writeln!(self.out, "YAN_LIES_AT({name}, {f}, {at});");
        }
        self.out += "#endif\n";
    }

    fn record(
        &mut self,
        name: &str,
        text: Option<&String>,
        fs: &[(String, Ty)],
        form: &Form,
        shared: bool,
    ) {
        let forms: Vec<_> = fs.iter().map(|f| self.form(&f.1)).collect();
        let places = offsets(&forms, 0).0;
        let mut fields = String::new();
        let mut at = Vec::new();
        for ((n, t), o) in fs.iter().zip(places) {
            if self.is_nothing(t) {
                continue;
            }
            let n = safe(n);
            let _ = writeln!(fields, "  {}{n};", before(&self.name(t)));
            at.push((n, o));
        }
        self.whole(name, text, &fields, form, &at, shared);
    }

    fn sum(
        &mut self,
        name: &str,
        text: Option<&String>,
        vs: &[(String, Vec<(String, Ty)>)],
        form: &Form,
        shared: bool,
    ) {
        let mut fields = "  uint32_t tag;\n".to_owned();
        let mut at = Vec::new();
        let mut arms = String::new();
        for (v, fs) in vs {
            let forms: Vec<_> = fs.iter().map(|f| self.form(&f.1)).collect();
            let mut inside = String::new();
            for ((n, t), o) in fs.iter().zip(offsets(&forms, form.union_at()).0) {
                if !self.is_nothing(t) {
                    let n = safe(n);
                    let _ = write!(inside, " {}{n};", before(&self.name(t)));
                    at.push((format!("of.{}.{n}", safe(v)), o));
                }
            }
            if !inside.is_empty() {
                let _ = writeln!(arms, "    struct {{{inside} }} {};", safe(v));
            }
        }
        if !arms.is_empty() {
            let _ = write!(fields, "  union {{\n{arms}  }} of;\n");
        }
        self.whole(name, text, &fields, form, &at, shared);
        if !shared {
            self.numbers(name, vs.iter().map(|v| &v.0));
        }
    }

    fn whole(
        &mut self,
        name: &str,
        text: Option<&String>,
        fields: &str,
        form: &Form,
        at: &[(String, u32)],
        shared: bool,
    ) {
        let at: Vec<_> = at.iter().map(|(n, o)| (n.as_str(), *o)).collect();
        if shared {
            return self.shared(name, fields, form, &at);
        }
        self.out.push('\n');
        comment(&mut self.out, &doc(text));
        let (size, align) = form.layout();
        let _ = write!(
            self.out,
            "typedef struct {name} {{\n{fields}}} {name};\nYAN_LIES({name}, {size}, {align});\n"
        );
        for (f, at) in at {
            let _ = writeln!(self.out, "YAN_LIES_AT({name}, {f}, {at});");
        }
    }

    fn function(&mut self, f: &Function) {
        let mut names = HashSet::new();
        let mut fresh = |n: String| {
            let mut n = safe(&n);
            while !names.insert(n.clone()) {
                n.push('_');
            }
            n
        };
        let mut params = Vec::new();
        let mut lines = doc(f.doc.as_ref());
        if f.world {
            params.push(format!("const yan_world *{}", fresh("world".to_owned())));
        }
        for (n, p) in &f.params {
            let of = match p {
                Pass::Value(t) | Pass::View { of: t, .. } | Pass::Address { of: t, .. } => t,
                Pass::Text => &Ty::Char,
            };
            self.need(of);
            let t = self.name(of);
            let n = fresh(n.clone());
            match p {
                Pass::Value(_) => params.push(format!("{}{n}", before(&t))),
                Pass::View { written, .. } => {
                    let at = if *written {
                        before(&t) + "*"
                    } else {
                        read_at(&t)
                    };
                    params.push(format!("{at}{n}"));
                    params.push(format!("int64_t {}", fresh(format!("{n}_len"))));
                }
                Pass::Text => {
                    params.push(format!("const char *{n}"));
                    params.push(format!("int64_t {}", fresh(format!("{n}_len"))));
                }
                Pass::Address { taken: false, .. } => params.push(format!("{}{n}", read_at(&t))),
                Pass::Address { taken: true, .. } => {
                    params.push(format!("{}*{n}", before(&t)));
                    lines.push(format!("It takes what `{n}` has and leaves it empty."));
                }
            }
        }
        self.need(&f.ret);
        if f.writes.0 {
            let n = fresh("result".to_owned());
            params.push(format!("{}*{n}", before(&self.name(&f.ret))));
        }
        if let Some(e) = &f.fails {
            self.need(e);
            let t = self.name(e);
            if f.writes.1 {
                let n = fresh("error".to_owned());
                params.push(format!("{}*{n}", before(&t)));
                lines.push(match self.form(e) {
                    Form::Sum(_) => {
                        "It returns 0, or 1 more than the `tag` of the `error` that it writes."
                            .to_owned()
                    }
                    _ => "It returns 0, or 1 when it writes `error`.".to_owned(),
                });
            } else {
                lines.push(format!(
                    "It returns 0, or 1 more than the `{t}` that it fails with."
                ));
            }
        }
        let ret = match (&f.fails, f.writes.0) {
            (Some(_), _) => "int32_t ".to_owned(),
            (None, true) => "void ".to_owned(),
            (None, false) => before(&self.name(&f.ret)),
        };
        for (free, _) in &f.frees {
            lines.push(format!("`{free}` frees what it wrote."));
        }
        if params.is_empty() {
            params.push("void".to_owned());
        }
        self.out.push('\n');
        comment(&mut self.out, &lines);
        let _ = writeln!(self.out, "{ret}{}({});", f.symbol, params.join(", "));
        for (free, t) in &f.frees {
            let _ = writeln!(self.out, "void {free}({}*of);", before(&self.name(t)));
        }
    }
}
