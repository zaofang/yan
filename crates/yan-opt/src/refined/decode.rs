//! A decoder makes a value with no constructor call, so what it made is checked before the call
//! gives it (17.4, R875): `std.json.parse[T]` where `T` holds a refined type becomes a call of a
//! generated function that walks the value and fails with `Invalid` at the path of the first part
//! whose predicate is false. The schema literal names each step as the text does.

use std::fmt::Write as _;

use serde_json::Value as J;
use yan_core::ast::*;
use yan_core::facts::Body;
use yan_core::{expr_text, std_copy, type_text};
use yan_diag::Span;

use super::Pass;
use crate::Error;

/// What a check gives: the path of the first false predicate and its type, or `None`.
const FOUND: &str = "Option[Tuple(Str, Str)]";

/// The functions a decode is checked with, as Yan Core text.
#[derive(Default)]
pub(super) struct Decoders {
    /// By the type decoded and the schema literal, the function that calls the decoder.
    calls: Vec<((String, String), Name)>,
    /// By the type, its part of the schema and the name it goes by, the function that walks it.
    walks: Vec<((String, String, String), Name)>,
    text: String,
}

fn path_text(p: &Path) -> String {
    p.join(".")
}

/// A `Str` literal of Yan Core.
fn quoted(s: &str) -> String {
    yan_core::expr_text(&Expr::Atom(Atom::Lit(
        Literal::Str(s.to_owned()),
        Span::default(),
    )))
}

fn step(f: &J) -> String {
    let name = f["w"].as_str().or(f["n"].as_str()).unwrap_or_default();
    format!(".{name}")
}

impl Pass<'_> {
    /// Makes `c`, a call of a decoder, one of the function that also checks what it makes.
    pub(super) fn decoded(&mut self, c: &mut Call) -> Result<(), Error> {
        let name = path_text(&c.path);
        if !matches!(name.as_str(), "std.json.parse" | "std.csv.parse") {
            return Ok(());
        }
        let [TArg::Type(t)] = c.targs.as_slice() else {
            return Ok(());
        };
        if !self.holds(t, &mut Vec::new()) {
            return Ok(());
        }
        let (Some(Arg::Value(_, Atom::Lit(Literal::Str(schema), _), _)), true) =
            (c.args.last(), name == "std.json.parse")
        else {
            return Err(super::unsupported("refined.decoder"));
        };
        let key = (type_text(t), schema.clone());
        let known = self.decoders.calls.iter().find(|(k, _)| *k == key);
        let f = match known.map(|(_, f)| f.clone()) {
            Some(f) => f,
            None => {
                let f = self.decoder(t, schema)?;
                self.decoders.calls.push((key, f.clone()));
                f
            }
        };
        c.path = vec![f];
        c.targs.clear();
        c.args.pop();
        Ok(())
    }

    /// The function that checks the arguments of tool `f`, which a server decodes (RFC 0062), when a
    /// parameter holds a refined type. [`yan_core::facts::tool_check`] names it.
    pub(super) fn tool(&mut self, f: &FnDef, attrs: &[Attr]) -> Result<(), Error> {
        let Some(schema) = attrs.iter().find_map(|a| match a.args.as_deref() {
            Some(
                [
                    AttrArg {
                        value: ConstVal::Lit(Literal::Str(s)),
                        ..
                    },
                ],
            ) if a.name == "tool" => serde_json::from_str::<J>(s).ok(),
            _ => None,
        }) else {
            return Ok(());
        };
        let sc = &schema["schema"];
        let values: Vec<(&Name, &Type)> = (f.params.iter())
            .filter_map(|p| match p {
                Param::Value { name, ty, .. } => Some((name, ty)),
                Param::Cap { .. } => None,
            })
            .collect();
        if !values.iter().any(|(_, t)| self.holds(t, &mut Vec::new())) {
            return Ok(());
        }
        let mut b = String::new();
        let decl = sc["defs"]["$args"]["rec"].as_array().into_iter().flatten();
        for ((n, t), at) in values.iter().zip(decl) {
            let by = At::Step(step(at));
            self.part(&mut b, n, t, &at["t"], &sc["defs"], "", by)?;
        }
        let params: Vec<_> = (values.iter())
            .map(|(n, t)| format!("let {n}: {}", type_text(t)))
            .collect();
        let _ = write!(
            self.decoders.text,
            "fn {}({}) -> {FOUND} {{\n{b} ret None\n}}\n",
            yan_core::facts::tool_check(&path_text(&f.path)),
            params.join(", ")
        );
        Ok(())
    }

    /// Whether a value of `t` has a part of a refined type. `open` are the types being asked.
    fn holds(&self, t: &Type, open: &mut Vec<String>) -> bool {
        match t {
            Type::Refined { .. } => true,
            Type::Tuple(ts) | Type::Union(ts) => ts.iter().any(|t| self.holds(t, open)),
            Type::Named(n) => {
                let key = type_text(t);
                if open.contains(&key) {
                    return false;
                }
                open.push(key);
                let parts = match self.decls.get(&path_text(&n.path)).map(|d| d.at(&n.args)) {
                    Some(Body::Record(fs)) => fs.into_iter().map(|(_, t)| t).collect(),
                    Some(Body::Newtype(t)) => vec![t],
                    Some(Body::Sum(vs)) => (vs.into_iter().flat_map(|(_, fs)| fs))
                        .map(|(_, t)| t)
                        .collect(),
                    Some(Body::Capability { .. }) => Vec::new(),
                    None => (n.args.iter())
                        .filter_map(|a| match a {
                            TArg::Type(t) => Some(t.clone()),
                            TArg::Nat(_) => None,
                        })
                        .collect(),
                };
                parts.iter().any(|t| self.holds(t, open))
            }
            Type::Dyn(_) | Type::Fn(_) => false,
        }
    }

    /// The function that decodes a `t` by `schema` and checks it.
    fn decoder(&mut self, t: &Type, schema: &str) -> Result<Name, Error> {
        let sc: J =
            serde_json::from_str(schema).map_err(|_| super::unsupported("refined.decoder"))?;
        let walk = self.walk(t, &sc["root"], &sc["defs"], "")?;
        let std_name = |n: &str| {
            let copy = std_copy::path("json", n);
            match self.decls.contains_key(&copy) {
                true => copy,
                false => n.to_owned(),
            }
        };
        let (error, reason) = (std_name("JsonError"), std_name("JsonReason"));
        let f = self.names.fresh("__decode_", 1);
        let (t, schema) = (type_text(t), quoted(schema));
        let _ = write!(
            self.decoders.text,
            "fn {f}(let s: Str) -> {t} fail {error} {{
 let got: Result[{t}, {error}] = try std.json.parse[{t}](let s, let {schema})
 match got {{
  Ok {{ value: v }} => {{
 let r: {FOUND} = {walk}(let v)
 match r {{
  None => {{
   ret v
  }}
  Some {{ value: w }} => {{
   let p: Str = w._0
   let path: Str = std.text.concat(let \"$\", let p)
   let msg: Str = w._1
   let at: Tuple(i64, i64) = std.json.position(let s, let path)
   let line: i64 = at._0
   let col: i64 = at._1
   let why: {reason} = {reason}.Invalid {{ path: path, msg: msg }}
   let e: {error} = {error} {{ line: line, col: col, reason: why }}
   fail e
  }}
 }}
  }}
  Err {{ error: e }} => {{
   fail e
  }}
 }}
}}
"
        );
        Ok(f)
    }

    /// The function that walks a `t`, which the text holds as `node` says, for the first false
    /// predicate. A refined type goes by `name`, the newtype it is the value of, or by its text.
    fn walk(&mut self, t: &Type, node: &J, defs: &J, name: &str) -> Result<Name, Error> {
        let key = (type_text(t), node.to_string(), name.to_owned());
        if let Some((_, f)) = self.decoders.walks.iter().find(|(k, _)| *k == key) {
            return Ok(f.clone());
        }
        let f = self.names.fresh("__valid_", 1);
        self.decoders.walks.push((key, f.clone()));
        let mut b = String::new();
        let mut value = "v";
        match t {
            Type::Refined {
                name: read,
                ty,
                pred,
            } => {
                value = read;
                self.part(&mut b, value, ty, node, defs, name, At::Here)?;
                let shown = match name {
                    "" => type_text(t),
                    n => n.to_owned(),
                };
                let shown = quoted(&yan_diag::message("refined.decoded", &[("t", &shown)]));
                let _ = write!(
                    b,
                    " let holds: bool = {}\n if holds {{\n }} else {{\n  \
                     let bad: Tuple(Str, Str) = (\"\", {shown})\n  let r: {FOUND} = Some {{ value: bad }}\n  \
                     ret r\n }}\n",
                    expr_text(pred)
                );
            }
            Type::Tuple(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    let at = At::Step(format!("[{i}]"));
                    let place = format!("v._{i}");
                    self.part(&mut b, &place, t, &node["tuple"][i], defs, "", at)?;
                }
            }
            Type::Named(n) => self.walk_named(&mut b, n, node, defs)?,
            Type::Union(_) | Type::Dyn(_) | Type::Fn(_) => {
                return Err(super::unsupported("refined.decoder"));
            }
        }
        let t = type_text(t);
        let _ = write!(
            self.decoders.text,
            "fn {f}(let {value}: {t}) -> {FOUND} {{\n{b} ret None\n}}\n"
        );
        Ok(f)
    }

    fn walk_named(&mut self, b: &mut String, n: &Named, node: &J, defs: &J) -> Result<(), Error> {
        let path = path_text(&n.path);
        let arg = |k: usize| match n.args.get(k) {
            Some(TArg::Type(t)) => Ok(t.clone()),
            _ => Err(super::unsupported("refined.decoder")),
        };
        if let Some(d) = self.decls.get(&path) {
            let def = &defs[node["named"].as_str().unwrap_or_default()];
            match d.at(&n.args) {
                Body::Record(fs) => {
                    let new = def["new"] == true;
                    for ((f, t), at) in fs.iter().zip(def["rec"].as_array().into_iter().flatten()) {
                        let (name, step) = match new {
                            true => (path.as_str(), At::Here),
                            false => ("", At::Step(step(at))),
                        };
                        self.part(b, &format!("v.{f}"), t, &at["t"], defs, name, step)?;
                    }
                }
                Body::Sum(vs) => {
                    b.push_str(" match v {\n");
                    for ((v, fs), at) in vs.iter().zip(def["sum"].as_array().into_iter().flatten())
                    {
                        let names = |sep: &str| {
                            let ns = (0..fs.len()).map(|i| format!("{}: x{i}", fs[i].0));
                            ns.collect::<Vec<_>>().join(sep)
                        };
                        match fs.is_empty() {
                            true => _ = writeln!(b, "  {path}.{v} => {{"),
                            false => _ = writeln!(b, "  {path}.{v} {{ {} }} => {{", names(", ")),
                        }
                        for (i, ((_, t), at)) in (fs.iter())
                            .zip(at["fs"].as_array().into_iter().flatten())
                            .enumerate()
                        {
                            let step = At::Step(step(at));
                            self.part(b, &format!("x{i}"), t, &at["t"], defs, "", step)?;
                        }
                        b.push_str("  }\n");
                    }
                    b.push_str(" }\n");
                }
                Body::Newtype(_) | Body::Capability { .. } => {
                    return Err(super::unsupported("refined.decoder"));
                }
            }
            return Ok(());
        }
        let each = |b: &mut String, of: &str, value: &str| {
            let _ = write!(
                b,
                " let count: i64 = std.list.len[{of}](let {value})\n var i: i64 = 0\n loop 'each {{\n  \
                 let over: bool = ge_i64(let i, let count)\n  if over {{\n   break 'each\n  }}\n"
            );
        };
        let next = "  i = add_checked_i64(let i, let 1)\n }\n";
        match path.as_str() {
            "Option" => {
                b.push_str(" match v {\n  Some { value: x } => {\n");
                self.part(b, "x", &arg(0)?, &node["opt"], defs, "", At::Here)?;
                b.push_str("  }\n  None => {\n  }\n }\n");
            }
            "List" => {
                let t = arg(0)?;
                each(b, &type_text(&t), "v");
                self.part(b, "v[i]", &t, &node["list"], defs, "", At::Index(""))?;
                b.push_str(next);
            }
            "Set" => {
                let t = arg(0)?;
                let of = type_text(&t);
                let _ = write!(
                    b,
                    " let it: Iter[{of}] = std.set.iter[{of}](let v)\n var i: i64 = 0\n loop 'each {{\n  \
                     let over: bool = std.iter.ops.done[{of}](let it)\n  if over {{\n   break 'each\n  }}\n  \
                     let x: {of} = std.iter.ops.current[{of}](let it)\n"
                );
                self.part(b, "x", &t, &node["set"], defs, "", At::Index(""))?;
                b.push_str(next);
            }
            "Map" => {
                let (k, v) = (arg(0)?, arg(1)?);
                let of = format!("Tuple({}, {})", type_text(&k), type_text(&v));
                let (kt, vt) = (type_text(&k), type_text(&v));
                let _ = writeln!(
                    b,
                    " let all: List[{of}] = std.dict.items[{kt}, {vt}](let v)"
                );
                each(b, &of, "all");
                let _ = writeln!(b, "  let e: {of} = all[i]");
                let node = &node["dict"];
                if node[0] == "str" {
                    self.part(b, "e._1", &v, &node[1], defs, "", At::Key)?;
                } else {
                    self.part(b, "e._0", &k, &node[0], defs, "", At::Index("[0]"))?;
                    self.part(b, "e._1", &v, &node[1], defs, "", At::Index("[1]"))?;
                }
                b.push_str(next);
            }
            _ => return Err(super::unsupported("refined.decoder")),
        }
        Ok(())
    }

    /// Returns what the walk of `place`, a `t`, finds, with the step `at` before its path.
    #[allow(clippy::too_many_arguments)]
    fn part(
        &mut self,
        b: &mut String,
        place: &str,
        t: &Type,
        node: &J,
        defs: &J,
        name: &str,
        at: At,
    ) -> Result<(), Error> {
        if !self.holds(t, &mut Vec::new()) {
            return Ok(());
        }
        let f = self.walk(t, node, defs, name)?;
        let [x, r, w, p, q, n, s] = ["x", "r", "w", "p", "q", "n", "s"].map(|n| {
            // Two parts of one block have names of their own.
            self.names.fresh(&format!("__{n}"), 1)
        });
        // A name is passed as it is, since a binding of it would take the value.
        let x = match place.contains(['.', '[']) {
            true => {
                let _ = writeln!(b, "  let {x}: {} = {place}", type_text(t));
                x.as_str()
            }
            false => place,
        };
        let _ = write!(
            b,
            "  let {r}: {FOUND} = {f}(let {x})\n  match {r} {{\n   None => {{\n   }}\n   \
             Some {{ value: {w} }} => {{\n    let {p}: Str = {w}._0\n"
        );
        let step = match at {
            At::Here => quoted(""),
            At::Step(step) => quoted(&step),
            At::Key => {
                let _ = write!(
                    b,
                    "    let {s}k: Str = e._0\n    let {s}: Str = std.text.concat(let \".\", let {s}k)\n"
                );
                s
            }
            At::Index(more) => {
                let end = quoted(&format!("]{more}"));
                let _ = write!(
                    b,
                    "    let {s}i: Str = std.fmt.show[i64](let i)\n    let {s}o: Str = std.text.concat(let \"[\", let {s}i)\n    \
                     let {s}: Str = std.text.concat(let {s}o, let {end})\n"
                );
                s
            }
        };
        let _ = write!(
            b,
            "    let {q}: Str = std.text.concat(let {step}, let {p})\n    let {n}: Str = copy {w}._1\n    \
             let {q}b: Tuple(Str, Str) = ({q}, {n})\n    let {q}r: {FOUND} = Some {{ value: {q}b }}\n    \
             ret {q}r\n   }}\n  }}\n"
        );
        Ok(())
    }

    /// The items of the functions made.
    pub(super) fn decoder_items(&self) -> Result<Vec<Item>, Error> {
        if self.decoders.text.is_empty() {
            return Ok(Vec::new());
        }
        let text = format!("module decoders\n\n{}", self.decoders.text);
        match yan_core::parse("decoders.yir", &text) {
            (Some(m), d) if d.is_empty() => Ok(m.items),
            (_, d) => Err(Error::Unsupported(format!(
                "the check of a decoder does not parse: {d:?}\n{text}"
            ))),
        }
    }
}

/// How a part is reached from the value it is in.
enum At {
    /// It stands for the value.
    Here,
    /// By this step.
    Step(String),
    /// As element `i`, or a part of it by a further step.
    Index(&'static str),
    /// At the key of entry `e`.
    Key,
}
