//! Check the native layout of a typed JSON or CSV call before its schema can direct a slot
//! read or write (17.4). Wire metadata such as field names on the wire has no native slots.
use super::*;
use crate::layout::Declared;
use std::collections::BTreeMap;
use yan_rt::json::Json;

fn member<'a>(obj: &'a Json, key: &str) -> Option<&'a Json> {
    let Json::Object(xs) = obj else { return None };
    xs.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn named(obj: &Json, k: &str, expected: &str) -> bool {
    matches!(member(obj,k), Some(Json::Str(n)) if n == expected)
}

fn zip<T>(v: Option<&Json>, want: &[T], f: impl std::ops::Fn((&Json, &T)) -> bool) -> bool {
    matches!(v, Some(Json::Array(xs)) if xs.len()==want.len() && xs.iter().zip(want).all(f))
}

struct Layout<'a> {
    schema: &'a Json,
    csv: bool,
}

impl Layout<'_> {
    fn fields(&self, fs: Option<&Json>, shapes: &[(String, Shape)]) -> bool {
        zip(fs, shapes, |(f, (n, s))| {
            named(f, "n", n) && member(f, "t").is_some_and(|t| self.ty(t, s))
        })
    }

    fn def(&self, d: &Json, s: &Shape) -> bool {
        match (member(d, "rec"), member(d, "sum"), s) {
            (Some(r), None, Shape::Rec(_, fs)) => self.fields(Some(r), fs),
            (None, Some(v), Shape::Sum(_, vs)) => zip(Some(v), vs, |(v, (n, fs))| {
                named(v, "n", n) && self.fields(member(v, "fs"), fs)
            }),
            _ => false,
        }
    }

    fn ty(&self, t: &Json, s: &Shape) -> bool {
        if let Json::Str(n) = t {
            return matches!(
                (n.as_str(), s),
                ("int", Shape::Scalar(I64))
                    | ("float", Shape::Scalar(Ty::F64))
                    | ("bool", Shape::Scalar(Ty::Bool))
                    | ("str", Shape::Str)
            ) || (!self.csv && n == "char" && *s == Shape::Char);
        }
        let Json::Object(o) = t else { return false };
        let [(k, v)] = o.as_slice() else { return false };
        match (k.as_str(), s) {
            ("opt", Shape::Sum(n, vs)) if n == "Option" => {
                matches!(vs.as_slice(), [(some,fs),(none,empty)] if some=="Some" && none=="None" && empty.is_empty() && fs.len()==1 && self.ty(v,&fs[0].1))
            }
            ("enum", Shape::Sum(_, vs)) if self.csv => zip(Some(v), vs, |(e, (n, fs))| {
                fs.is_empty() && named(e, "n", n)
            }),
            _ if self.csv => false,
            ("list", Shape::List(e)) | ("set", Shape::Set(e)) => self.ty(v, e),
            ("tuple", Shape::Tuple(ts)) => zip(Some(v), ts, |(v, t)| self.ty(v, t)),
            ("dict", Shape::Map(k, e)) => {
                matches!(v, Json::Array(xs) if matches!(xs.as_slice(), [a,b] if self.ty(a,k) && self.ty(b,e)))
            }
            ("named", Shape::Rec(n, _) | Shape::Sum(n, _)) => {
                matches!(v, Json::Str(name) if name==n && member(self.schema,"defs").and_then(|defs|member(defs,n)).is_some_and(|d|self.def(d,s)))
            }
            _ => false,
        }
    }

    fn matches(&self, s: &Shape) -> bool {
        if self.csv {
            matches!(s, Shape::Rec(n,_)|Shape::Sum(n,_) if named(self.schema,"root",n) && member(self.schema,"def").is_some_and(|d|self.def(d,s)))
        } else {
            member(self.schema, "root").is_some_and(|t| self.ty(t, s))
        }
    }
}

/// Adds to each list of a schema that [`Layout::matches`] its shape how it holds its elements.
struct Places<'a> {
    layouts: &'a Declared,
    defs: Option<&'a Json>,
    placed: BTreeMap<String, Json>,
}

fn part<'a>(obj: &'a mut Json, key: &str) -> Option<&'a mut Json> {
    let Json::Object(xs) = obj else { return None };
    xs.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
}

fn parts<'a>(obj: &'a mut Json, key: &str) -> impl Iterator<Item = &'a mut Json> {
    match part(obj, key) {
        Some(Json::Array(xs)) => xs.iter_mut(),
        _ => [].iter_mut(),
    }
}

/// Says in `obj` how a list holds an `e`, unless as an image.
fn place(layouts: &Declared, obj: &mut Json, e: &Shape) {
    let at = layouts.mem(e).elem;
    let Json::Object(o) = obj else { return };
    o.retain(|(k, _)| k != "at");
    if !at.is_image() {
        o.push(("at".into(), Json::Str(at.to_string())));
    }
}

impl Places<'_> {
    fn fields(&mut self, obj: &mut Json, key: &str, fs: &[(String, Shape)]) {
        for (f, (_, s)) in parts(obj, key).zip(fs) {
            if let Some(t) = part(f, "t") {
                self.ty(t, s);
            }
        }
    }

    fn def(&mut self, d: &mut Json, s: &Shape) {
        match s {
            Shape::Rec(_, fs) => self.fields(d, "rec", fs),
            Shape::Sum(_, vs) => {
                for (v, (_, fs)) in parts(d, "sum").zip(vs) {
                    self.fields(v, "fs", fs);
                }
            }
            _ => {}
        }
    }

    fn ty(&mut self, t: &mut Json, s: &Shape) {
        match s {
            Shape::List(e) | Shape::Set(e) => {
                for key in ["list", "set"] {
                    if let Some(t) = part(t, key) {
                        self.ty(t, e);
                    }
                }
                if matches!(s, Shape::List(_)) {
                    place(self.layouts, t, e);
                }
            }
            Shape::Tuple(ts) => (parts(t, "tuple").zip(ts)).for_each(|(t, s)| self.ty(t, s)),
            Shape::Map(k, v) => {
                (parts(t, "dict").zip([k, v])).for_each(|(t, s)| self.ty(t, s));
            }
            Shape::Rec(n, _) | Shape::Sum(n, _) => {
                if let (Some(t), Shape::Sum(_, vs)) = (part(t, "opt"), s) {
                    self.ty(t, &vs[0].1[0].1);
                } else if let Some(d) = self.defs.and_then(|ds| member(ds, n))
                    && !self.placed.contains_key(n)
                {
                    let mut d = d.clone();
                    self.placed.insert(n.clone(), Json::Null);
                    self.def(&mut d, s);
                    self.placed.insert(n.clone(), d);
                }
            }
            _ => {}
        }
    }
}

/// `schema` with the layouts of its lists.
fn placed(layouts: &Declared, mut schema: Json, s: &Shape, csv: bool) -> Json {
    let whole = schema.clone();
    let mut p = Places {
        layouts,
        defs: member(&whole, "defs"),
        placed: BTreeMap::new(),
    };
    if csv {
        if let Some(d) = part(&mut schema, "def") {
            place(layouts, d, s);
        }
        return schema;
    }
    if let Some(t) = part(&mut schema, "root") {
        p.ty(t, s);
    }
    if let Some(defs) = part(&mut schema, "defs") {
        for (n, d) in p.placed {
            *part(defs, &n).expect("a definition that was read") = d;
        }
    }
    schema
}

// Handwritten Core also supplies the error declaration. Its scalar header and every
// active reason payload must agree with the runtime, including for equal-width records.
fn error_layout(error: &Shape, csv: bool) -> bool {
    let Shape::Rec(_, fields) = error else {
        return false;
    };
    let Some(((_, Shape::Sum(_, reasons)), header)) = fields.split_last() else {
        return false;
    };
    let (ints, widths) = if csv {
        (3, yan_rt::csvslots::REASON_STRINGS)
    } else {
        (2, yan_rt::jsonslots::REASON_STRINGS)
    };
    header.len() == ints + usize::from(csv)
        && header[..ints].iter().all(|(_, s)| *s == Shape::Scalar(I64))
        && (!csv || header[ints].1 == Shape::Str)
        && reasons.len() == widths.len()
        && reasons
            .iter()
            .zip(widths)
            .all(|((_, fs), n)| fs.len() == *n && fs.iter().all(|(_, s)| *s == Shape::Str))
}

impl Fn<'_, '_> {
    /// The schema of a call that [`Self::checked_codec`] accepts, as the runtime reads it.
    pub(super) fn codec_schema(&mut self, c: &y::Call, schema: &y::Atom, csv: bool) -> R<Operand> {
        let (Some(shape), y::Atom::Lit(y::Literal::Str(text), _)) = (self.targ(c)?, schema) else {
            return unsupported("a codec without its type or a literal schema");
        };
        let schema = yan_rt::json::parse(text, 128).map_err(|_| "a schema that is not JSON")?;
        let schema = yan_rt::json::dump(&placed(&self.types.layouts, schema, &shape, csv), None);
        Ok(self.lit(&schema.map_err(|_| "a schema that does not print")?))
    }

    pub(super) fn checked_codec(
        &mut self,
        c: &y::Call,
        id: registry::Id,
        dst: Option<&Var>,
    ) -> R<()> {
        let csv = matches!(id, id::STD_CSV_DUMP | id::STD_CSV_PARSE);
        let parse = matches!(id, id::STD_CSV_PARSE | id::STD_JSON_PARSE);
        let invalid = || {
            format!(
                "schema or operands incompatible with compiled type in `{}`",
                c.path.join(".")
            )
        };
        let shape = self.targ(c)?.ok_or_else(invalid)?;
        let args = Self::value_args(c)?;
        let Some((_, y::Atom::Lit(y::Literal::Str(schema), _))) = args.last() else {
            return Err(invalid());
        };
        let schema = yan_rt::json::parse(schema, 128).map_err(|_| invalid())?;
        if !(Layout {
            schema: &schema,
            csv,
        })
        .matches(&shape)
        {
            return Err(invalid());
        }
        let value = if csv {
            Shape::List(Box::new(shape))
        } else {
            shape
        };
        let want = if parse { &Shape::Str } else { &value };
        let first = args.first().ok_or_else(invalid)?.1;
        if !matches!(
            (first, want),
            (y::Atom::Lit(y::Literal::Int(_), _), Shape::Scalar(Ty::F64))
        ) && !matches!(first,y::Atom::Name(n,_) if !self.names.contains_key(n) && want.variant(n).is_some_and(|(_,_,fs)| fs.is_empty()))
            && self.atom_any(first)?.1 != *want
        {
            return Err(invalid());
        }
        if csv && (args.len() != 3 || self.atom_any(args[1].1)?.1 != Shape::Str) {
            return Err(invalid());
        }
        if let Some(d) = dst {
            let output = if parse {
                let error = if csv {
                    self.std_named("csv", "CsvError")?
                } else {
                    self.std_named("json", "JsonError")?
                };
                if !error_layout(&error, csv) {
                    return Err(invalid());
                }
                result(value, error)
            } else {
                Shape::Str
            };
            if d.shape != output {
                return Err(invalid());
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn equal_width_does_not_make_codec_shapes_compatible() {
        let schema = yan_rt::json::parse(r#"{"root":{"list":"str"},"defs":{}}"#, 128).unwrap();
        let layout = Layout {
            schema: &schema,
            csv: false,
        };
        assert!(layout.matches(&Shape::List(Box::new(Shape::Str))));
        assert!(!layout.matches(&Shape::List(Box::new(Shape::Scalar(I64)))));
    }

    #[test]
    fn a_schema_says_how_its_lists_hold_elements_that_are_not_images() {
        let boolean = Shape::Scalar(Ty::Bool);
        let list = |s: &Shape| Shape::List(Box::new(s.clone()));
        let row = Shape::Rec(
            "R".into(),
            vec![
                ("a".into(), list(&boolean)),
                ("b".into(), list(&Shape::Str)),
            ],
        );
        let text = r#"{"root":{"list":{"named":"R"}},"defs":{"R":{"rec":[{"n":"a","t":{"list":"bool"}},{"n":"b","t":{"list":"str"}}]}}}"#;
        let schema = yan_rt::json::parse(text, 128).unwrap();
        let out = yan_rt::json::dump(
            &placed(&Declared::default(), schema, &list(&row), false),
            None,
        )
        .unwrap();
        assert_eq!(
            out,
            text.replace(r#""list":"bool""#, r#""list":"bool","at":"1 0u1""#)
        );
    }
}
