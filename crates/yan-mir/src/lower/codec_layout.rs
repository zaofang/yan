//! Check the native layout of a typed JSON or CSV call before its schema can direct a slot
//! read or write (17.4). Wire metadata such as field names on the wire has no native slots.
use super::*;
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
}
