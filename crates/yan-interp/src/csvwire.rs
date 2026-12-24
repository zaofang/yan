//! `csv.parse[T]` and `csv.dump[T]` over `derive(Wire)` rows (17.3, R878 to R880). The
//! elaborator passes the row type's schema as JSON; see `yan-elab/src/csvwire.rs` for its shape.

use serde_json::Value as S;
use yan_rt::csv::{self, Cell, Reason as Kernel};
use yan_rt::json::{self, Json};
use yan_rt::wire::Limits;

use super::bind::{Bind, bad_args};
use super::native::opt;
use super::{Value, panic};
use Value::*;

enum Why {
    Syntax(String),
    Header(String),
    Mismatch(String, String),
    Missing(String),
    Unknown(String),
    Invalid(String),
    Limit,
    /// The decoded rows would exceed the VM's remaining heap allowance.
    Heap,
}

/// A failure at byte offset `at`, in data row `row` (0 is the header) and column `column`.
struct Fail {
    at: usize,
    row: usize,
    column: String,
    why: Why,
}

type D<T> = Result<T, Fail>;

/// Charge `count` items of `width` bytes against the decode allowance before allocating them.
fn charge(left: &mut usize, count: usize, width: usize, at: usize, row: usize) -> D<()> {
    crate::value_storage::take(left, count, width).map_err(|_| Fail {
        at,
        row,
        column: String::new(),
        why: Why::Heap,
    })
}

/// The heap a decoded `Str` of `n` bytes takes: its text and the `Rc` counts.
fn str_bytes(n: usize) -> usize {
    n.saturating_add(2 * std::mem::size_of::<usize>())
}

fn data(name: &str, fields: Vec<(&str, Value)>) -> Value {
    Data {
        name: name.into(),
        fields: fields.into_iter().map(|(k, v)| (k.into(), v)).collect(),
    }
}

fn text(s: &str) -> Value {
    Str(s.into())
}

/// The column or tag value a field or variant has on the wire.
fn name(f: &S) -> &str {
    f["w"].as_str().or_else(|| f["n"].as_str()).unwrap_or("")
}

/// The name a field or variant has in Yan.
fn own(f: &S) -> &str {
    f["n"].as_str().unwrap_or("")
}

/// How a cell reads in a mismatch message.
fn found(c: &Cell) -> String {
    if c.text.is_empty() && !c.quoted {
        "empty".into()
    } else if matches!(c.text.as_str(), "true" | "false") {
        "bool".into()
    } else if c.text.parse::<i64>().is_ok() {
        "int".into()
    } else if c.text.parse::<f64>().is_ok() {
        "float".into()
    } else {
        "str".into()
    }
}

fn expected(t: &S) -> String {
    match t {
        S::String(s) => s.clone(),
        S::Object(o) => match o.iter().next() {
            Some((k, v)) if k == "opt" => expected(v),
            Some((_, v)) => v
                .as_array()
                .map(|vs| vs.iter().map(name).collect::<Vec<_>>().join("|"))
                .unwrap_or_default(),
            None => String::new(),
        },
        _ => String::new(),
    }
}

struct Cx<'a> {
    def: &'a S,
}

impl Cx<'_> {
    /// The tag column of a sum, `@wire(tag: ...)` or `tag` (R886).
    fn tag(&self) -> &str {
        self.def["tag"].as_str().unwrap_or("tag")
    }

    /// Whether the type has `@wire(unknown: "ignore")` (R886).
    fn ignores(&self) -> bool {
        self.def["unk"].as_bool().unwrap_or(false)
    }

    fn sum(&self) -> Option<&Vec<S>> {
        self.def["sum"].as_array()
    }

    /// The columns of the row type, in output order: the tag first for a sum, then each field
    /// name at its first appearance, with its type.
    fn columns(&self) -> Vec<(String, Option<&S>)> {
        let mut out = Vec::new();
        if let Some(vs) = self.sum() {
            out.push((self.tag().to_owned(), None));
            for f in vs
                .iter()
                .flat_map(|v| v["fs"].as_array().into_iter().flatten())
            {
                if !out.iter().any(|(n, _)| n == name(f)) {
                    out.push((name(f).to_owned(), Some(&f["t"])));
                }
            }
        } else {
            for f in self.def["rec"].as_array().into_iter().flatten() {
                out.push((name(f).to_owned(), Some(&f["t"])));
            }
        }
        out
    }

    fn cell(&self, t: &S, c: &Cell, row: usize, column: &str, left: &mut usize) -> D<Value> {
        let fail = |why| Fail {
            at: c.at,
            row,
            column: column.into(),
            why,
        };
        let bad = || fail(Why::Mismatch(expected(t), found(c)));
        Ok(match t {
            S::String(n) => match n.as_str() {
                "str" => {
                    charge(left, str_bytes(c.text.len()), 1, c.at, row)?;
                    text(&c.text)
                }
                "bool" => match c.text.as_str() {
                    "true" => Bool(true),
                    "false" => Bool(false),
                    _ => return Err(bad()),
                },
                "int" => match c.text.parse::<i64>() {
                    Ok(i) => Int(i128::from(i)),
                    Err(_) if is_integer(&c.text) => {
                        return Err(fail(Why::Invalid("integer out of range".into())));
                    }
                    Err(_) => return Err(bad()),
                },
                _ => match c.text.parse::<f64>() {
                    Ok(f) if f.is_finite() => Float(f),
                    _ => return Err(bad()),
                },
            },
            S::Object(o) => match o.iter().next().expect("a schema") {
                (k, _) if k == "opt" && c.text.is_empty() && !c.quoted => opt(None),
                (k, t) if k == "opt" => {
                    // `Some { value }`: its one field and the two names.
                    let some = std::mem::size_of::<(String, Value)>() + "Somevalue".len();
                    charge(left, some, 1, c.at, row)?;
                    opt(Some(self.cell(t, c, row, column, left)?))
                }
                (_, vs) => {
                    let vs = vs.as_array().expect("a schema");
                    match vs.iter().find(|v| name(v) == c.text) {
                        Some(v) => {
                            charge(left, own(v).len(), 1, c.at, row)?;
                            data(own(v), vec![])
                        }
                        None => {
                            return Err(fail(Why::Mismatch(expected(t), c.text.clone())));
                        }
                    }
                }
            },
            _ => return Err(bad()),
        })
    }

    /// The fields of `decl` read from `cells`, whose columns are `cols` (indexed by `names`).
    fn fields(
        &self,
        decl: &[S],
        cells: &[Cell],
        cols: &[(String, Option<usize>)],
        row: usize,
        at: usize,
        left: &mut usize,
    ) -> D<Vec<(String, Value)>> {
        charge(
            left,
            decl.len(),
            std::mem::size_of::<(String, Value)>(),
            at,
            row,
        )?;
        let mut out = Vec::with_capacity(decl.len());
        for f in decl {
            let n = name(f);
            charge(left, own(f).len(), 1, at, row)?;
            let v = match cols.iter().find(|(c, _)| c == n).and_then(|(_, i)| *i) {
                Some(i) => self.cell(&f["t"], &cells[i], row, n, left)?,
                None if f.get("d").is_some() => {
                    // A default is copied into every row that lacks its column: charge the
                    // copy before making it.
                    let d = &f["d"];
                    let text = match d {
                        S::Null => String::new(),
                        S::String(s) => {
                            charge(left, s.len(), 1, at, row)?;
                            s.clone()
                        }
                        d => {
                            let t = d.to_string();
                            charge(left, t.len(), 1, at, row)?;
                            t
                        }
                    };
                    // The decoded value keeps its own charge; the copy is dropped here, so
                    // its charge goes back to the allowance.
                    let copied = text.len();
                    let c = Cell {
                        text,
                        quoted: d.is_string(),
                        at,
                    };
                    let v = self.cell(&f["t"], &c, row, n, left)?;
                    drop(c);
                    *left += copied;
                    v
                }
                None if f["t"].get("opt").is_some() => opt(None),
                None => {
                    return Err(Fail {
                        at,
                        row,
                        column: n.into(),
                        why: Why::Missing(n.into()),
                    });
                }
            };
            out.push((own(f).to_owned(), v));
        }
        Ok(out)
    }

    fn row(
        &self,
        cells: &[Cell],
        cols: &[(String, Option<usize>)],
        row: usize,
        left: &mut usize,
    ) -> D<Value> {
        let at = cells.first().map_or(0, |c| c.at);
        let root = self.def["name"].as_str().unwrap_or("");
        let Some(vs) = self.sum() else {
            let decl = self.def["rec"].as_array().expect("a schema");
            charge(left, root.len(), 1, at, row)?;
            return Ok(data_owned(
                root,
                self.fields(decl, cells, cols, row, at, left)?,
            ));
        };
        let i = cols
            .iter()
            .find(|(c, _)| c == self.tag())
            .and_then(|(_, i)| *i)
            .expect("a tag column");
        let tag = &cells[i];
        let Some(v) = vs.iter().find(|v| name(v) == tag.text) else {
            let names = vs.iter().map(name).collect::<Vec<_>>().join("|");
            return Err(Fail {
                at: tag.at,
                row,
                column: self.tag().into(),
                why: Why::Mismatch(names, tag.text.clone()),
            });
        };
        let decl = v["fs"].as_array().expect("a schema");
        for (c, i) in cols {
            if let Some(i) = i
                && c != self.tag()
                && !decl.iter().any(|f| name(f) == c)
                && !cells[*i].text.is_empty()
            {
                return Err(Fail {
                    at: cells[*i].at,
                    row,
                    column: c.clone(),
                    why: Why::Invalid(format!("`{}` has no field `{c}`", name(v))),
                });
            }
        }
        charge(left, own(v).len(), 1, at, row)?;
        Ok(data_owned(
            own(v),
            self.fields(decl, cells, cols, row, at, left)?,
        ))
    }

    /// Decode `rows` within `left` bytes of heap for the decoded values.
    fn decode(&self, rows: &[Vec<Cell>], left: &mut usize) -> D<Value> {
        let header = &rows[0];
        let known = self.columns();
        let mut cols: Vec<(String, Option<usize>)> =
            known.iter().map(|(n, _)| (n.clone(), None)).collect();
        for (i, h) in header.iter().enumerate() {
            let fail = |why| Fail {
                at: h.at,
                row: 0,
                column: h.text.clone(),
                why,
            };
            let Some(slot) = cols.iter_mut().find(|(n, _)| *n == h.text) else {
                if self.ignores() {
                    continue;
                }
                return Err(fail(Why::Unknown(h.text.clone())));
            };
            if slot.1.replace(i).is_some() {
                return Err(fail(Why::Header(format!("duplicate column {:?}", h.text))));
            }
        }
        let at = header[0].at;
        // A record's absent columns are checked once, here; a sum's per row, by its variant.
        for f in self.def["rec"].as_array().into_iter().flatten() {
            let absent = cols.iter().any(|(n, i)| n == name(f) && i.is_none());
            if absent && f.get("d").is_none() && f["t"].get("opt").is_none() {
                return Err(Fail {
                    at,
                    row: 0,
                    column: name(f).into(),
                    why: Why::Missing(name(f).into()),
                });
            }
        }
        if self.sum().is_some() && cols[0].1.is_none() {
            return Err(Fail {
                at,
                row: 0,
                column: self.tag().into(),
                why: Why::Missing(self.tag().into()),
            });
        }
        let records = rows.len() - 1;
        charge(left, records, std::mem::size_of::<Value>(), at, 0)?;
        let mut out = Vec::with_capacity(records);
        for (r, cells) in rows.iter().enumerate().skip(1) {
            out.push(self.row(cells, &cols, r, left)?);
        }
        Ok(List(out))
    }

    fn encode(&self, rows: &[Value], delim: char) -> Result<String, ()> {
        let columns = self.columns();
        let mut out = String::new();
        let line = |cells: &[(String, bool)], out: &mut String| {
            for (i, (f, force)) in cells.iter().enumerate() {
                if i > 0 {
                    out.push(delim);
                }
                csv::quote(f, delim, *force, out);
            }
            out.push('\n');
        };
        let header: Vec<_> = columns
            .iter()
            .map(|(n, _)| (n.clone(), n.is_empty()))
            .collect();
        line(&header, &mut out);
        for r in rows {
            let Data {
                name: variant,
                fields,
            } = r
            else {
                return Err(());
            };
            let (tag, decl) = match self.sum() {
                Some(vs) => {
                    let v = vs.iter().find(|v| own(v) == variant.as_str()).ok_or(())?;
                    (name(v), v["fs"].as_array().expect("a schema"))
                }
                None => ("", self.def["rec"].as_array().expect("a schema")),
            };
            let mut cells = Vec::new();
            for (c, _) in &columns {
                let cell = if c == self.tag() && self.sum().is_some() {
                    (tag.to_owned(), false)
                } else {
                    match decl.iter().position(|f| name(f) == c) {
                        Some(i) => self.encode_cell(&decl[i]["t"], &fields.get(i).ok_or(())?.1)?,
                        None => (String::new(), false),
                    }
                };
                cells.push(cell);
            }
            line(&cells, &mut out);
        }
        Ok(out)
    }

    /// The text of a cell and whether it must be quoted even if plain (an empty `str`).
    fn encode_cell(&self, t: &S, v: &Value) -> Result<(String, bool), ()> {
        Ok(match (t, v) {
            (S::String(n), _) => match (n.as_str(), v) {
                ("bool", Bool(b)) => (b.to_string(), false),
                ("int", Int(i)) => (i64::try_from(*i).map_err(|_| ())?.to_string(), false),
                ("float", Float(f)) if f.is_finite() => {
                    (json::dump(&Json::Float(*f), None).map_err(|_| ())?, false)
                }
                ("str", Str(s)) => (s.to_string(), s.is_empty()),
                _ => return Err(()),
            },
            (S::Object(o), Data { name: n, fields }) => {
                let (k, t) = o.iter().next().expect("a schema");
                match (k.as_str(), n.as_str(), fields.as_slice()) {
                    ("opt", "None", _) => (String::new(), false),
                    ("opt", _, [(_, x)]) => self.encode_cell(t, x)?,
                    ("enum", n, []) => {
                        let vs = t.as_array().expect("a schema");
                        let v = vs.iter().find(|v| own(v) == n).ok_or(())?;
                        (name(v).to_owned(), false)
                    }
                    _ => return Err(()),
                }
            }
            _ => return Err(()),
        })
    }
}

fn data_owned(n: &str, fields: Vec<(String, Value)>) -> Value {
    Data {
        name: n.into(),
        fields: fields.into_iter().map(|(n, v)| (n.into(), v)).collect(),
    }
}

fn is_integer(s: &str) -> bool {
    let d = s.strip_prefix(['+', '-']).unwrap_or(s);
    !d.is_empty() && d.bytes().all(|b| b.is_ascii_digit())
}

fn error(s: &str, f: Fail) -> Value {
    let (line, col) = csv::line_col(s, f.at);
    let reason = match f.why {
        Why::Syntax(m) => data("Syntax", vec![("msg", text(&m))]),
        Why::Header(m) => data("Header", vec![("msg", text(&m))]),
        Why::Mismatch(e, g) => data(
            "Mismatch",
            vec![("expected", text(&e)), ("found", text(&g))],
        ),
        Why::Missing(n) => data("Missing", vec![("field", text(&n))]),
        Why::Unknown(n) => data("Unknown", vec![("field", text(&n))]),
        Why::Invalid(m) => data("Invalid", vec![("msg", text(&m))]),
        Why::Limit => data("Limit", vec![]),
        Why::Heap => unreachable!("a heap stop is not a CsvError"),
    };
    data(
        &crate::std_origin::name("csv", "CsvError"),
        vec![
            ("line", Int(line as i128)),
            ("col", Int(col as i128)),
            ("row", Int(f.row as i128)),
            ("column", text(&f.column)),
            ("reason", reason),
        ],
    )
}

/// `line L, col C: reason` (R880).
pub(super) fn show_error(fields: &[(super::Sym, Value)]) -> String {
    let [
        (_, Int(line)),
        (_, Int(col)),
        _,
        _,
        (_, Data { name, fields: rf }),
    ] = fields
    else {
        unreachable!("a CsvError")
    };
    let reason = match (name.as_str(), rf.as_slice()) {
        ("Syntax" | "Header" | "Invalid", [(_, Str(m))]) => m.to_string(),
        ("Mismatch", [(_, Str(e)), (_, Str(f))]) => format!("expected {e}, found {f}"),
        ("Missing", [(_, Str(n))]) => format!("missing column {n:?}"),
        ("Unknown", [(_, Str(n))]) => format!("unknown column {n:?}"),
        _ => "input too large".into(),
    };
    format!("line {line}, col {col}: {reason}")
}

fn delimiter(d: &str) -> Option<char> {
    let mut cs = d.chars();
    cs.next().filter(|_| cs.next().is_none())
}

fn schema(s: &str) -> S {
    let mut sc: S = serde_json::from_str(s).expect("the elaborator's schema");
    sc["def"]["name"] = sc["root"].clone();
    sc
}

fn parse(src: &str, delim: &str, sc: &str, heap: usize) -> crate::R<Result<Value, Value>> {
    let sc = schema(sc);
    let cx = Cx { def: &sc["def"] };
    let lim = Limits::default();
    let top = |why| {
        error(
            src,
            Fail {
                at: 0,
                row: 0,
                column: String::new(),
                why,
            },
        )
    };
    let Some(d) = delimiter(delim).filter(|c| !matches!(c, '"' | '\r' | '\n')) else {
        return Ok(Err(top(Why::Syntax(
            "the delimiter is one character other than a quote or a line break".into(),
        ))));
    };
    if src.len() > lim.bytes {
        return Ok(Err(top(Why::Limit)));
    }
    // Leave room for growth within the parser's String and Vec buffers. The wire's
    // input and collection limits still apply independently to the document.
    let storage = csv::wire_storage_bound(src.len()).min(heap / 4);
    let rows = match csv::parse_cells_with_storage(src, d, lim.len, storage) {
        Ok(rows) => rows,
        Err(e) => {
            let why = match e.reason {
                Kernel::Storage => return Err(crate::Stop::Limit("heap")),
                Kernel::Limit => return Ok(Err(top(Why::Limit))),
                Kernel::Syntax(m) => Why::Syntax(m.into()),
                Kernel::Ragged { expected, found } => {
                    Why::Syntax(format!("row has {found} fields, expected {expected}"))
                }
                Kernel::Delimiter => Why::Syntax("invalid delimiter".into()),
            };
            return Ok(Err(error(
                src,
                Fail {
                    at: e.at,
                    row: e.row,
                    column: String::new(),
                    why,
                },
            )));
        }
    };
    if rows.is_empty() {
        return Ok(Err(top(Why::Header("missing header".into()))));
    }

    // The decoded values share the heap with the parsed cells, which stay live until decoding
    // ends.
    let cells = rows.iter().fold(
        rows.capacity()
            .saturating_mul(std::mem::size_of::<Vec<Cell>>()),
        |n, row| {
            row.iter().fold(
                n.saturating_add(row.capacity().saturating_mul(std::mem::size_of::<Cell>())),
                |n, c| n.saturating_add(c.text.capacity()),
            )
        },
    );
    let mut left = heap.saturating_sub(cells);
    match cx.decode(&rows, &mut left) {
        Ok(v) => Ok(Ok(v)),
        Err(Fail { why: Why::Heap, .. }) => Err(crate::Stop::Limit("heap")),
        Err(f) => Ok(Err(error(src, f))),
    }
}

#[cfg(test)]
#[test]
fn csv_input_bytes_and_vm_heap_are_separate_limits() {
    let input = "a\n".to_owned() + &"x\n".repeat(300_000);
    let schema = r#"{"root":"P","def":{"rec":[{"n":"a","t":"str"}]}}"#;
    assert!(matches!(
        parse(&input, ",", schema, 16 << 20),
        Err(crate::Stop::Limit("heap"))
    ));
    assert!(
        matches!(parse(&input, ",", schema, usize::MAX), Ok(Ok(List(rows))) if rows.len() == 300_000)
    );
}

#[cfg(test)]
#[test]
fn csv_defaults_are_charged_before_they_are_copied() {
    // A small input whose rows each copy a large default must stop at the heap allowance
    // instead of building the copies first.
    let input = "a\n".to_owned() + &"x\n".repeat(1_000);
    let big = "y".repeat(64 << 10);
    let schema = |d: &str| {
        format!(
            r#"{{"root":"P","def":{{"rec":[{{"n":"a","t":"str"}},{{"n":"b","t":"str","d":"{d}"}}]}}}}"#
        )
    };
    assert!(matches!(
        parse(&input, ",", &schema(&big), 8 << 20),
        Err(crate::Stop::Limit("heap"))
    ));
    let Ok(Ok(List(rows))) = parse(&input, ",", &schema("zz"), 8 << 20) else {
        panic!("a small default fits")
    };
    assert_eq!(rows.len(), 1_000);
    let Data { fields, .. } = &rows[0] else {
        panic!("a record")
    };
    assert!(matches!(&fields[1], (n, Str(s)) if n == "b" && &**s == "zz"));
}

#[cfg(test)]
#[test]
fn a_dropped_default_copy_returns_its_charge() {
    // 1,000 rows each keep a 4 KiB default: about 4 MiB live. Charging the dropped copy too
    // would need about 8 MiB.
    let input = "a\n".to_owned() + &"x\n".repeat(1_000);
    let d = "y".repeat(4 << 10);
    let schema = format!(
        r#"{{"root":"P","def":{{"rec":[{{"n":"a","t":"str"}},{{"n":"b","t":"str","d":"{d}"}}]}}}}"#
    );
    let Ok(Ok(List(rows))) = parse(&input, ",", &schema, 6 << 20) else {
        panic!("the live rows fit the allowance")
    };
    assert_eq!(rows.len(), 1_000);
}

pub(super) static BINDS: &[(yan_std::registry::Id, Bind)] = &[
    (
        yan_std::registry::id::STD_CSV_PARSE,
        Bind::CapFallible(|it, a| {
            let [Str(src), Str(d), Str(sc)] = a else {
                return bad_args(yan_std::registry::id::STD_CSV_PARSE);
            };
            parse(src, d, sc, it.remaining_heap())
        }),
    ),
    (
        yan_std::registry::id::STD_CSV_DUMP,
        Bind::Plain(|a| {
            let [List(rows), Str(d), Str(sc)] = a else {
                return bad_args(yan_std::registry::id::STD_CSV_DUMP);
            };
            let sc = schema(sc);
            let cx = Cx { def: &sc["def"] };
            let Some(d) = delimiter(d).filter(|c| !matches!(c, '"' | '\r' | '\n')) else {
                return panic("value");
            };
            match cx.encode(rows, d) {
                Ok(s) => Ok(Str(s.into())),
                Err(()) => panic("value"),
            }
        }),
    ),
];
