//! Native std functions over interpreter values, bound by registry id (R474, R475, R561).

use std::mem;
use std::rc::Rc;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::Zero;
use yan_rt::text;
use yan_std::registry::id::*;

use super::bind::{Bind, bad_args};
use super::{Key, R, Value, data, panic};
use Value::*;

pub(crate) fn some(v: Value) -> Value {
    data("Some", "value", v)
}

pub(crate) fn none() -> Value {
    Value::Data {
        name: "None".into(),
        fields: Vec::new(),
    }
}

pub(super) fn opt(v: Option<Value>) -> Value {
    v.map_or_else(none, some)
}

/// The `int` an `int | None` holds, `None` for `None`.
pub(super) fn opt_int(v: &Value) -> Option<i128> {
    match v {
        Value::Data { fields, .. } => match fields.first() {
            Some((_, Value::Int(i))) => Some(*i),
            _ => None,
        },
        _ => None,
    }
}

fn take(v: &mut Value) -> Value {
    mem::replace(v, Value::Unit)
}

fn str_list<'a>(xs: impl Iterator<Item = &'a str>) -> Value {
    Value::List(xs.map(|s| Value::Str(s.into())).collect())
}

macro_rules! plain {
    ($id:ident, |$a:ident| { $($pat:pat => $e:expr),+ $(,)? }) => {
        (
            $id,
            Bind::Plain(|$a| {
                Ok(match &mut *$a {
                    $($pat => $e,)+
                    #[allow(unreachable_patterns)]
                    _ => return bad_args($id),
                })
            }),
        )
    };
}

macro_rules! fallible {
    ($id:ident, |$a:ident| { $($pat:pat => $e:expr),+ $(,)? }) => {
        (
            $id,
            Bind::Fallible(|$a| {
                Ok(match $a {
                    $($pat => $e,)+
                    #[allow(unreachable_patterns)]
                    _ => return bad_args($id),
                })
            }),
        )
    };
}

pub(super) static BINDS: &[(yan_std::registry::Id, Bind)] = &[
    (
        STD_FS_READ,
        Bind::CapFallible(|it, a| match a {
            [h, Str(path)] => Ok(fs_read(h, path, it.test, None)),
            _ => bad_args(STD_FS_READ),
        }),
    ),
    (
        STD_FS_LIST_DIR,
        Bind::CapFallible(|it, a| match a {
            [h, Str(path)] => Ok(fs_list_dir(h, path, it.test)),
            _ => bad_args(STD_FS_LIST_DIR),
        }),
    ),
    (
        STD_FS_READ_DIR,
        Bind::CapFallible(|it, a| match a {
            [h, Str(path)] => Ok(fs_read_dir(h, path, it.test)),
            _ => bad_args(STD_FS_READ_DIR),
        }),
    ),
    (
        STD_FS_READ_OS,
        Bind::CapFallible(|it, a| match a {
            [h, os] => match os_bytes(os) {
                Some(path) => Ok(fs_op(h, &path, it.test, None, FsOp::Read)),
                None => bad_args(STD_FS_READ_OS),
            },
            _ => bad_args(STD_FS_READ_OS),
        }),
    ),
    (
        STD_FS_ONLY,
        Bind::Plain(|a| match a {
            [h, read, write] => Ok(crate::record::host(
                "OnlyFs",
                vec![
                    ("inner".into(), h.clone()),
                    ("read".into(), read.clone()),
                    ("write".into(), write.clone()),
                ],
            )),
            _ => bad_args(STD_FS_ONLY),
        }),
    ),
    (
        STD_FS_SUB,
        Bind::Plain(|a| match a {
            [h, dir] => Ok(crate::record::host(
                "SubFs",
                vec![("inner".into(), h.clone()), ("dir".into(), dir.clone())],
            )),
            _ => bad_args(STD_FS_SUB),
        }),
    ),
    fallible!(STD_ERROR_CONTEXT, |a| {
        [Data { name, fields }, Str(msg)] => match (name.as_str(), &fields[..]) {
            ("Ok", [(_, v)]) => Ok(v.clone()),
            (_, [(_, e)]) => {
                let Data { name, mut fields } = wrap(e) else {
                    unreachable!("wrap builds a record")
                };
                if let (_, List(chain)) = &mut fields[1] {
                    chain.insert(0, Str(msg.clone()));
                }
                Err(Data { name, fields })
            }
            _ => return bad_args(STD_ERROR_CONTEXT),
        },
    }),
    fallible!(STD_ERROR_WRAP, |a| { [e] => Ok(wrap(e)) }),
    fallible!(STD_REGEX_COMPILE, |a| { [Str(p)] => super::regex::compile(p) }),
    fallible!(STD_I18N_LOCALE, |a| {
        [Str(t)] => match yan_std::locale::canonical(t) {
            Ok(c) => Ok(Str(c.into())),
            Err(reason) => Err(Data {
                name: crate::std_origin::name("i18n", "LocaleError"),
                fields: vec![("tag".into(), Str(t.clone())), ("reason".into(), Str(reason.into()))],
            }),
        },
    }),
    plain!(STD_DICT_NEW, |a| { [] => Dict(Default::default()) }),
    plain!(STD_DICT_INSERT, |a| {
        [Dict(d), k, v] => {
            d.insert(Key(take(k)), take(v));
            Unit
        }
    }),
    plain!(STD_DICT_INDEX, |a| {
        [Dict(d), k, Str(ty)] => match d.get(&Key(k.clone())) {
            Some(v) => v.clone(),
            None => return crate::missing_key_panic(k, ty, false),
        }
    }),
    plain!(STD_DICT_GET, |a| { [Dict(d), k] => opt(d.get(&Key(k.clone())).cloned()) }),
    plain!(STD_DICT_CONTAINS_KEY, |a| { [Dict(d), k] => Bool(d.contains_key(&Key(k.clone()))) }),
    plain!(STD_DICT_LEN, |a| { [Dict(d)] => Int(d.len() as i128) }),
    plain!(STD_DICT_REMOVE, |a| { [Dict(d), k] => opt(d.shift_remove(&Key(k.clone()))) }),
    plain!(STD_DICT_SETDEFAULT, |a| {
        [Dict(d), k, v] => d.entry(Key(take(k))).or_insert_with(|| take(v)).clone()
    }),
    plain!(STD_DICT_ITEMS, |a| {
        [Dict(d)] => List(
            d.iter()
                .map(|(k, v)| Tuple(vec![k.0.clone(), v.clone()]))
                .collect(),
        )
    }),
    plain!(STD_DICT_KEYS, |a| { [Dict(d)] => List(d.keys().map(|k| k.0.clone()).collect()) }),
    plain!(STD_DICT_VALUES, |a| { [Dict(d)] => List(d.values().cloned().collect()) }),
    plain!(STD_SET_NEW, |a| { [] => Set(Default::default()) }),
    plain!(STD_SET_ADD, |a| {
        [Set(s), x] => {
            s.insert(Key(take(x)));
            Unit
        }
    }),
    plain!(STD_SET_DISCARD, |a| {
        [Set(s), x] => {
            s.shift_remove(&Key(x.clone()));
            Unit
        }
    }),
    plain!(STD_SET_CONTAINS, |a| { [Set(s), x] => Bool(s.contains(&Key(x.clone()))) }),
    plain!(STD_SET_LEN, |a| { [Set(s)] => Int(s.len() as i128) }),
    plain!(STD_SET_UNION, |a| { [Set(x), Set(y)] => Set(x.union(y).cloned().collect()) }),
    plain!(STD_SET_INTERSECTION, |a| {
        [Set(x), Set(y)] => Set(x.intersection(y).cloned().collect())
    }),
    plain!(STD_LIST_INDEX, |a| {
        [List(xs), v] => opt(xs.iter().position(|x| x == v).map(|i| Int(i as i128)))
    }),
    plain!(STD_LIST_GET, |a| {
        [List(xs), Int(i)] => opt(usize::try_from(*i).ok().and_then(|i| xs.get(i)).cloned())
    }),
    plain!(STD_TEXT_SPLITLINES, |a| { [Str(s)] => str_list(text::splitlines(s)) }),
    plain!(STD_TEXT_PIECE_FROM, |a| {
        [Str(s), Str(sep), Int(how), Int(end)] => {
            Int(text::piece_from(s, text::Parts::of(*how as i64, sep), *end as i64).into())
        }
    }),
    plain!(STD_TEXT_PIECE_TO, |a| {
        [Str(s), Str(sep), Int(how), Int(start)] => {
            Int(text::piece_to(s, text::Parts::of(*how as i64, sep), *start as i64).into())
        }
    }),
    plain!(STD_TEXT_PIECE, |a| {
        [Str(s), Int(start), Int(end)] => Str(text::piece(s, *start as i64, *end as i64).into())
    }),
    plain!(STD_TEXT_PARTITION, |a| {
        [Str(s), Str(sep)] => {
            let (x, m, y) = text::partition(s, sep);
            Tuple(vec![Str(x.into()), Str(m.into()), Str(y.into())])
        }
    }),
    plain!(STD_TEXT_PARSE_INT, |a| { [Str(s)] => opt(text::parse_int(s).map(Int)) }),
    plain!(STD_TEXT_PARSE_FLOAT, |a| { [Str(s)] => opt(text::parse_float(s).map(Float)) }),
    plain!(STD_TEXT_PARSE_HEX_FLOAT, |a| {
        [Str(s)] => opt(text::parse_hex_float(s).map(Float))
    }),
    plain!(STD_NUM_HEX, |a| { [Float(x)] => Str(yan_rt::fmt::float_hex(*x).into()) }),
    plain!(STD_PRELUDE_LIST, |a| { [List(xs)] => List(mem::take(xs)) }),
    // `range(stop)` and `range(start, stop)`: with `stop` `None`, the one bound is the stop.
    plain!(STD_PRELUDE_RANGE, |a| {
        [Int(n)] => List((0..*n).map(Int).collect()),
        [Int(x), stop] => match opt_int(stop) {
            Some(y) => List((*x..y).map(Int).collect()),
            None => List((0..*x).map(Int).collect()),
        },
    }),
    plain!(STD_PRELUDE_BIGINT, |a| { [Int(i)] => BigInt((*i).into()) }),
    plain!(STD_TEST_FAKE_FS, |a| {
        [Dict(files), Dict(os_files)] => fake_fs(mem::take(files), mem::take(os_files))
    }),
];

/// `e` as an `Error`: itself when it is one, else its shown text with no context.
fn wrap(e: &Value) -> Value {
    match e {
        Value::Data { name, .. } if crate::std_origin::is(name, "error", "Error") => e.clone(),
        _ => Value::Data {
            name: crate::std_origin::name("error", "Error"),
            fields: vec![
                (
                    "message".into(),
                    Value::Str(super::prelude::show(e, false).into()),
                ),
                ("context".into(), Value::List(Vec::new())),
            ],
        },
    }
}

type Files = indexmap::IndexMap<Key, Value, std::hash::BuildHasherDefault<super::Fnv>>;

/// The `bytes` of an `OsStr` value.
fn os_bytes(v: &Value) -> Option<Rc<[u8]>> {
    match v {
        Data { name, fields } if crate::std_origin::is(name, "encoding", "OsStr") => {
            match &fields[..] {
                [(_, Bytes(b))] => Some(b.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// An `OsStr` of `b`.
fn os_str(b: Vec<u8>) -> Value {
    data(
        &crate::std_origin::name("encoding", "OsStr"),
        "bytes",
        Bytes(b.into()),
    )
}

/// The `fake_fs(files, os_files)` handler: its file map, keyed by each name's platform bytes. A
/// name in both holds its `os_files` content.
fn fake_fs(files: Files, os_files: Files) -> Value {
    let text = |k: Key| match k.0 {
        Str(s) => Some(Rc::from(s.as_bytes())),
        k => os_bytes(&k),
    };
    let mut map = Files::default();
    for (k, v) in files.into_iter().chain(os_files) {
        if let Some(name) = text(k) {
            map.insert(Key(Bytes(name)), v);
        }
    }
    crate::record::host(FAKE_FS, vec![("files".into(), Dict(map))])
}

/// The test handler set's file system (7.3): empty and in memory, `fake_fs({})`, so an operation
/// on any path fails as on every empty `fake_fs` (R1144, R1145).
pub(crate) fn test_default_fs() -> Value {
    fake_fs(Files::default(), Files::default())
}

/// The `fake_fs` handler: its file map, keyed by each name's platform bytes, and its identity.
pub(crate) const FAKE_FS: &str = "FakeFs";

/// `fs.only` and `fs.sub` resolve paths beneath their grants, never above them (R674).
///
/// `trusted` is how many leading components of `path` are the outermost grant root. A host read
/// under a grant opens everything after it without following symlinks.
fn fs_read(h: &Value, path: &str, test: bool, trusted: Option<usize>) -> Result<Value, Value> {
    fs_op(h, path.as_bytes(), test, trusted, FsOp::Read)
}

/// `fs.list_dir`: the entry names, sorted and joined onto `path` (R1109).
fn fs_list_dir(h: &Value, path: &str, test: bool) -> Result<Value, Value> {
    let List(names) = fs_op(h, path.as_bytes(), test, None, FsOp::List)? else {
        unreachable!("a listing is a list")
    };
    let names = names
        .iter()
        .map(|n| match n {
            Str(n) => n.to_string(),
            _ => unreachable!("an entry name is a str"),
        })
        .collect();
    let entries = yan_rt::abi::list_entries(path, names);
    Ok(List(entries.into_iter().map(|e| Path(e.into())).collect()))
}

/// `fs.read_dir`: every entry as a `DirEntry` of its name and path, sorted by name in byte order.
fn fs_read_dir(h: &Value, path: &str, test: bool) -> Result<Value, Value> {
    let List(names) = fs_op(h, path.as_bytes(), test, None, FsOp::Names)? else {
        unreachable!("a listing is a list")
    };
    let names = names
        .iter()
        .map(|n| match n {
            Bytes(n) => n.to_vec(),
            _ => unreachable!("an entry name is bytes"),
        })
        .collect();
    let entries = yan_rt::abi::dir_entries(path.as_bytes(), names);
    Ok(List(
        entries
            .into_iter()
            .map(|(n, p)| Data {
                name: crate::std_origin::name("fs", "DirEntry"),
                fields: vec![("name_os".into(), os_str(n)), ("path_os".into(), os_str(p))],
            })
            .collect(),
    ))
}

#[derive(Clone, Copy)]
enum FsOp {
    Read,
    /// `list_dir`: entry names as `str`, failing `NotUnicode` on one that is not UTF-8 (R591).
    List,
    /// `read_dir`: entry names as `bytes`.
    Names,
}

/// The outcome of `op` once the host or a fake listed `names`.
fn listed(op: FsOp, names: Vec<Vec<u8>>) -> Result<Value, String> {
    Ok(match op {
        FsOp::List => List(
            yan_rt::abi::utf8_names(names)?
                .into_iter()
                .map(|n| Str(n.into()))
                .collect(),
        ),
        _ => List(names.into_iter().map(|n| Bytes(n.into())).collect()),
    })
}

/// A read yields the file's text; a listing the unsorted entry names of the directory. `path` is
/// a platform string's bytes: a `str` path is its UTF-8.
fn fs_op(
    h: &Value,
    path: &[u8],
    test: bool,
    trusted: Option<usize>,
    op: FsOp,
) -> Result<Value, Value> {
    use yan_rt::fshandler::lexical;
    let denied = || fs_error(path, "not granted");
    let written = |p: &'_ [u8]| -> Vec<Vec<u8>> {
        p.split(|b| *b == b'/')
            .filter(|c| !matches!(*c, b"" | b"."))
            .map(<[u8]>::to_vec)
            .collect()
    };
    match h {
        Data { name, fields } if name == FAKE_FS => fs_op(&fields[0].1, path, test, trusted, op),
        Dict(files) => match op {
            FsOp::Read => files
                .get(&Key(Bytes(path.into())))
                .cloned()
                .ok_or_else(|| fs_error(path, "not found")),
            FsOp::List | FsOp::Names => {
                let keys = files.keys().filter_map(|k| match &k.0 {
                    Bytes(k) => Some(&**k),
                    _ => None,
                });
                yan_rt::fshandler::fake_list(keys, path)
                    .and_then(|names| listed(op, names))
                    .map_err(|reason| fs_error(path, &reason))
            }
        },
        Data { name, fields } if name == "SubFs" => {
            let Str(dir) = &fields[1].1 else {
                unreachable!("fs.sub takes a str")
            };
            let rel = lexical(path).filter(|_| !path.starts_with(b"/"));
            let Some(rel) = rel else { return Err(denied()) };
            let dir = dir.as_bytes();
            let root: Vec<Vec<u8>> = match lexical(dir) {
                Some(r) => r.into_iter().map(<[u8]>::to_vec).collect(),
                None => written(dir),
            };
            let lead: &[u8] = if dir.starts_with(b"/") { b"/" } else { b"" };
            let parts: Vec<&[u8]> = root.iter().map(Vec::as_slice).chain(rel).collect();
            let joined = [lead, &parts.join(&b'/')].concat();
            fs_op(
                &fields[0].1,
                &joined,
                test,
                Some(yan_rt::beneath::grant_prefix(
                    trusted,
                    root.len(),
                    root.len(),
                )),
                op,
            )
        }
        Data { name, fields } if name == "OnlyFs" => {
            let List(grants) = &fields[1].1 else {
                unreachable!("fs.only takes a list")
            };
            let abs = path.starts_with(b"/");
            let Some(p) = lexical(path) else {
                return Err(denied());
            };
            let root = grants.iter().find_map(|g| match g {
                Str(g) if g.starts_with('/') == abs => {
                    lexical(g.as_bytes()).filter(|g| p.starts_with(g))
                }
                _ => None,
            });
            let Some(root) = root else {
                return Err(denied());
            };
            let lead: &[u8] = if abs { b"/" } else { b"" };
            let resolved = [lead, &p.join(&b'/')].concat();
            fs_op(
                &fields[0].1,
                &resolved,
                test,
                Some(yan_rt::beneath::grant_prefix(trusted, 0, root.len())),
                op,
            )
        }
        Cap(name) if name == "fs" && !test => match (op, trusted) {
            (FsOp::Read, Some(trusted)) => {
                let base = if path.starts_with(b"/") { "/" } else { "." };
                let comps = written(path);
                let comps: Vec<&[u8]> = comps.iter().map(Vec::as_slice).collect();
                yan_rt::beneath::read_confined(base, &comps, trusted).map(|s| Str(s.into()))
            }
            (FsOp::Read, None) => yan_rt::abi::fs_read_os(path).map(|s| Str(s.into())),
            (FsOp::List | FsOp::Names, Some(trusted)) => {
                let base = if path.starts_with(b"/") { "/" } else { "." };
                let comps = written(path);
                let comps: Vec<&[u8]> = comps.iter().map(Vec::as_slice).collect();
                yan_rt::beneath::list_confined(base, &comps, trusted).and_then(|n| listed(op, n))
            }
            (FsOp::List | FsOp::Names, None) => {
                yan_rt::abi::fs_names(path).and_then(|n| listed(op, n))
            }
        }
        .map_err(|reason| fs_error(path, &reason)),
        _ => Err(fs_error(path, "no host fs handler")),
    }
}

/// An `FsError` at `path`; a platform string that is not UTF-8 reads with U+FFFD in place of each
/// bad sequence.
fn fs_error(path: &[u8], reason: &str) -> Value {
    Value::Data {
        name: crate::std_origin::name("fs", "FsError"),
        fields: vec![
            (
                "path".into(),
                Value::Str(String::from_utf8_lossy(path).as_ref().into()),
            ),
            ("reason".into(), Value::Str(reason.into())),
        ],
    }
}

/// `<op>_bigint` intrinsics; floor division and modulo round toward negative infinity.
pub(super) fn bigint_op(op: &str, a: &BigInt, b: &BigInt) -> Option<R<Value>> {
    use Value::{BigInt as B, Bool};
    Some(Ok(match op {
        "add" => B(a + b),
        "sub" => B(a - b),
        "mul" => B(a * b),
        "floordiv" | "mod" if b.is_zero() => return Some(panic("div_zero")),
        "floordiv" => B(a.div_floor(b)),
        "mod" => B(a.mod_floor(b)),
        "eq" => Bool(a == b),
        "ne" => Bool(a != b),
        "lt" => Bool(a < b),
        "le" => Bool(a <= b),
        "gt" => Bool(a > b),
        "ge" => Bool(a >= b),
        _ => return None,
    }))
}

#[cfg(all(test, unix))]
mod nested_tests {
    use super::*;

    #[test]
    fn nested_only_preserves_both_roots() {
        let root = std::env::temp_dir().join(format!("yan-nested-fs-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let link = root.join("link");
        std::os::unix::fs::symlink(".", &link).unwrap();

        let only = |inner, dir: &std::path::Path| Data {
            name: "OnlyFs".into(),
            fields: vec![
                ("inner".into(), inner),
                ("read".into(), List(vec![Str(dir.to_str().unwrap().into())])),
            ],
        };
        let outer = only(only(Cap("fs".into()), &link), &root);
        assert_eq!(
            fs_op(
                &outer,
                link.as_os_str().as_encoded_bytes(),
                false,
                None,
                FsOp::Names
            ),
            Err(fs_error(link.as_os_str().as_encoded_bytes(), "not granted"))
        );
        std::fs::remove_dir_all(root).unwrap();
    }
}
