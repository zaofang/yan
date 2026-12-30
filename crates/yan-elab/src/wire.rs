//! `@derive(Wire)` (17.4): the schema of a record or sum that the std codecs and the actor
//! transport read through `yan_rt::wire`.

use std::collections::BTreeMap;

use yan_rt::wire::{Def, Schema, Schemas};

use crate::{Field, Globals, ty::Ty};

pub(crate) fn schema(
    g: &Globals,
    owner: &str,
    f: &Field,
    t: &Ty,
    todo: &mut Vec<Ty>,
) -> Result<Schema, String> {
    let mut sub = |t: &Ty| schema(g, owner, f, t, todo).map(Box::new);
    Ok(match t {
        Ty::Unit => Schema::Unit,
        Ty::Bool => Schema::Bool,
        Ty::Int => Schema::Int,
        Ty::Float => Schema::Float,
        Ty::Char => Schema::Char,
        Ty::Str => Schema::Str,
        Ty::Coll("bytes", _) => Schema::Bytes,
        Ty::List(e) => Schema::List(sub(e)?),
        Ty::Set(e) => Schema::Set(sub(e)?),
        Ty::Dict(k, v) => Schema::Dict(sub(k)?, sub(v)?),
        Ty::Option(e) => Schema::Option(sub(e)?),
        Ty::Tuple(ts) => Schema::Tuple(
            ts.iter()
                .map(|t| schema(g, owner, f, t, todo))
                .collect::<Result<_, _>>()?,
        ),
        Ty::Data(n) if g.wires.contains(n) => {
            todo.push(t.clone());
            Schema::Named(n.clone())
        }
        // A call through `Remote` carries a result and a failure union (R402).
        Ty::Result(..) | Ty::Union(_) => {
            todo.push(t.clone());
            Schema::Named(t.to_string())
        }
        Ty::Data(n) => {
            return Err(yan_diag::message(
                "wire.type_which_does",
                &[
                    ("owner", owner),
                    ("name", &f.name.to_string()),
                    ("n", &n.to_string()),
                ],
            ));
        }
        _ => {
            return Err(yan_diag::message(
                "wire.type_which_wire",
                &[
                    ("owner", owner),
                    ("name", &f.name.to_string()),
                    ("t", &t.to_string()),
                ],
            ));
        }
    })
}

/// The schemas for a value of type `root` crossing a node boundary (R402): the value is the
/// one field of the record `$`, so any `Wire` type, a result or a failure union can be a root.
pub(crate) fn schemas(g: &Globals, root: &Ty) -> Result<Schemas, String> {
    let one = |name: &str, ty: &Ty| Field {
        vis: Default::default(),
        name: name.into(),
        ty: ty.clone(),
        ty_span: Default::default(),
        default: None,
        wire: None,
        attrs: Vec::new(),
    };
    let at = one("value", root);
    let mut todo = Vec::new();
    let top = schema(
        g,
        &yan_diag::message("wire.remote_call", &[]),
        &at,
        root,
        &mut todo,
    )?;
    let mut defs = BTreeMap::new();
    while let Some(t) = todo.pop() {
        let n = t.to_string();
        if defs.contains_key(&n) {
            continue;
        }
        let mut fields = |owner: &str, fs: &[Field]| {
            fs.iter()
                .map(|f| Ok((f.name.clone(), schema(g, owner, f, &f.ty, &mut todo)?)))
                .collect::<Result<Vec<_>, String>>()
        };
        let def = match &t {
            Ty::Result(a, b) => Def::Sum(vec![
                ("Ok".into(), fields("Ok", &[one("value", a)])?),
                ("Err".into(), fields("Err", &[one("error", b)])?),
            ]),
            Ty::Union(ms) => {
                let mut out = Vec::new();
                for m in ms {
                    let Ty::Data(v) = m else {
                        return Err(yan_diag::message(
                            "wire.failure_class",
                            &[("m", &m.to_string())],
                        ));
                    };
                    let fs = g
                        .records
                        .get(v)
                        .or_else(|| {
                            g.sums
                                .values()
                                .flatten()
                                .find(|(n, _)| n == v)
                                .map(|(_, f)| f)
                        })
                        .ok_or_else(|| {
                            yan_diag::message("wire.failure_class_2", &[("v", &v.to_string())])
                        })?;
                    out.push((v.clone(), fields(v, fs)?));
                }
                Def::Sum(out)
            }
            _ if g.records.contains_key(&n) => Def::Record(fields(&n, &g.records[&n])?),
            _ => {
                let vs = g.sums.get(&n).ok_or_else(|| {
                    yan_diag::message("wire.record_sum", &[("n", &n.to_string())])
                })?;
                let mut out = Vec::new();
                for (v, fs) in vs {
                    out.push((v.clone(), fields(v, fs)?));
                }
                Def::Sum(out)
            }
        };
        defs.insert(n, def);
    }
    defs.insert("$".into(), Def::Record(vec![("value".into(), top)]));
    Ok(Schemas {
        root: "$".into(),
        defs,
        elems: Vec::new(),
    })
}

#[cfg(test)]
mod tests {
    /// A call through `Remote` embeds its schemas in the program as JSON; with the definitions in
    /// a hash map their order, and so the caller's item hash, changed from run to run (#2586).
    #[test]
    fn a_remote_call_hashes_the_same_on_every_elaboration() {
        let src = "\
class Counter:
    n: int

def here(var self: Counter) -> Node uses cluster:
    return cluster.self_node()

@remote
def make(start: int) -> Counter:
    return Counter(n=start)

pub def main() -> None fail RemoteError uses io, cluster:
    with cluster = sim(2, 7):
        ns = cluster.nodes()
        a = cluster.spawn(ChildSpec(make, (10,)), placement=On(ns[1]))
        io.print(f\"{a.here()? == ns[1]}\")
";
        let hash = || {
            let (m, d) = yan_yag::parse("t.yag", src, false);
            assert!(d.is_empty(), "{d:?}");
            let (y, d) =
                crate::elaborate("t.yag", src, &m.expect("parses"), crate::Options::default())
                    .expect("supported");
            assert!(
                d.iter().all(|d| d.severity != yan_diag::Severity::Error),
                "{d:?}"
            );
            yan_core::hash::hash_module(&y)
                .unwrap()
                .into_iter()
                .map(|h| (h.key, h.identity.to_string()))
                .collect::<Vec<_>>()
        };
        let first = hash();
        for _ in 0..24 {
            assert_eq!(hash(), first);
        }
    }
}
