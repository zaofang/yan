//! The schema `csv.parse[T]` and `csv.dump[T]` pass to the interpreter (R878 to R880): the row
//! type as JSON, with each field reduced to a csv cell type.

use serde_json::{Value as J, json};

use crate::{Field, Globals, cli, ty::Ty};

/// The cell type of `t`, or why it is not a csv scalar (R879).
/// In `plain` mode no wire name or item option is written (see `jsonwire::plain`).
fn cell(g: &Globals, t: &Ty, plain: bool) -> Result<J, String> {
    Ok(match t {
        Ty::Bool => json!("bool"),
        Ty::Int => json!("int"),
        Ty::Float => json!("float"),
        Ty::Str => json!("str"),
        Ty::Option(e) if !matches!(**e, Ty::Option(_)) => json!({"opt": cell(g, e, plain)?}),
        Ty::Data(n)
            if g.sums
                .get(n)
                .is_some_and(|vs| vs.iter().all(|(_, fs)| fs.is_empty())) =>
        {
            let vs = &g.sums[n];
            json!({"enum": vs.iter().map(|(v, _)| match g.variant_wire_of(n, v).filter(|_| !plain) {
                Some(w) => json!({"n": v, "w": w}),
                None => json!({"n": v}),
            }).collect::<Vec<_>>()})
        }
        t => {
            return Err(yan_diag::message(
                "csvwire.csv_cell",
                &[("t", &t.to_string())],
            ));
        }
    })
}

fn field(g: &Globals, owner: &str, f: &Field, plain: bool) -> Result<J, String> {
    let t = cell(g, &f.ty, plain).map_err(|m| format!("`{owner}.{}`: {m}", f.name))?;
    let mut out = json!({"n": f.name, "t": t});
    if let Some(w) = f.wire.as_ref().filter(|_| !plain) {
        out["w"] = json!(w);
    }
    // A default that is not a literal makes the field required on input.
    if let Some(d) = f.default.as_ref().and_then(cli::literal) {
        out["d"] = d;
    }
    Ok(out)
}

/// The schema of row type `root`, or the first reason it has no csv form.
pub(crate) fn schema(g: &Globals, root: &Ty) -> Result<String, String> {
    Ok(build(g, root, false)?.to_string())
}

/// The schema of row type `root` with no wire names or item options.
pub(crate) fn plain(g: &Globals, root: &Ty) -> Result<J, String> {
    build(g, root, true)
}

fn build(g: &Globals, root: &Ty, plain: bool) -> Result<J, String> {
    let Ty::Data(n) = root else {
        return Err(yan_diag::message(
            "csvwire.row_type_record",
            &[("root", &root.to_string())],
        ));
    };
    let fields = |owner: &str, fs: &[Field]| {
        fs.iter()
            .map(|f| field(g, owner, f, plain))
            .collect::<Result<Vec<_>, _>>()
    };
    let def = if let Some(fs) = g.records.get(n) {
        json!({"rec": fields(n, fs)?})
    } else if let Some(vs) = g.sums.get(n) {
        let mut seen: Vec<(&str, &Ty)> = Vec::new();
        let mut out = Vec::new();
        for (v, fs) in vs {
            for f in fs {
                match seen.iter().find(|(k, _)| *k == f.wire_name()) {
                    Some((_, t)) if **t != f.ty => {
                        return Err(yan_diag::message(
                            "csvwire.field_different_types",
                            &[("name", &f.name.to_string()), ("n", &n.to_string())],
                        ));
                    }
                    Some(_) => {}
                    None => seen.push((f.wire_name(), &f.ty)),
                }
            }
            let mut out_v = json!({"n": v, "fs": fields(v, fs)?});
            if let Some(w) = g.variant_wire_of(n, v).filter(|_| !plain) {
                out_v["w"] = json!(w);
            }
            out.push(out_v);
        }
        json!({"sum": out})
    } else {
        return Err(yan_diag::message(
            "csvwire.row_type_record_2",
            &[("n", &n.to_string())],
        ));
    };
    let def = if plain { def } else { g.with_wire_opts(n, def) };
    Ok(json!({"root": n, "def": def}))
}
