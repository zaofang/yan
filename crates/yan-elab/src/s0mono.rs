//! Monomorphizing a stage-0 run (10.4, RFC 0144). A run that holds an impl for an instance of a
//! generic type runs monomorphized, as every backend does. A run inside an impl with parameters
//! (`#for f in fields(Self)` in `impl[T] Tr for Pair[T]`) has a driver over the impl's
//! parameters, which no call instantiates: it is made a root of the instances and keeps its
//! parameters, so the run sees the parameters as the interpreter sees any generic code
//! (#2320 item 1a).

use yan_core::ast as y;

/// `core` monomorphized, with the driver `driver` kept.
pub(crate) fn monomorphize(
    file: &str,
    core: &y::Module,
    driver: &str,
    homes: &mut crate::package::Homes,
) -> Result<y::Module, yan_opt::Error> {
    let is_driver = |it: &y::Item| matches!(&it.kind, y::ItemKind::Fn(f) if f.path == [driver]);
    let mut rooted = core.clone();
    let mut kept = Vec::new();
    for it in rooted.items.iter_mut().filter(|it| is_driver(it)) {
        if let y::ItemKind::Fn(f) = &mut it.kind {
            kept = std::mem::take(&mut f.tparams);
        }
    }
    let method = |imp: &y::Impl, f: &y::FnDef| {
        format!("{}.{}", yan_core::type_text(&imp.for_ty), f.path.join("."))
    };
    let mut out = yan_opt::monomorphize_with_origins(file, &rooted, |source, index, output| {
        let mut inherit = |from: String, to: String| {
            if let Some(owner) = homes.get(&from).cloned() {
                homes.insert(to, owner);
            }
        };
        match (source, index, output) {
            (y::ItemKind::Fn(f), _, y::ItemKind::Inst(i)) => inherit(
                f.path.join("."),
                yan_interp::instance_key(&i.def.path, &i.args),
            ),
            (y::ItemKind::Impl(s), Some(n), y::ItemKind::Inst(i)) => inherit(
                method(s, &s.fns[n]),
                yan_interp::instance_key(&i.def.path, &i.args),
            ),
            (y::ItemKind::Impl(s), None, y::ItemKind::Impl(i)) => {
                for f in &i.fns {
                    inherit(method(s, f), method(i, f));
                }
            }
            _ => {}
        }
    })?;
    for it in out.items.iter_mut().filter(|it| is_driver(it)) {
        if let y::ItemKind::Fn(f) = &mut it.kind {
            f.tparams = kept.clone();
        }
    }
    Ok(out)
}
