//! A function's signature in Yan Core: its type parameters, its `uses` as `cap` parameters ahead
//! of its value parameters, its result, `from` and `fail`. A function and a trait's signature of
//! a method are lowered by the same code, so a trait's signature is the signature each impl's
//! definition has after substituting the for-type for `Self` (R1216, #2759).

use yan_core::ast as y;
use yan_diag::Span;
use yan_hir as j;

use crate::{Sig, Ty};

/// A bodiless Yan Core signature, as a trait declares it: `unsafe`, the `cap` parameters of its
/// `uses` and its `from` included, as a definition of it has them (R1216, R1289, #2759).
pub(crate) fn signature(name: &str, sig: &Sig, is_pub: bool, at: Span) -> y::FnDef {
    y::FnDef {
        vis: if is_pub { j::Vis::Pub } else { j::Vis::Private },
        is_unsafe: sig.is_unsafe,
        path: vec![name.to_owned()],
        name_span: at,
        tparams: tparams(sig),
        params: params(sig),
        ret: sig.ret.core(),
        from: sig.from.clone(),
        fail: sig.fail.as_ref().map(Ty::core),
        contracts: Vec::new(),
        body: None,
    }
}

/// The parameters of `sig` in Yan Core: a `cap` parameter for each capability of its `uses`, in
/// the order written, then its value parameters (7.2).
pub(crate) fn params(sig: &Sig) -> Vec<y::Param> {
    let caps = sig.caps.iter().map(|c| y::Param::Cap {
        name: c.clone(),
        ty: y::Named {
            path: vec![sig.cap_trait(c)],
            args: Vec::new(),
        },
    });
    let values = sig.params.iter().map(|p| y::Param::Value {
        comptime: false,
        conv: p.conv,
        name: p.name.clone(),
        ty: p.ty.core(),
    });
    caps.chain(values).collect()
}

pub(crate) fn tparams(sig: &Sig) -> Vec<y::TParam> {
    sig.tparams
        .iter()
        .map(|(n, bs)| y::TParam {
            comptime: false,
            name: n.clone(),
            kind: y::Kind::Type,
            bounds: bs.iter().map(crate::tybounds::Bound::core).collect(),
        })
        .collect()
}
