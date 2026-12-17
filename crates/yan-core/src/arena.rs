//! The Core signatures of the arena intrinsics.

use crate::ast::*;
use yan_std::registry::{Id, id::*};

pub const IDS: &[Id] = &[
    STD_ARENA_ARENA,
    STD_ARENA_ALLOC,
    STD_ARENA_REF_GET,
    STD_ARENA_REF_SET,
];

type Signature = (Vec<(Conv, Type)>, Type);

static DECLS: std::sync::LazyLock<Vec<FnDef>> = std::sync::LazyLock::new(|| {
    IDS.iter()
        .map(|id| {
            let (type_params, params) = yan_std::registry::arena_declaration(*id);
            let generics = if type_params.is_empty() {
                String::new()
            } else {
                format!(
                    "[{}]",
                    type_params
                        .iter()
                        .map(|p| format!("{p}: Type"))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            };
            let params = params
                .iter()
                .enumerate()
                .map(|(i, (take, ty))| {
                    let conv = if *take { "sink" } else { "let" };
                    format!("{conv} arg{i}: {ty}")
                })
                .collect::<Vec<_>>()
                .join(", ");
            let src = format!("module arena\nfn intrinsic{generics}({params}) -> Unit {{}}\n");
            let (m, diags) = crate::parse("<arena intrinsic>.yir", &src);
            assert!(
                diags.is_empty(),
                "invalid arena intrinsic declaration: {diags:?}"
            );
            let mut m = m.expect("arena intrinsic module");
            let ItemKind::Fn(mut def) = m.items.remove(0).kind else {
                unreachable!("an arena intrinsic function")
            };
            // The result is the one every std call has (`std_call`).
            let (_, ret) = crate::std_call::declared(*id).expect("arena intrinsic result");
            def.ret = ret.clone();
            def
        })
        .collect()
});

/// Instantiate the canonical parameter conventions and types and the result of an arena call.
pub fn signature(id: Id, args: &[TArg]) -> Option<Signature> {
    let def = &DECLS[IDS.iter().position(|i| *i == id)?];
    if def.tparams.len() != args.len() || !args.iter().all(|a| matches!(a, TArg::Type(_))) {
        return None;
    }
    let instantiate = |ty| crate::subst::apply(ty, &def.tparams, args);
    let params = def
        .params
        .iter()
        .map(|p| match p {
            Param::Value { conv, ty, .. } => (*conv, instantiate(ty)),
            Param::Cap { .. } => unreachable!("arena functions have no capabilities"),
        })
        .collect();
    Some((params, instantiate(&def.ret)))
}
