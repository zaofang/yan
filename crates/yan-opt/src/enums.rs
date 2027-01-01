//! C enums (12.3, R1647): a value that C gives one and none of its variants names is kept. After
//! this pass it is one more variant, [`UNNAMED`], with the integer as its field, so the backends
//! hold, show, compare and copy it as they do any other.

use yan_core::ast::{Field, Item, ItemKind, Named, Type, Variant};
use yan_core::facts::{self, UNNAMED};

pub(crate) fn add_unnamed(items: &mut [Item]) {
    for it in items {
        let Some((_, d)) = facts::decl(&it.attrs, &it.kind) else {
            continue;
        };
        if let (Some(int), ItemKind::Sum(s)) = (d.c_enum(), &mut it.kind)
            && s.variants.iter().all(|v| v.name != UNNAMED)
        {
            let ty = Type::Named(Named {
                path: vec![int.name()],
                args: Vec::new(),
            });
            s.variants.push(Variant {
                name: UNNAMED.to_owned(),
                fields: Some(vec![Field {
                    attrs: Vec::new(),
                    vis: s.vis,
                    name: "value".to_owned(),
                    ty,
                    default: None,
                }]),
            });
        }
    }
}
