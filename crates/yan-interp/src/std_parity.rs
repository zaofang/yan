//! Every `@intrinsic` in yan-std's sources is bound by id here, and every bound id is
//! declared, as an intrinsic or as a capability operation (R474), or in `intrinsics.toml` as a
//! Yan Core intrinsic outside std (`prop_choice`).

use std::collections::BTreeSet;
use yan_yag::ast::ItemKind;

fn native_paths() -> BTreeSet<String> {
    crate::bind::bound().map(str::to_owned).collect()
}

fn declared() -> (BTreeSet<String>, BTreeSet<String>) {
    let (mut intrinsics, mut caps) = (BTreeSet::new(), BTreeSet::new());
    for (module, src) in yan_std::SOURCES {
        let (ast, diags) = yan_yag::parse(&format!("std/{module}.yag"), src, true);
        assert!(diags.is_empty(), "std.{module}: {diags:?}");
        for item in ast.unwrap().items {
            let has = |d: &str| item.decorators.iter().any(|x| x.path == [d]);
            match &item.kind {
                ItemKind::Func(f) if has("intrinsic") => {
                    intrinsics.insert(format!("std.{module}.{}", f.name));
                }
                ItemKind::Trait(t) if has("capability") => {
                    caps.extend(
                        t.sigs
                            .iter()
                            .map(|(_, f)| format!("std.{module}.{}", f.name)),
                    );
                }
                _ => {}
            }
        }
    }
    (intrinsics, caps)
}

#[test]
fn intrinsics_match_native_arms() {
    let native = native_paths();
    let (intrinsics, caps) = declared();
    let missing: Vec<_> = intrinsics.difference(&native).collect();
    assert!(
        missing.is_empty(),
        "@intrinsic without a native arm: {missing:?}"
    );
    let undeclared: Vec<_> = native
        .iter()
        .filter(|p| {
            !intrinsics.contains(*p)
                && !caps.contains(*p)
                && yan_std::intrinsics::lookup(p).is_none()
        })
        .collect();
    assert!(
        undeclared.is_empty(),
        "native arm without a declaration: {undeclared:?}"
    );
}
