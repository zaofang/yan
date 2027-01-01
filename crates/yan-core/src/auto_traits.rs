//! Send and Sync, computed once over a checked type (6.4, R1040). Every E415 and E417 site asks here;
//! the fold itself is [`crate::facts`].

#[cfg(test)]
use crate::ast::TArg;
use crate::ast::Type;
use crate::facts::{Decls, facts};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AutoTraits {
    pub send: bool,
    pub sync: bool,
}

#[cfg(test)]
const BOTH: AutoTraits = AutoTraits {
    send: true,
    sync: true,
};
#[cfg(test)]
const NEITHER: AutoTraits = AutoTraits {
    send: false,
    sync: false,
};

/// Send and Sync are structural: a type has one when every component has it (6.4).
pub fn auto_traits(d: Decls, t: &Type) -> AutoTraits {
    let f = facts(d, t);
    AutoTraits {
        send: f.send,
        sync: f.sync,
    }
}

/// Whether `t` is Sync but not Freeze: a `RawCell` holder (`Atomic`, `Mutex`, `RwLock`, `Once`) is
/// reachable in it without going through another handle (6.4), so sharing it between tasks is a
/// `nondet` site (R1041, R436). A value that is not Sync cannot be shared at all (E417).
pub fn holds_mutex(d: Decls, t: &Type) -> bool {
    let f = facts(d, t);
    f.sync && !f.freeze
}

/// Whether a holder of a `let` value of type `t` may change something through it, or knows one who
/// may: a `RawCell` is reachable in it, or it is not Sync, as a `Ptr` is not (6.4). A capability of
/// a `@thread_affine` library is not Sync either.
pub fn shares(d: Decls, t: &Type) -> bool {
    let f = facts(d, t);
    !f.freeze || !f.sync
}

/// Why a top-level value is refused (E344): its type reaches a `RawCell`, or it is the value of a
/// top-level `Lazy` that is not Sync (RFC 0139 D1, D2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Global {
    Interior,
    NotSync,
}

/// E344 for a top-level value of type `t`: a `let`'s, or with `lazy` the `T` of a top-level
/// `Lazy[T]`, which every task reads. Freeze is the fold's "no `RawCell` reachable" (R1323,
/// R1324).
pub fn global_misfit(d: Decls, t: &Type, lazy: bool) -> Option<Global> {
    let f = facts(d, t);
    if !f.freeze {
        Some(Global::Interior)
    } else if lazy && !f.sync {
        Some(Global::NotSync)
    } else {
        None
    }
}

#[cfg(test)]
mod selftest {
    use super::*;
    use crate::ast::Named;

    fn named(n: &str, args: Vec<Type>) -> Type {
        Type::Named(Named {
            path: vec![n.into()],
            args: args.into_iter().map(TArg::Type).collect(),
        })
    }

    #[test]
    fn mutex_is_send_and_sync_iff_its_value_is_send() {
        let ok = auto_traits(&|_| None, &named("Mutex", vec![named("int", vec![])]));
        assert_eq!(ok, BOTH);
        let rc = auto_traits(
            &|_| None,
            &named("Mutex", vec![named("Rc", vec![named("int", vec![])])]),
        );
        assert_eq!(rc, NEITHER);
        let cell = auto_traits(
            &|_| None,
            &named("Mutex", vec![named("Cell", vec![named("int", vec![])])]),
        );
        assert_eq!(cell, BOTH);
    }

    #[test]
    fn a_guard_is_neither() {
        assert_eq!(
            auto_traits(&|_| None, &named("MutexGuard", vec![named("int", vec![])])),
            NEITHER
        );
    }

    #[test]
    fn a_cell_is_send_not_sync() {
        for n in ["Cell", "RawCell"] {
            let c = auto_traits(&|_| None, &named(n, vec![named("int", vec![])]));
            let want = AutoTraits {
                send: true,
                sync: false,
            };
            assert_eq!(c, want, "{n}");
        }
    }

    #[test]
    fn an_uninit_is_what_its_value_is() {
        let of = |t: Type| auto_traits(&|_| None, &named("Uninit", vec![t]));
        let int = || named("int", vec![]);
        assert_eq!(of(int()), BOTH);
        assert_eq!(of(named("Ptr", vec![int()])), NEITHER);
        assert_eq!(
            of(named("Cell", vec![int()])),
            auto_traits(&|_| None, &named("Cell", vec![int()]))
        );
    }

    #[test]
    fn a_pointer_is_neither_and_an_address_is_both() {
        let of = |n: &str| auto_traits(&|_| None, &named(n, vec![named("int", vec![])]));
        for n in ["Ptr", "Owned", "Ref"] {
            assert_eq!(of(n), NEITHER, "{n}");
        }
        assert_eq!(of("Addr"), BOTH);
        let arena = auto_traits(&|_| None, &named("Arena", vec![]));
        assert_eq!((arena.send, arena.sync), (true, false));
    }
}

#[cfg(test)]
mod actor_selftest {
    use super::*;
    use crate::ast::Named;

    #[test]
    fn an_actor_handle_is_send_and_sync_whatever_it_holds() {
        let cell = Type::Named(Named {
            path: vec!["Cell".into()],
            args: vec![],
        });
        let a = Type::Named(Named {
            path: vec!["Actor".into()],
            args: vec![TArg::Type(cell)],
        });
        assert_eq!(auto_traits(&|_| None, &a), BOTH);
    }
}

#[cfg(test)]
mod structural_selftest {
    use super::*;
    use crate::ast::Named;

    fn named(n: &str, args: Vec<Type>) -> Type {
        Type::Named(Named {
            path: vec![n.into()],
            args: args.into_iter().map(TArg::Type).collect(),
        })
    }

    fn parts(n: &str) -> Option<crate::facts::Decl> {
        let int = || named("int", vec![]);
        let fields = match n {
            "W" => vec![named("Rc", vec![int()])],
            "S" => vec![named("Mutex", vec![int()])],
            "Node" => vec![int(), named("Node", vec![])],
            _ => return None,
        };
        Some(crate::facts::Decl {
            params: Vec::new(),
            body: crate::facts::Body::Record(
                fields.into_iter().map(|t| ("f".to_owned(), t)).collect(),
            ),
            repr: None,
            claims: Vec::new(),
        })
    }

    #[test]
    fn a_record_has_what_its_fields_have() {
        assert_eq!(auto_traits(&parts, &named("W", vec![])), NEITHER);
        assert_eq!(auto_traits(&parts, &named("S", vec![])), BOTH);
        assert_eq!(auto_traits(&parts, &named("Node", vec![])), BOTH);
        assert_eq!(
            auto_traits(&parts, &named("List", vec![named("W", vec![])])),
            NEITHER
        );
    }

    #[test]
    fn an_arc_needs_send_and_sync_of_its_value() {
        let cell = named("Cell", vec![named("int", vec![])]);
        assert_eq!(auto_traits(&parts, &named("Arc", vec![cell])), NEITHER);
        assert_eq!(
            auto_traits(&parts, &named("Arc", vec![named("int", vec![])])),
            BOTH
        );
    }

    #[test]
    fn a_mutex_is_found_inside_a_record() {
        assert!(holds_mutex(&parts, &named("S", vec![])));
        assert!(!holds_mutex(&parts, &named("W", vec![])));
        assert!(!holds_mutex(&parts, &named("Node", vec![])));
    }

    #[test]
    fn every_shared_raw_cell_holder_but_lazy_is_a_nondet_site() {
        let of = |n: &str| named(n, vec![named("int", vec![])]);
        for n in ["Atomic", "RwLock", "Once"] {
            assert!(holds_mutex(&parts, &of(n)), "{n}");
        }
        // a `Cell` is not Sync (E417), and a `Lazy` runs one initializer (R1323)
        for n in ["Cell", "Lazy"] {
            assert!(!holds_mutex(&parts, &of(n)), "{n}");
        }
    }

    #[test]
    fn a_global_reaching_a_raw_cell_is_refused() {
        let of = |n: &str| named(n, vec![named("int", vec![])]);
        for n in ["Cell", "RawCell", "Atomic", "Mutex", "RwLock", "Once"] {
            assert_eq!(
                global_misfit(&parts, &of(n), false),
                Some(Global::Interior),
                "{n}"
            );
        }
        // a record holding a `Mutex`, and a `Lazy` of one
        assert_eq!(
            global_misfit(&parts, &named("S", vec![]), false),
            Some(Global::Interior)
        );
        let lazy_mutex = named("Lazy", vec![of("Mutex")]);
        assert_eq!(
            global_misfit(&parts, &lazy_mutex, false),
            Some(Global::Interior)
        );
        assert_eq!(global_misfit(&parts, &of("List"), false), None);
        assert_eq!(global_misfit(&parts, &of("Rc"), false), None);
    }

    #[test]
    fn the_value_of_a_top_level_lazy_is_sync() {
        let of = |n: &str| named(n, vec![named("int", vec![])]);
        assert_eq!(
            global_misfit(&parts, &of("Rc"), true),
            Some(Global::NotSync)
        );
        assert_eq!(
            global_misfit(&parts, &of("Cell"), true),
            Some(Global::Interior)
        );
        assert_eq!(global_misfit(&parts, &of("List"), true), None);
        assert_eq!(global_misfit(&parts, &of("Arc"), true), None);
    }

    #[test]
    fn a_declared_type_is_not_the_builtin_of_its_name() {
        let declared = |n: &str| {
            (n == "Cell").then(|| crate::facts::Decl {
                params: Vec::new(),
                body: crate::facts::Body::Record(vec![("n".to_owned(), named("int", vec![]))]),
                repr: None,
                claims: Vec::new(),
            })
        };
        assert_eq!(auto_traits(&declared, &named("Cell", vec![])), BOTH);
        assert!(!holds_mutex(&declared, &named("Cell", vec![])));
    }
}
