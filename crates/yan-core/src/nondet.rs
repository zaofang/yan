//! The Yan Core operations whose result depends on other tasks, so the code that runs one needs
//! `uses nondet` (6.5, 7.7, E709): the one list the elaborator and the Yan Core checker share. A
//! closure whose body runs one captures `nondet` from the enclosing scope (7.2, R1025).

use crate::ast::{Arg, Atom, Block, Call, Literal, Rhs, StmtKind, TArg, Type};

/// The std operations whose result depends on other tasks (6.5): `strong_count` of an `Arc`,
/// `try_lock`, `try_send`, `try_recv`, `share` of a channel end or an actor, the atomic waits and
/// notifies (9.3), and draining a scope (9.4).
pub const OPS: &[&str] = &[
    "std.sync.arc.strong_count",
    "std.sync.mutex.try_lock",
    "std.chan.sender.share",
    "std.chan.sender.try_send",
    "std.chan.receiver.try_recv",
    "std.chan.receiver.share",
    "std.actor.share",
    "std.sync.atomic.wait",
    "std.sync.atomic.notify_one",
    "std.sync.atomic.notify_all",
    "std.scope.drain",
];

/// What `select` lowers to (9.5): it takes the first ready arm, which depends on other tasks.
pub const SELECT_WAIT: &str = "std.prelude.select_wait";

/// What `actor.spawn` lowers to (R956): its last argument is the policy's runtime code.
pub const SPAWN: &str = "std.actor.spawn_as";

/// The actor overflow policies, by their runtime code (R974). Any but `Block` drops or refuses
/// messages by how fast the actor drains, so it needs `uses nondet`.
pub const POLICIES: [&str; 4] = ["Block", "DropOldest", "DropNew", "Reject"];

/// A Yan Core call that depends on other tasks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Site {
    /// One of [`OPS`], by its last segment.
    Op(&'static str),
    /// [`SELECT_WAIT`].
    Select,
    /// [`SPAWN`] of an actor with the named policy, other than `Block`.
    Policy(&'static str),
}

/// The last segment of the one of [`OPS`] that `c` calls, if any: what a call the source writes
/// is checked against.
pub fn op(c: &Call) -> Option<&'static str> {
    let op = OPS.iter().find(|n| is(c, n))?;
    op.rsplit('.').next()
}

fn is(c: &Call, path: &str) -> bool {
    c.path.iter().map(String::as_str).eq(path.split('.'))
}

/// The site `c` is, if it depends on other tasks. A spawn's runtime code decides how the actor
/// behaves, so only the literal code of `Block` needs nothing; any other code, or one that is not
/// a literal, is named by the policy it gives or else by the type argument `P`. `cluster.spawn`
/// returns `Remote[Actor[S, P]]` whatever the placement (R989), which elaboration makes by `share`
/// of the handle the start returns, held by a temporary nothing else reads, so that `share` makes
/// no second sender (R442) and is no site; a `share` the source writes is checked where it is
/// written ([`op`]), and names starting with `_` are elaborator temporaries.
pub fn site(c: &Call) -> Option<Site> {
    if let Some(op) = op(c) {
        let coerces = is(c, "std.actor.share")
            && matches!(c.args.as_slice(), [Arg::Value(_, Atom::Name(n, _), _)] if n.starts_with('_'));
        return (!coerces).then_some(Site::Op(op));
    }
    let at = |n: &str| is(c, n);
    if at(SELECT_WAIT) {
        return Some(Site::Select);
    }
    if !at(SPAWN) {
        return None;
    }
    let code = match c.args.last() {
        Some(Arg::Value(_, Atom::Lit(Literal::Int(n), _), _)) => n.parse::<usize>().ok(),
        _ => None,
    };
    match code {
        Some(0) => None,
        Some(k) if k < POLICIES.len() => Some(Site::Policy(POLICIES[k])),
        _ => Some(Site::Policy(match c.targs.get(1) {
            Some(TArg::Type(Type::Named(t))) => POLICIES
                .iter()
                .find(|p| t.path.last().is_some_and(|l| l == *p))
                .copied()
                .unwrap_or("?"),
            _ => "?",
        })),
    }
}

/// A marker capability (7.1): neither has operations or is passed as a `cap` argument, so the
/// code that needs one is found by its shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Marker {
    /// Needed by a call that depends on other tasks ([`site`], 6.5).
    Nondet,
    /// Needed by a `shield` block (9.4, R812).
    Shield,
}

impl Marker {
    pub const ALL: [Marker; 2] = [Marker::Nondet, Marker::Shield];

    /// The capability's name in `uses`, and its type.
    pub fn name(self) -> (&'static str, &'static str) {
        match self {
            Marker::Nondet => ("nondet", "Nondet"),
            Marker::Shield => ("shield", "Shield"),
        }
    }
}

/// Whether `b` runs code that needs the marker `m`, closures in it included: a closure whose body
/// runs a call that depends on other tasks captures `nondet` (7.2, R1025), and one whose body
/// opens a `shield` block captures `shield` the same way (#4385).
pub fn runs(b: &Block, m: Marker) -> bool {
    let runs = |b: &Block| runs(b, m);
    b.stmts.iter().any(|s| match &s.kind {
        StmtKind::Let { rhs, .. } | StmtKind::Assign { rhs, .. } | StmtKind::Rhs(rhs) => {
            rhs_runs(rhs, m)
        }
        StmtKind::Become(c) => m == Marker::Nondet && site(c).is_some(),
        StmtKind::If { then, els, .. } | StmtKind::ComptimeIf { then, els, .. } => {
            runs(then) || els.as_ref().is_some_and(runs)
        }
        StmtKind::Match { arms, .. } => arms.iter().any(|(_, b)| runs(b)),
        StmtKind::Deadline { body, shield, .. } => (*shield && m == Marker::Shield) || runs(body),
        StmtKind::Loop { body, .. }
        | StmtKind::Jp { body, .. }
        | StmtKind::With { body, .. }
        | StmtKind::ComptimeFor { body, .. }
        | StmtKind::Unsafe(body) => runs(body),
        StmtKind::Par { blocks, .. } => blocks.iter().any(runs),
        _ => false,
    })
}

fn rhs_runs(rhs: &Rhs, m: Marker) -> bool {
    match rhs {
        Rhs::Call(c) | Rhs::Propagate { call: c, .. } | Rhs::Try(c) => {
            m == Marker::Nondet && site(c).is_some()
        }
        Rhs::Closure(c) => runs(&c.body, m),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{Marker, Site, runs, site};
    use crate::ast::{ItemKind, Rhs, StmtKind};

    /// The body of the module's first function.
    fn body(src: &str) -> crate::ast::Block {
        let (m, d) = crate::parse("t.yir", &format!("module t\n{src}"));
        assert!(d.is_empty(), "{d:?}");
        let mut m = m.unwrap();
        let ItemKind::Fn(f) = m.items.remove(0).kind else {
            panic!("no function");
        };
        f.body.unwrap()
    }

    /// The site of the call bound by the first statement of `src`'s function.
    fn first(src: &str) -> Option<String> {
        let b = body(src);
        let StmtKind::Let {
            rhs: Rhs::Call(c), ..
        } = &b.stmts[0].kind
        else {
            panic!("no call");
        };
        site(c).map(|s| format!("{s:?}"))
    }

    #[test]
    fn task_dependent_calls_are_sites() {
        let f = |call: &str| first(&format!("fn f() -> Unit {{\n    let x: i64 = {call}\n}}"));
        let op = f("std.sync.arc.strong_count[i64](let a)");
        assert_eq!(op.as_deref(), Some("Op(\"strong_count\")"));
        let sel = f("std.prelude.select_wait(let a, let b)");
        assert_eq!(sel, Some(format!("{:?}", Site::Select)));
        // A spawn is one by its runtime code, `Block`'s alone needing nothing (R974).
        assert_eq!(
            f("std.actor.spawn_as[C, Block](sink s, let 8, let 0)"),
            None
        );
        let reject = f("std.actor.spawn_as[C, Block](sink s, let 8, let 3)");
        assert_eq!(reject.as_deref(), Some("Policy(\"Reject\")"));
        let unknown = f("std.actor.spawn_as[C, DropNew](sink s, let 8, let k)");
        assert_eq!(unknown.as_deref(), Some("Policy(\"DropNew\")"));
        // A module's own function of the same last name is not std's (#4026).
        assert_eq!(f("select_wait(let a, let b)"), None);
        assert_eq!(f("strong_count(let a)"), None);
        assert_eq!(f("std.rc.strong_count[i64](let a)"), None);
        // `cluster.spawn`'s own `share` of its temporary makes no second sender (R989, R442).
        assert_eq!(f("std.actor.share[C, Block](let _t1)"), None);
        let share = f("std.actor.share[C, Block](let h)");
        assert_eq!(share.as_deref(), Some("Op(\"share\")"));
    }

    #[test]
    fn a_site_in_a_nested_block_or_closure_runs() {
        let b = body(
            "fn f() -> Unit {
    let g: Fn() -> Unit = fn [let a]() -> Unit {
        if c {
            let n: i64 = std.sync.arc.strong_count[i64](let a)
        }
        ret ()
    }
    ret ()
}",
        );
        assert!(runs(&b, Marker::Nondet));
        assert!(!runs(&b, Marker::Shield));
        let plain = body("fn f() -> Unit {\n    let n: i64 = g(let a)\n    ret ()\n}");
        assert!(!runs(&plain, Marker::Nondet));
        let shield = body(
            "fn f() -> Unit {
    let g: Fn() -> i64 = fn [let t]() -> i64 {
        shield t {
            ret 1
        }
    }
    ret ()
}",
        );
        assert!(runs(&shield, Marker::Shield));
        assert!(!runs(&shield, Marker::Nondet));
    }
}
