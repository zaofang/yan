//! The intrinsic registry (R561): one entry per std intrinsic and capability operation, plus the
//! scalar `<op>_<ty>` family. Ids are indices into [`ENTRIES`], which is sorted by path; they are
//! stable within one build only.

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Id(pub u16);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    /// Reads its arguments only.
    Pure,
    /// Writes a `var` argument.
    Mutates,
    /// A capability operation.
    Cap,
}

/// The stages an intrinsic may run in (stage 0 is compile time).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Any,
    RunOnly,
}

#[derive(Debug)]
pub struct Entry {
    pub path: &'static str,
    /// The declaration in the std sources, or the arity and result for a scalar op.
    pub sig: &'static str,
    pub min_args: usize,
    pub max_args: usize,
    pub effect: Effect,
    /// The declared trait of a capability operation's receiver.
    pub capability: Option<&'static str>,
    /// Declares `fail`: the interpreter and native code return a failure value.
    pub fails: bool,
    /// Takes a `Callable` it may call back.
    pub callback: bool,
    /// Writes something its caller may share with others, such as an `Atomic`, what a `Ptr` leads
    /// to or a channel, and not only a `var` argument (8.4). `build.rs` lists these.
    pub shares: bool,
}

impl Entry {
    pub fn stage(&self) -> Stage {
        match self.effect {
            Effect::Cap => Stage::RunOnly,
            Effect::Pure | Effect::Mutates => Stage::Any,
        }
    }
}

include!(concat!(env!("OUT_DIR"), "/registry.rs"));

pub fn id(path: &str) -> Option<Id> {
    ENTRIES
        .binary_search_by(|e| e.path.cmp(path))
        .ok()
        .map(|i| Id(i as u16))
}

/// The operations before which a task yields under schedule exploration (18.4, R304): the explorer
/// decides which task performs one next.
pub fn synchronizes(id: Id) -> bool {
    use self::id::*;
    [
        STD_ACTOR_TAKE,
        STD_ACTOR_RETAKE,
        STD_ACTOR_SEND,
        STD_CHAN_RECEIVER_RECV,
        STD_CHAN_RECEIVER_TRY_RECV,
        STD_CHAN_SENDER_CLOSE,
        STD_CHAN_SENDER_SEND,
        STD_CHAN_SENDER_TRY_SEND,
        STD_PRELUDE_SELECT_WAIT,
        STD_SYNC_MUTEX_LOCK,
        STD_SYNC_MUTEX_TRY_LOCK,
        STD_SYNC_ATOMIC_LOAD,
        STD_SYNC_ATOMIC_STORE,
        STD_SYNC_ATOMIC_SWAP,
        STD_SYNC_ATOMIC_COMPARE_EXCHANGE,
        STD_SYNC_ATOMIC_COMPARE_EXCHANGE_WEAK,
        STD_SYNC_ATOMIC_FETCH_ADD,
        STD_SYNC_ATOMIC_FETCH_SUB,
        STD_SYNC_ATOMIC_FETCH_AND,
        STD_SYNC_ATOMIC_FETCH_OR,
        STD_SYNC_ATOMIC_FETCH_XOR,
        STD_SYNC_ATOMIC_FETCH_MAX,
        STD_SYNC_ATOMIC_FETCH_MIN,
        STD_SYNC_ATOMIC_WAIT,
        STD_SYNC_ATOMIC_NOTIFY_ONE,
        STD_SYNC_ATOMIC_NOTIFY_ALL,
    ]
    .contains(&id)
}

pub fn entry(id: Id) -> &'static Entry {
    &ENTRIES[id.0 as usize]
}

/// Whether the std function at `path` dereferences its `Ptr` argument, an unsafe operation legal
/// only inside `unsafe` (3, E903): `read`, `take` and `write` of `core.ptr`. Every surface asks
/// here (practice 12).
pub fn dereferences_ptr(path: &str) -> bool {
    matches!(path, "std.ptr.read" | "std.ptr.take" | "std.ptr.write")
}

/// Whether the std function at `path` reads an `Uninit`, legal only inside `unsafe` (3, E903).
pub fn reads_uninit(path: &str) -> bool {
    path == "std.uninit.assume_init"
}

/// Whether the std function at `path` is an operation that takes its `Atomic[T]` by `let`, so by
/// address (6.2). It is called on a `Ptr[Atomic[T]]` too, which it then dereferences (E903).
pub fn takes_atomic_word(path: &str) -> bool {
    let Some(f) = path.strip_prefix("std.sync.atomic.") else {
        return false;
    };
    f.starts_with("fetch_") && f != "fetch_update"
        || f.starts_with("compare_exchange")
        || matches!(
            f,
            "load" | "store" | "swap" | "wait" | "notify_one" | "notify_all"
        )
}

/// Whether `name` is a std capability trait (`Io`, `Fs`).
pub fn is_capability(name: &str) -> bool {
    CAPABILITIES.binary_search(&name).is_ok()
}

/// Whether `name` is a trait the std sources declare (`Sched`, `Concurrent`, `AsPath`).
pub fn is_trait(name: &str) -> bool {
    TRAITS.binary_search(&name).is_ok()
}

/// For each parameter of `e`'s declaration, in order, the index of the type parameter that is
/// the parameter's whole type (`x: T` in `show[T: Show](x: T)`), if one is. A literal argument
/// there has the type the call's type argument at that index names (#2894 item 8). Empty for a
/// scalar op, whose `sig` is its arity.
pub fn type_param_args(e: &Entry) -> Vec<Option<usize>> {
    let Some((tparams, params, _)) = parts(e) else {
        return Vec::new();
    };
    let names: Vec<&str> = tparams
        .iter()
        .map(|t| t.split(':').next().unwrap_or("").trim())
        .collect();
    split_top(params)
        .iter()
        .map(|p| {
            let ty = param_type(p)?;
            names.iter().position(|n| *n == ty)
        })
        .collect()
}

/// How a std parameter is declared: plain, `var` (Yan Core passes it `inout`), `take`
/// (Yan Core passes it `sink`), 4.1, or a capability, which Yan Core passes `cap` (3.5, 7.2):
/// a capability operation's receiver, or a parameter whose type is a capability trait
/// (`cluster: Cluster`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Let,
    Var,
    Take,
    Cap,
}

/// Each parameter of `id`'s declaration, in order, with its name and [`Mode`] (4.1, R1478,
/// R1479). `None` for a scalar op, whose `sig` is its arity and all of whose operands are plain.
pub fn param_modes(id: Id) -> Option<Vec<(&'static str, Mode)>> {
    let e = entry(id);
    let (_, params, _) = parts(e)?;
    Some(
        split_top(params)
            .into_iter()
            .map(str::trim)
            .filter(|p| *p != "/" && *p != "*")
            .enumerate()
            .map(|(k, p)| {
                let receiver = k == 0 && e.capability.is_some();
                let mode = if receiver || param_type(p).is_some_and(is_capability) {
                    Mode::Cap
                } else if p.starts_with("var ") {
                    Mode::Var
                } else if p.starts_with("take ") {
                    Mode::Take
                } else {
                    Mode::Let
                };
                (param_name(p), mode)
            })
            .collect(),
    )
}

/// The positions of the parameters a std function's result borrows, when the result is a view
/// (`StrView`, `View[T]` or `MutView[T]`) or a lazy iterator (`iter[T]`, which holds the
/// views and closures it is built from, R1335) returned `from` them (4.5): `[0]` for
/// `def view(self: str) -> StrView from self`. `None` for any other entry.
pub fn view_from(e: &Entry) -> Option<Vec<usize>> {
    let (_, params, after) = parts(e)?;
    let ret = after.trim_start().strip_prefix("->")?.trim_start();
    let ret = ret.strip_suffix("...").unwrap_or(ret).trim_end();
    let ret = ret.strip_suffix(':').unwrap_or(ret);
    let (ty, from) = ret.split_once(" from ")?;
    let ty = ty.trim();
    if !(ty == "StrView"
        || ty.starts_with("View[")
        || ty.starts_with("MutView[")
        || ty.starts_with("Ref[")
        || ty.starts_with("iter["))
    {
        return None;
    }
    let from: Vec<&str> = from.split(',').map(str::trim).collect();
    let at: Vec<usize> = split_top(params)
        .into_iter()
        .filter(|p| p.trim() != "/")
        .enumerate()
        .filter(|(_, p)| from.contains(&param_name(p)))
        .map(|(k, _)| k)
        .collect();
    (!at.is_empty()).then_some(at)
}

type ArenaDeclaration = (Vec<&'static str>, Vec<(bool, &'static str)>);

/// The value parameters of an arena operation, in its std declaration's own type spelling; its
/// result is [`result`]'s. These declarations have only Type parameters and required,
/// non-capability arguments.
pub fn arena_declaration(id: Id) -> ArenaDeclaration {
    let e = entry(id);
    let (tparams, params, _) = parts(e).expect("arena intrinsic declaration");
    let params = split_top(params)
        .into_iter()
        .map(|p| {
            let (name, _) = p.split_once(':').expect("arena parameter");
            (
                name.trim().starts_with("take "),
                param_type(p).expect("arena parameter type"),
            )
        })
        .collect();
    (tparams, params)
}

/// The names of the type parameters of `e`'s declaration and its written result type, without
/// the `from` and `fail` clauses: `(["T"], "T | None")` for
/// `def get[T](self: list[T], i: int) -> T | None: ...`. `None` for a scalar op, whose `sig` is
/// its arity.
pub fn result(e: &Entry) -> Option<(Vec<&'static str>, &'static str)> {
    let (_, _, after) = parts(e)?;
    let ret = after.trim().strip_prefix("->")?.trim();
    let ret = ret.strip_suffix("...")?.trim_end();
    let ret = ret.strip_suffix(':')?;
    let ret = [" from ", " fail "]
        .iter()
        .fold(ret, |r, k| r.split_once(k).map_or(r, |(t, _)| t))
        .trim();
    Some((type_params(e)?, ret))
}

/// The names of the type parameters of `e`'s declaration, in order, without their bounds;
/// `None` for a scalar op, whose `sig` is its arity.
pub fn type_params(e: &Entry) -> Option<Vec<&'static str>> {
    let (tparams, _, _) = parts(e)?;
    Some(
        tparams
            .iter()
            .map(|t| t.split(':').next().unwrap_or("").trim())
            .collect(),
    )
}

/// The traits each type parameter of `e`'s declaration is bounded by, in order: a std function
/// calls an impl's functions through these alone. `None` for a scalar op.
pub fn type_bounds(e: &Entry) -> Option<Vec<Vec<&'static str>>> {
    let (tparams, ..) = parts(e)?;
    let of = |t: &'static str| match t.split_once(':') {
        Some((_, bs)) => bs.split('+').map(str::trim).collect(),
        None => Vec::new(),
    };
    Some(tparams.into_iter().map(of).collect())
}

/// The names of the type parameters of `e`'s declaration and the written type of each of its
/// parameters, in order (`x: T = d` gives `T`). `None` for a scalar op, whose `sig` is its arity.
pub fn params(e: &Entry) -> Option<(Vec<&'static str>, Vec<&'static str>)> {
    let (_, params, _) = parts(e)?;
    let names = type_params(e)?;
    let types = split_top(params)
        .into_iter()
        .map(str::trim)
        .filter(|p| *p != "/" && *p != "*")
        .map(param_type)
        .collect::<Option<_>>()?;
    Some((names, types))
}

/// The type parameters, the parameter list and the text after it of `e`'s declaration; `None`
/// for a scalar op, whose `sig` is its arity.
fn parts(e: &Entry) -> Option<(Vec<&'static str>, &'static str, &'static str)> {
    let rest = e.sig.split_once("def ")?.1;
    let open = rest.find(['[', '('])?;
    let (tparams, rest) = match rest[open..].strip_prefix('[') {
        Some(r) => {
            let (inside, after) = bracketed(r, '[', ']')?;
            (split_top(inside), after.trim_start())
        }
        None => (Vec::new(), &rest[open..]),
    };
    let (params, after) = bracketed(rest.strip_prefix('(')?, '(', ')')?;
    Some((tparams, params, after))
}

/// The written type of a parameter (`x: T = d` gives `T`).
fn param_type(p: &str) -> Option<&str> {
    let p = top_level(p, '=').map_or(p, |i| &p[..i]);
    Some(p.split_once(':')?.1.trim())
}

/// The name of a parameter (`var self: list[T]` gives `self`).
fn param_name(p: &str) -> &str {
    let p = p.split_once(':').map_or(p, |(n, _)| n).trim();
    p.rsplit(' ').next().unwrap_or(p)
}

/// The text up to the `close` that ends a group whose `open` was just passed, and the rest.
fn bracketed(s: &str, open: char, close: char) -> Option<(&str, &str)> {
    let mut depth = 1;
    for (i, c) in s.char_indices() {
        if c == open {
            depth += 1;
        } else if c == close {
            depth -= 1;
            if depth == 0 {
                return Some((&s[..i], &s[i + 1..]));
            }
        }
    }
    None
}

/// The first `c` in `s` outside brackets and parentheses.
fn top_level(s: &str, c: char) -> Option<usize> {
    let mut depth = 0i32;
    for (i, ch) in s.char_indices() {
        match ch {
            '[' | '(' => depth += 1,
            ']' | ')' => depth -= 1,
            _ if ch == c && depth == 0 => return Some(i),
            _ => {}
        }
    }
    None
}

/// `s` split at its top-level commas, blank pieces dropped.
fn split_top(mut s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    while let Some(i) = top_level(s, ',') {
        out.push(&s[..i]);
        s = &s[i + 1..];
    }
    out.push(s);
    out.retain(|p| !p.trim().is_empty());
    out
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn a_parameter_declares_its_mode() {
        let at = |p: &str| param_modes(id(p).unwrap());
        assert_eq!(
            at("std.list.append").unwrap(),
            [("self", Mode::Var), ("x", Mode::Take)]
        );
        assert_eq!(
            at("std.list.get").unwrap(),
            [("self", Mode::Let), ("i", Mode::Let)]
        );
        assert!(at("add_checked_i64").is_none());
        // A capability operation's receiver and a parameter of a capability type are passed
        // `cap` (#4578).
        assert_eq!(
            at("std.io.print").unwrap(),
            [("self", Mode::Cap), ("s", Mode::Let)]
        );
        assert_eq!(
            at("std.cluster.group").unwrap(),
            [("cluster", Mode::Cap), ("name", Mode::Let)]
        );
    }

    /// Every std function with no capability that takes something shared either writes it
    /// (`Entry::shares`, listed in `build.rs`) or is here, read to change nothing its caller can
    /// see. A new one is in neither until someone has decided.
    #[test]
    fn a_function_that_takes_something_shared_is_audited() {
        const SHARED: [&str; 19] = [
            "Actor",
            "Arena",
            "Atomic",
            "Cell",
            "Group",
            "MutView",
            "Mutex",
            "MutexGuard",
            "Once",
            "Owned",
            "Ptr",
            "RawCell",
            "Receiver",
            "Ref",
            "Remote",
            "RwLock",
            "Scope",
            "SendOnly",
            "Sender",
        ];
        const READS: [&str; 34] = [
            "std.actor.send_only",
            "std.actor.share",
            "std.arena.alloc",
            "std.arena.ref.get",
            "std.chan.receiver.select_key",
            "std.chan.receiver.share",
            "std.chan.sender.select_key",
            "std.chan.sender.share",
            "std.cluster.group.members",
            "std.cluster.handle",
            "std.cluster.monitor",
            "std.cluster.reach",
            "std.cluster.remote",
            "std.mut_slices.len",
            "std.mut_slices.slice_clamped",
            "std.mut_slices.view",
            "std.ptr.addr",
            "std.ptr.cast",
            "std.ptr.expose_provenance",
            "std.ptr.into_raw",
            "std.ptr.map_addr",
            "std.ptr.offset",
            "std.ptr.raw",
            "std.ptr.read",
            "std.ptr.with_addr",
            "std.raw_cell.as_ptr",
            "std.raw_cell.into_inner",
            "std.scope.is_draining",
            "std.sync.atomic.into_inner",
            "std.sync.atomic.load",
            "std.sync.cell.get",
            "std.sync.mutex.guard.get",
            "std.sync.mutex.into_inner",
            "std.sync.once.get",
        ];
        let takes = |e: &Entry| {
            params(e).is_some_and(|(_, ps)| {
                (ps.iter()).any(|t| SHARED.contains(&t.split('[').next().unwrap_or("").trim()))
            })
        };
        let found: Vec<&str> = (ENTRIES.iter())
            .filter(|e| e.capability.is_none() && !e.shares && takes(e))
            .map(|e| e.path)
            .collect();
        assert_eq!(found, READS);
    }

    #[test]
    fn a_parameter_typed_by_a_type_parameter_names_its_index() {
        let at = |p: &str| type_param_args(entry(id(p).unwrap()));
        assert_eq!(at("std.fmt.show"), [Some(0)]);
        assert_eq!(at("std.list.get"), [None, None]);
        assert_eq!(at("std.list.insert"), [None, None, Some(0)]);
        assert_eq!(at("std.dict.insert"), [None, Some(0), Some(1)]);
        assert_eq!(at("std.math.sqrt"), [None, None]);
        assert!(at("add_checked_i64").is_empty());
    }

    #[test]
    fn a_parameter_is_written_as_declared() {
        let at = |p: &str| params(entry(id(p).unwrap()));
        assert_eq!(
            at("std.str_slices.slice_clamped"),
            Some((vec![], vec!["StrView", "int | None", "int | None"]))
        );
        assert_eq!(
            at("std.prelude.range"),
            Some((vec![], vec!["int", "int | None"]))
        );
        assert_eq!(
            at("std.list.get"),
            Some((vec!["T"], vec!["list[T]", "int"]))
        );
        assert!(at("add_checked_i64").is_none());
    }

    #[test]
    fn a_result_is_written_without_its_from_and_fail_clauses() {
        let at = |p: &str| result(entry(id(p).unwrap()));
        assert_eq!(at("std.list.get"), Some((vec!["T"], "T | None")));
        assert_eq!(at("std.text.view"), Some((vec![], "StrView")));
        assert_eq!(at("std.arena.alloc"), Some((vec!["T"], "Ref[T]")));
        assert_eq!(at("std.chan.receiver.recv"), Some((vec!["T"], "T | None")));
        assert_eq!(at("std.actor.reply"), Some((vec!["T", "F"], "T")));
        assert_eq!(at("std.io.print"), Some((vec![], "None")));
        assert_eq!(at("add_checked_i64"), None);
    }

    #[test]
    fn a_view_result_names_the_parameters_it_borrows() {
        let at = |p: &str| view_from(entry(id(p).unwrap()));
        for p in [
            "std.text.view",
            "std.list.view",
            "std.list.mut_view",
            "std.encoding.view",
            "std.str_slices.slice_clamped",
            "std.slices.slice_exact",
            "std.mut_slices.view",
        ] {
            assert_eq!(at(p), Some(vec![0]), "{p}");
        }
        // Arena references borrow their arena; an owned result borrows nothing.
        assert_eq!(at("std.arena.alloc"), Some(vec![0]));
        assert_eq!(at("std.text.of_view"), None);
        assert_eq!(at("std.list.get"), None);
        // A lazy adapter holds its input iterator and closure (R1335).
        assert_eq!(at("std.iter.ops.filter"), Some(vec![0, 1]));
        assert_eq!(at("std.slices.iter"), Some(vec![0]));
    }

    #[test]
    fn ids_round_trip_and_cover_the_families() {
        for (i, e) in ENTRIES.iter().enumerate() {
            assert_eq!(id(e.path), Some(Id(i as u16)), "{}", e.path);
        }
        assert_eq!(id("std.list.append"), Some(id::STD_LIST_APPEND));
        assert_eq!(entry(id::STD_LIST_APPEND).effect, Effect::Mutates);
        assert_eq!(entry(id::STD_IO_PRINT).stage(), Stage::RunOnly);
        assert!(entry(id::STD_REGEX_COMPILE).fails);
        assert!(entry(id::STD_LIST_SORT).callback);
        assert_eq!(
            (
                entry(id::STD_PRELUDE_RANGE).min_args,
                entry(id::STD_PRELUDE_RANGE).max_args
            ),
            (1, 2)
        );
        assert!(id("add_checked_i64").is_some() && id("not_bool").is_some());
        assert!(id("not_i64").is_some() && id("not_f64").is_none());
    }
}
