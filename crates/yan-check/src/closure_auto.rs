//! The auto traits of the closures a value may be (6.4): a closure has the auto traits of what
//! it captures, through the closures it captures (R1041), and is neither Send nor Sync when it
//! captures a `var` or an `inout` parameter by reference (R436); a binding of a closure value is
//! checked as the closure it holds (R436, R1292). What a closure lacks is part of what a value
//! holds of it (`carried::Held`), so it follows every copy, part, join point, `var` store,
//! argument and capture that its captures follow (R1525, R1550). A check made against a binding
//! before a later write gives it more (a join point's body before its jumps, a loop's body before
//! its back edge, R764) is made again for what the binding gains: a `par` argument (E417, E709,
//! R1292), a closure sent to another task (E415, R1037) and a use from a `par` branch (E417,
//! E415, E709, R1066).

use super::carried::Auto;
use super::inst::Trait;
use super::{Cx, How, Kind};
use yan_core::ast::{Conv, Name};
use yan_core::auto_traits::{auto_traits, holds_mutex};
use yan_core::type_text;
use yan_diag::Span;

/// A check of what a binding's closures lack, made now and for what the binding gains later.
pub(super) struct AutoCheck {
    arg: yan_flow::Binding,
    at: Span,
    need: Need,
}

/// What an [`AutoCheck`] needs of the binding, and what it has reported.
pub(super) enum Need {
    /// An argument to a `par` parameter: Sync (E417), and Freeze where the caller does not
    /// declare `uses nondet` (E709), each reported once (R1292).
    Par {
        nondet: bool,
        /// The closure is a `par for` body (RFC 0145 D3, D4), which the messages name.
        body: bool,
        /// A `par for`, collecting or streaming, written in the scope of `with sched =
        /// main_thread()`, whose items run on the first thread: a `@thread_affine` capability
        /// is Send and Sync there (RFC 0145 D2).
        main_thread: bool,
        sync_told: bool,
        freeze_told: bool,
    },
    /// A function value called, or given to a function that may call it, which a contract may
    /// reach (8.4, `changes`).
    Contract { how: super::changes::Use },
    /// A closure sent on a channel: Send (E415), reported once (R1037).
    Sent { told: bool },
    /// A use `how` of the binding `name`, declared outside the `par` `pid`, from its branch
    /// `branch` (R1066): Sync to borrow it, Send to take it, and Freeze when another branch
    /// reaches the same capture (E709). `shared`: another branch used it before, and neither
    /// writes it.
    Branch {
        name: Name,
        pid: usize,
        branch: usize,
        how: How,
        shared: bool,
    },
}

impl Need {
    pub(super) fn par(nondet: bool, body: bool, main_thread: bool) -> Need {
        Need::Par {
            nondet,
            body,
            main_thread,
            sync_told: false,
            freeze_told: false,
        }
    }

    pub(super) fn sent() -> Need {
        Need::Sent { told: false }
    }
}

/// Whether `n` is a capability whose type is Send and Sync only because a `@thread_affine`
/// library's capability is, under `main_thread` (RFC 0135 D5).
fn thread_affine_cap(
    g: &super::Globals,
    env: &std::collections::HashMap<Name, super::Binding>,
    n: &Name,
) -> bool {
    let Some(t) = env
        .get(n)
        .filter(|b| b.kind == Kind::Cap)
        .and_then(|b| b.ty.as_ref())
    else {
        return false;
    };
    let relaxed = |x: &str| {
        g.decl(x).map(|mut d| {
            if let yan_core::facts::Body::Capability { thread_affine } = &mut d.body {
                *thread_affine = false;
            }
            d
        })
    };
    let (strict, loose) = (
        auto_traits(&|x: &str| g.decl(x), t),
        auto_traits(&relaxed, t),
    );
    (!strict.sync || !strict.send) && loose.sync && loose.send
}

/// The first capture in `facts` that keeps a closure from `a`.
fn lacks(facts: &[(Auto, Name)], a: Auto) -> Option<Name> {
    (facts.iter()).find_map(|(x, n)| (*x == a).then(|| n.clone()))
}

impl Cx<'_, '_> {
    /// The auto traits the capture `n` keeps a closure from by its own type (6.4): Send and Sync
    /// as its type has them, and Freeze when its type holds shared mutable state (R1041). An
    /// exclusive capability is not Sync (R342).
    pub(super) fn own_auto(&self, n: &Name) -> Vec<(Auto, Name)> {
        let Some(t) = self.env.get(n).and_then(|b| b.ty.as_ref()) else {
            return Vec::new();
        };
        let g = self.g;
        let d = |n: &str| g.decl(n);
        let traits = auto_traits(&d, t);
        let lacking = [
            (Auto::Send, !traits.send),
            (Auto::Sync, !traits.sync || self.exclusive_cap(n)),
            (Auto::Freeze, holds_mutex(&d, t)),
        ];
        (lacking.into_iter())
            .filter(|(_, lacks)| *lacks)
            .map(|(a, _)| (a, n.clone()))
            .chain(self.open(t).map(|t| (Auto::Open, type_text(&t))))
            .collect()
    }

    /// The auto traits the capture `n`, taken by `conv`, keeps a closure from (6.4): those of its
    /// type, and Send and Sync for a by-reference (`inout`) capture of a `var` or an `inout`
    /// parameter, which two tasks would write at once (R436, R1292).
    pub(super) fn capture_auto(&self, conv: Conv, n: &Name) -> Vec<(Auto, Name)> {
        let mut facts = self.own_auto(n);
        if conv == Conv::Inout {
            for a in [Auto::Send, Auto::Sync] {
                if !facts.iter().any(|(x, _)| *x == a) {
                    facts.push((a, n.clone()));
                }
            }
        }
        facts
    }

    /// Check the binding `n` for `need`, at `at`: against what its closures lack now, and again
    /// for what it gains later.
    pub(super) fn auto_check(&mut self, n: &Name, at: Span, need: Need) {
        let Some(b) = self.env.get(n) else {
            return;
        };
        let (arg, facts) = (b.id, b.auto_captures.clone());
        self.auto_checks.push(AutoCheck { arg, at, need });
        self.auto_told(self.auto_checks.len() - 1, &facts);
    }

    /// The binding `id` gained the captures `facts` that keep its closures from an auto trait:
    /// each check made against it before now is made for them.
    pub(super) fn recheck_auto(&mut self, id: yan_flow::Binding, facts: &[(Auto, Name)]) {
        if facts.is_empty() {
            return;
        }
        for k in 0..self.auto_checks.len() {
            if self.auto_checks[k].arg == id {
                self.auto_told(k, facts);
            }
        }
    }

    /// Report what the check `k` finds in `facts`.
    fn auto_told(&mut self, k: usize, facts: &[(Auto, Name)]) {
        let at = self.auto_checks[k].at;
        self.open_told(k, facts);
        match &mut self.auto_checks[k].need {
            Need::Par {
                nondet,
                body,
                main_thread,
                sync_told,
                freeze_told,
            } => {
                if *sync_told {
                    return;
                }
                let relaxed: Vec<(Auto, Name)>;
                let facts = if *main_thread {
                    let g = self.g;
                    let env = &self.env;
                    relaxed = (facts.iter())
                        .filter(|(_, n)| !thread_affine_cap(g, env, n))
                        .cloned()
                        .collect();
                    &relaxed[..]
                } else {
                    facts
                };
                if let Some(cap) = lacks(facts, Auto::Sync) {
                    *sync_told = true;
                    let key = ["E417.par_argument", "E417.par_for_body"][usize::from(*body)];
                    let msg = yan_diag::message(key, &[("n", &cap)]);
                    self.err("E417", at, msg);
                } else if let Some(cap) = lacks(facts, Auto::Freeze)
                    && !*nondet
                    && !*freeze_told
                {
                    *freeze_told = true;
                    let key = ["E709.par_argument", "E709.par_for_body"][usize::from(*body)];
                    let msg = yan_diag::message(key, &[("n", &cap)]);
                    self.err("E709", at, msg);
                }
            }
            Need::Sent { told } => {
                if !*told && lacks(facts, Auto::Send).is_some() {
                    *told = true;
                    // One E415 per place: the value's own type may already be (`Cx::sends`).
                    if !self.reported.insert(format!("send:{at:?}")) {
                        return;
                    }
                    let msg = yan_diag::message("E415.closure_captures_value", &[]);
                    self.err("E415", at, msg);
                }
            }
            Need::Contract { how } => {
                let how = how.clone();
                self.value_told(how, at, facts);
            }
            Need::Branch {
                name,
                pid,
                branch,
                how,
                shared,
            } => {
                let (name, pid, branch, how, shared) = (name.clone(), *pid, *branch, *how, *shared);
                self.branch_told(&name, (pid, branch), at, how, shared, facts);
            }
        }
    }

    /// What the check `k` asks of each type parameter that `facts` hold a value of, for the calls
    /// that instantiate this body to answer (#4801).
    fn open_told(&mut self, k: usize, facts: &[(Auto, Name)]) {
        let nondet = self.has_nondet();
        let asks: &[Trait] = match &self.auto_checks[k].need {
            Need::Par { nondet: false, .. } => &[Trait::Sync, Trait::Freeze],
            Need::Par { .. } => &[Trait::Sync],
            Need::Sent { .. } => &[Trait::Send],
            Need::Branch { how, shared, .. } => match how {
                How::Read if *shared && !nondet => &[Trait::Sync, Trait::Freeze],
                How::Read => &[Trait::Sync],
                How::Inout | How::Sink => &[Trait::Send],
                _ => &[],
            },
            Need::Contract { .. } => &[],
        };
        for (_, text) in facts.iter().filter(|(a, _)| *a == Auto::Open) {
            if let Ok(t) = yan_core::parse_type(text) {
                asks.iter().for_each(|a| self.asks(*a, &t));
            }
        }
    }

    /// A `par` branch use of `name` whose closures lack what `facts` says: E417 to borrow a
    /// closure that is not Sync, E415 to take one that is not Send, by its type in each branch
    /// (R1066) and at the second branch that borrows it; E709 where another branch reaches a
    /// capture that is not Freeze (R1041).
    fn branch_told(
        &mut self,
        name: &Name,
        (pid, branch): (usize, usize),
        at: Span,
        how: How,
        shared: bool,
        facts: &[(Auto, Name)],
    ) {
        let unsync = lacks(facts, Auto::Sync).is_some();
        let by_type = match how {
            How::Read if unsync => Some(("E417", "Sync", "borrows")),
            How::Inout | How::Sink if lacks(facts, Auto::Send).is_some() => {
                Some(("E415", "Send", "takes"))
            }
            _ => None,
        };
        if let Some((code, tr, verb)) = by_type {
            let msg = yan_diag::message(
                "check.branch_par",
                &[("n", &name.to_string()), ("tr", tr), ("verb", verb)],
            );
            self.par_by_type.push((name.clone(), pid, at, code, msg));
        }
        if unsync && shared && self.reported.insert(format!("par:{name}")) {
            let msg = yan_diag::message("E417.sync_another_branch", &[("n", &name.to_string())]);
            self.err("E417", at, msg);
        }
        let frozen: Vec<Name> = (facts.iter())
            .filter(|(a, _)| *a == Auto::Freeze)
            .map(|(_, n)| n.clone())
            .collect();
        self.par_shares(&frozen, pid, branch);
    }

    /// Whether `n` is a capability of the exclusive class (7.1, R342): its uses are `inout`
    /// accesses of it, and a closure that captures it is not Sync (6.4).
    pub(super) fn exclusive_cap(&self, n: &Name) -> bool {
        let Some(b) = self.env.get(n).filter(|b| b.kind == Kind::Cap) else {
            return false;
        };
        b.ty.as_ref().is_some_and(|t| self.g.sharing.exclusive(t))
    }

    /// Whether the caller declares `uses nondet` (6.5).
    pub(super) fn has_nondet(&self) -> bool {
        self.env.get("nondet").is_some_and(|b| b.kind == Kind::Cap)
    }
}
