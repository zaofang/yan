//! The trait functions that a call's type arguments bring to a contract (8.4, RFC 0245 D3).
//!
//! A contract of a generic function may call a trait's function on a value of a type parameter,
//! `x.look()` with `x: T`, or compare two with `==`, which is a call of `Eq`'s (10.3). Which body
//! runs is the caller's to say, by the type it gives. So the contract *asks* the parameter, and
//! each call of the function is checked at the type it gives, a caller that gives a type parameter
//! of its own being asked in turn. No impl that a program never gives to the contract makes it an
//! error, so a library's contract stays as it was checked.
//!
//! A generic body with no contract has its calls through a bound resolved the same way, so that a
//! contract that calls it at a type is known to call the type's body.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use yan_core::ast::{Name, TArg, Type};
use yan_core::facts::Body;
use yan_core::type_text;
use yan_diag::Span;

use super::Globals;
use super::inst::{Analysis, At, Dispatch, GenericCall, at_args, tparams};

/// The functions of a trait a call may run.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(super) enum Which {
    /// The one the call names, `Probe.look`.
    One(String),
    /// Any of this trait: a std function calls them through its bound, a `dyn` value's vtable
    /// holds them, and the end of a value's life runs `Drop`'s.
    Any(String),
}

/// A call of a trait's function on a receiver whose type is over the body's type parameters.
#[derive(Clone)]
pub(super) struct Ask {
    pub which: Which,
    pub receiver: Type,
    pub targs: Vec<TArg>,
}

impl Ask {
    pub(super) fn any(tr: &str, receiver: &Type) -> Ask {
        Ask {
            which: Which::Any(tr.to_owned()),
            receiver: receiver.clone(),
            targs: Vec::new(),
        }
    }

    pub(super) fn of(d: &Dispatch) -> Ask {
        Ask {
            which: Which::One(d.name.clone()),
            receiver: d.receiver().clone(),
            targs: d.targs.clone(),
        }
    }

    fn key(&self) -> (Which, String, String) {
        let targs: Vec<String> = (self.targs.iter())
            .map(|a| match a {
                TArg::Type(t) => type_text(t),
                TArg::Nat(n) => n.clone(),
            })
            .collect();
        (
            self.which.clone(),
            type_text(&self.receiver),
            targs.join(", "),
        )
    }
}

/// Who makes a call: the body, or a contract, of the calling function (`None`) or of the function
/// named, which the caller calls there.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) enum By {
    Body,
    Contract(Option<String>),
}

/// A call of a body of the module at its type arguments.
#[derive(Clone)]
pub(super) struct Made {
    pub caller: String,
    pub item: String,
    pub callee: String,
    pub targs: Vec<Option<TArg>>,
    pub at: Span,
    pub by: By,
}

impl Made {
    /// The call `c` in a body.
    pub(super) fn body(c: &GenericCall) -> Made {
        Made {
            caller: c.caller.clone(),
            item: c.item.clone(),
            callee: c.callee.clone(),
            targs: c.targs.clone(),
            at: c.span,
            by: By::Body,
        }
    }
}

/// The calls through a type parameter of each body, by its key; those of a contract name the
/// function it belongs to.
type Asks = HashMap<String, BTreeMap<(Which, String, String), (Ask, Option<String>)>>;

/// An ask of a body at a place in it.
pub(super) struct Asked {
    pub caller: String,
    pub item: String,
    pub ask: Ask,
    pub at: Span,
    pub by: By,
}

/// The traits whose functions a std function may call through a bound on `tr`: `Ord` gives `Eq`
/// too, and a map finds a key by its `Hash` and its `Eq` (10.2).
pub(super) fn through(tr: &str) -> Vec<&str> {
    match tr {
        "Ord" => vec!["Eq", "Ord"],
        "TotalOrd" => vec!["Eq", "Ord", "TotalOrd"],
        "Hash" => vec!["Eq", "Hash"],
        _ => vec![tr],
    }
}

struct Pass<'a, 'm> {
    g: &'a Globals<'m>,
    made: Vec<Made>,
    seen: HashSet<(String, String, Vec<String>, Span, By)>,
    body: Asks,
    contract: Asks,
    grew: bool,
}

impl Pass<'_, '_> {
    fn call(&mut self, m: Made) {
        let targs = (m.targs.iter())
            .map(|a| match a {
                Some(TArg::Type(t)) => type_text(t),
                Some(TArg::Nat(n)) => n.clone(),
                None => "_".to_owned(),
            })
            .collect();
        let id = (
            m.caller.clone(),
            m.callee.clone(),
            targs,
            m.at,
            m.by.clone(),
        );
        if self.seen.insert(id) {
            self.made.push(m);
            self.grew = true;
        }
    }

    /// The ask `a`, whose receiver's type is over the type parameters of its caller: calls of the
    /// bodies the type selects, and an ask of each type parameter it is still about.
    fn place(&mut self, a: Asked) {
        let g = self.g;
        let Some((_, f, outer)) = g.body(&a.caller) else {
            return;
        };
        let own: HashSet<Name> = tparams(f, outer).map(|p| p.name.clone()).collect();
        let mut todo = VecDeque::from([a.ask.receiver.clone()]);
        let mut seen = HashSet::new();
        while let Some(t) = todo.pop_front() {
            if !seen.insert(type_text(&t)) {
                continue;
            }
            if let Type::Named(n) = &t
                && let ([p], true) = (n.path.as_slice(), n.args.is_empty())
                && own.contains(p)
            {
                let ask = Ask {
                    receiver: t.clone(),
                    ..a.ask.clone()
                };
                let (to, whose) = match &a.by {
                    By::Body => (&mut self.body, None),
                    By::Contract(f) => (
                        &mut self.contract,
                        Some(f.clone().unwrap_or_else(|| a.caller.clone())),
                    ),
                };
                let mine = to.entry(a.caller.clone()).or_default();
                self.grew |= mine.insert(ask.key(), (ask, whose)).is_none();
                continue;
            }
            let names = match &a.ask.which {
                Which::One(m) => vec![m.clone()],
                Which::Any(tr) => (g.methods.of_trait_named(tr).into_iter())
                    .map(|m| format!("{tr}.{m}"))
                    .collect(),
            };
            let keys: Vec<String> = (names.iter())
                .filter_map(|m| g.methods.resolve(&g.module, m, &t))
                .collect();
            for key in &keys {
                self.call(Made {
                    caller: a.caller.clone(),
                    item: a.item.clone(),
                    callee: key.clone(),
                    targs: targs_of(g, key, &a.ask.targs, &[Some(&t)]),
                    at: a.at,
                    by: a.by.clone(),
                });
            }
            // A std type, and a type that derives the trait, runs the trait's functions on its
            // parts, and so does the end of any value's life.
            if let Which::Any(tr) = &a.ask.which
                && (keys.is_empty() || tr == "Drop")
            {
                todo.extend(parts(g, &t, tr == "Drop"));
            }
        }
    }

    /// The asks of `m`'s callee, at the types `m` gives it.
    fn at_call(&mut self, m: &Made) {
        for contract in [false, true] {
            let asks = [&self.body, &self.contract][usize::from(contract)].get(&m.callee);
            let asks: Vec<_> = asks.into_iter().flat_map(|a| a.values()).cloned().collect();
            for (ask, whose) in asks {
                let over = |t: &Type| match at_args(self.g, &m.callee, &m.targs, t) {
                    Some(At::Type(t)) => Some(t),
                    _ => None,
                };
                let targs = (ask.targs.iter())
                    .map(|a| match a {
                        TArg::Type(t) => over(t).map(TArg::Type),
                        n => Some(n.clone()),
                    })
                    .collect::<Option<Vec<_>>>();
                let (Some(receiver), Some(targs)) = (over(&ask.receiver), targs) else {
                    continue;
                };
                let by = match whose {
                    Some(f) => By::Contract(Some(f)),
                    None => m.by.clone(),
                };
                self.place(Asked {
                    caller: m.caller.clone(),
                    item: m.item.clone(),
                    ask: Ask {
                        which: ask.which,
                        receiver,
                        targs,
                    },
                    at: m.at,
                    by,
                });
            }
        }
    }
}

/// The type arguments a call of body `key` gives it: none is known where its arguments' types do
/// not say (`Methods::call_targs`).
pub(super) fn targs_of(
    g: &Globals<'_>,
    key: &str,
    targs: &[TArg],
    args: &[Option<&Type>],
) -> Vec<Option<TArg>> {
    let unknown = || {
        g.body(key)
            .map_or(0, |(_, f, outer)| tparams(f, outer).count())
    };
    (g.methods.call_targs(key, targs, args)).unwrap_or_else(|| vec![None; unknown()])
}

/// The types of the values a value of type `t` holds. Only the owned ones for `owned`: a view or a
/// pointer ends without ending what it shows.
fn parts(g: &Globals<'_>, t: &Type, owned: bool) -> Vec<Type> {
    let args = |args: &[TArg]| -> Vec<Type> {
        (args.iter())
            .filter_map(|a| match a {
                TArg::Type(t) => Some(t.clone()),
                TArg::Nat(_) => None,
            })
            .collect()
    };
    match t {
        Type::Named(n) => match g.decl(&n.path.join(".")).map(|d| d.at(&n.args)) {
            Some(Body::Record(fs)) => fs.into_iter().map(|(_, t)| t).collect(),
            Some(Body::Sum(vs)) => (vs.into_iter())
                .flat_map(|(_, fs)| fs)
                .map(|(_, t)| t)
                .collect(),
            Some(Body::Newtype(t)) => vec![t],
            Some(Body::Capability { .. }) => Vec::new(),
            None if owned
                && matches!(
                    n.path.last().map(String::as_str),
                    Some("View" | "MutView" | "StrView" | "Ref" | "Ptr" | "Weak")
                ) =>
            {
                Vec::new()
            }
            None => args(&n.args),
        },
        Type::Tuple(ts) | Type::Union(ts) => ts.clone(),
        Type::Refined { ty, .. } => vec![(**ty).clone()],
        Type::Fn(_) | Type::Dyn(_) => Vec::new(),
    }
}

/// `calls` and the calls that `asks` come to, once every call through a type parameter is resolved
/// at the calls that give the parameter a type.
pub(super) fn resolved(
    g: &Globals<'_>,
    calls: Vec<Made>,
    asks: Vec<Asked>,
    analysis: &mut Analysis,
) -> Vec<Made> {
    let mut p = Pass {
        g,
        made: Vec::new(),
        seen: HashSet::new(),
        body: Asks::new(),
        contract: Asks::new(),
        grew: false,
    };
    calls.into_iter().for_each(|m| p.call(m));
    asks.into_iter().for_each(|a| p.place(a));
    loop {
        p.grew = false;
        let mut i = 0;
        while i < p.made.len() {
            let m = p.made[i].clone();
            i += 1;
            let n = |a: &Asks| a.get(&m.callee).map_or(0, BTreeMap::len);
            if !analysis.charge_at(m.at, &m.item, 1 + n(&p.body) + n(&p.contract)) {
                return p.made;
            }
            p.at_call(&m);
        }
        if !p.grew {
            return p.made;
        }
    }
}
