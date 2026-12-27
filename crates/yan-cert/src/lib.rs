//! The proof-certificate checker for check removal (RFC 0203, R340).
//!
//! In `unchecked-proven` a bounds, overflow or division check may be left out of native code only
//! for a site this crate has accepted a proof for. A prover, which is untrusted, writes a
//! [`Certificate`]: linear invariants at block entries and a derivation for every goal. [`check`]
//! makes the goals itself from backend MIR, replays each derivation with the four rules of D3
//! (combine, round, split, close) in exact `i128`, and searches for nothing. Its only output is a
//! [`Discharged`] token, which borrows the program it checked and names the accepted sites. A
//! backend omits a check only for a site the token names; every other site keeps its check.
//!
//! # The trusted base
//!
//! This crate is the trusted base of check removal, with the MIR types and validator of
//! `yan-mir` and the backend that honours the token (D1, D6). It depends on `yan-mir` and
//! `yan-core` (for [`BuildMode`]) only: no solver, no prover, no other analysis. The prover and
//! the 8.6 solver it shares (#3741) depend on this crate, never the other way round.
//!
//! - [`vc`]: the instruction model of D4 and the hypothesis order of every goal.
//! - [`replay`]: the derivation rules of D3.
//! - [`text`]: the canonical text form of D10.
//!
//! # What is refused
//!
//! A certificate is checked one function at a time, and a function's certificate is accepted or
//! refused whole (D7): any bad derivation, missing or extra goal, misplaced invariant or claimed
//! site the model cannot state refuses it, and every check of that function stays. A refusal is
//! recorded in the token for the `--emit checks` report (D8); it never fails the build.
//!
//! # Status
//!
//! Parked: no build reaches [`check`] yet. The prover pass that writes certificates and
//! `yan build --emit checks` are #4140, and the backend that takes the token is #4142; both wait
//! for the shared solver of #3741. Until then certificates are written by hand, in the tests.

#![warn(missing_docs)]

mod cert;
mod linear;
pub mod replay;
pub mod text;
pub mod vc;

use std::collections::{BTreeMap, BTreeSet};

use yan_core::build_mode::BuildMode;
use yan_mir::{BlockId, Form, FuncId, Program};

pub use cert::{Certificate, Derivation, EdgeKey, End, FuncCert, SiteKey, SiteKind, Step};
pub use linear::{Constraint, LinExpr, Var};
pub use replay::RuleError;
pub use text::ParseError;
pub use vc::{At, Obligation, VcError, obligations};

/// A check site of a program.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Site {
    /// The function.
    pub func: FuncId,
    /// The block.
    pub block: BlockId,
    /// The instruction's index in the block.
    pub inst: u32,
    /// Which guard.
    pub kind: SiteKind,
}

/// Every check site of `program` (D5), whether a certificate could discharge it or not, in
/// function, block and instruction order.
pub fn sites(program: &Program) -> Vec<Site> {
    let mut out = Vec::new();
    for (id, f) in program.funcs.iter().enumerate() {
        out.extend(vc::sites_of(f).into_iter().map(|k| Site {
            func: id as FuncId,
            block: k.block,
            inst: k.inst,
            kind: k.kind,
        }));
    }
    out
}

/// Why a function's certificate was refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reason {
    /// The program fails the MIR validator in backend form (D1); its first violation.
    InvalidProgram(String),
    /// The certificate names a function the program does not have.
    NoFunction,
    /// No verification condition could be made.
    Vc(VcError),
    /// An edge needs derivations the certificate does not give, or gives the wrong number of.
    GoalCount {
        /// The edge or site.
        at: At,
        /// The number of goals it has.
        want: usize,
        /// The number of derivations the certificate gives.
        got: usize,
    },
    /// The certificate gives derivations for an edge whose target has no invariant, or that the
    /// function does not have.
    ExtraEdge(EdgeKey),
    /// A derivation does not refute its goal.
    Rule {
        /// The edge or site.
        at: At,
        /// The goal.
        goal: usize,
        /// What went wrong.
        error: RuleError,
    },
}

/// A refused function certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refusal {
    /// The function, which keeps every check.
    pub func: FuncId,
    /// Why.
    pub reason: Reason,
}

/// The sites whose checks a backend may leave out of `'p`'s program: the checker's only output.
///
/// The fields are private and [`check`] is the only constructor (D6), so no pass, parser or test
/// hook can make one. It borrows the program, which cannot change while the token lives.
///
/// ```compile_fail,E0451
/// let t = yan_cert::Discharged { program: todo!(), sites: Default::default(), refusals: vec![] };
/// ```
///
/// ```compile_fail,E0277
/// let t: yan_cert::Discharged<'static> = Default::default();
/// ```
#[derive(Debug)]
pub struct Discharged<'p> {
    program: &'p Program,
    sites: BTreeSet<Site>,
    refusals: Vec<Refusal>,
}

impl<'p> Discharged<'p> {
    /// The program the token was checked against; the one a backend must compile with it.
    pub fn program(&self) -> &'p Program {
        self.program
    }

    /// Whether the check at `site` may be left out.
    pub fn discharges(&self, site: &Site) -> bool {
        self.sites.contains(site)
    }

    /// The discharged sites, in order.
    pub fn sites(&self) -> impl Iterator<Item = &Site> {
        self.sites.iter()
    }

    /// The refused function certificates, in function order.
    pub fn refusals(&self) -> &[Refusal] {
        &self.refusals
    }
}

/// Check `cert` against `program` in build mode `mode` (D6). Under `checked-all` the token is
/// empty and the certificate is not read. Otherwise each function's certificate is accepted or
/// refused whole (D7).
pub fn check<'p>(program: &'p Program, cert: &Certificate, mode: BuildMode) -> Discharged<'p> {
    let mut out = Discharged {
        program,
        sites: BTreeSet::new(),
        refusals: Vec::new(),
    };
    if mode == BuildMode::CheckedAll || cert.funcs.is_empty() {
        return out;
    }
    let invalid = program
        .validate(Form::Backend)
        .into_iter()
        .next()
        .map(|v| v.to_string());
    for (&id, fc) in &cert.funcs {
        let checked = match &invalid {
            Some(v) => Err(Reason::InvalidProgram(v.clone())),
            None => check_func(program, id, fc),
        };
        match checked {
            Ok(keys) => out.sites.extend(keys.into_iter().map(|k| Site {
                func: id,
                block: k.block,
                inst: k.inst,
                kind: k.kind,
            })),
            Err(reason) => out.refusals.push(Refusal { func: id, reason }),
        }
    }
    out
}

fn check_func(program: &Program, id: FuncId, fc: &FuncCert) -> Result<Vec<SiteKey>, Reason> {
    let f = program.funcs.get(id as usize).ok_or(Reason::NoFunction)?;
    let claimed: BTreeSet<SiteKey> = fc.sites.keys().copied().collect();
    let obls = obligations(f, &fc.invariants, &claimed).map_err(Reason::Vc)?;
    let mut by_at: BTreeMap<At, Vec<Obligation>> = BTreeMap::new();
    for o in obls {
        by_at.entry(o.at).or_default().push(o);
    }
    if let Some(k) = fc
        .edges
        .keys()
        .find(|k| !by_at.contains_key(&At::Edge(**k)))
    {
        return Err(Reason::ExtraEdge(*k));
    }
    for (at, goals) in by_at {
        let ds = match at {
            At::Edge(k) => fc.edges.get(&k),
            At::Site(k) => fc.sites.get(&k),
        };
        let ds = ds.map_or(&[][..], Vec::as_slice);
        if ds.len() != goals.len() {
            return Err(Reason::GoalCount {
                at,
                want: goals.len(),
                got: ds.len(),
            });
        }
        for (o, d) in goals.into_iter().zip(ds) {
            let known = |v| match v {
                Var::Local(n) => matches!(f.locals.get(n as usize), Some(yan_mir::Ty::Int(_))),
                Var::Len(n) => f.locals.get(n as usize) == Some(&yan_mir::Ty::Ptr),
                Var::Fresh(k) => k < o.fresh,
            };
            let mut hyps = o.hyps;
            replay::refute(&mut hyps, d, &known).map_err(|error| Reason::Rule {
                at,
                goal: o.goal,
                error,
            })?;
        }
    }
    Ok(claimed.into_iter().collect())
}

#[cfg(test)]
mod tests;
