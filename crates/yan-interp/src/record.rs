//! The recorder (7.6, R305): `record(caps)` starts logging the operations of the capabilities
//! whose handles it is given (RFC 0176 D3), and `trace()` returns the log as a `Trace`.

use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

use yan_std::registry::{Effect, Id, entry, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, tracewire, value_storage};

/// The field that holds a host handler's identity (RFC 0176 D3, #3678).
const ID: &str = "#id";

static HOSTS: AtomicU64 = AtomicU64::new(0);

/// A host handler `name` with `fields` and a fresh identity, which a recorder matches its
/// operations by (RFC 0176 D3, #3678). A derived handler keeps its parent in field `inner`.
pub(crate) fn host(name: &str, mut fields: Vec<(super::Sym, Value)>) -> Value {
    let id = HOSTS.fetch_add(1, Ordering::Relaxed);
    fields.push((ID.into(), Value::Int(id.into())));
    Value::Data {
        name: name.into(),
        fields,
    }
}

/// The identity of a host handler; none for a handler written in Yan.
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Ident {
    Root(String),
    Net(super::net::HandleKind, usize),
    Stream(usize),
    Made(i128),
    Replay(i128),
}

fn ident(h: &Value) -> Option<Ident> {
    match h {
        Value::Cap(n) => Some(Ident::Root(n.to_string())),
        Value::Net(k, i) => Some(Ident::Net(*k, *i)),
        Value::Seeded { stream, .. } => Some(Ident::Stream(*stream)),
        Value::Data { name, fields } => fields.iter().find_map(|(n, v)| match (&**n, v) {
            (ID, Value::Int(i)) => Some(Ident::Made(*i)),
            // A replay handler and the handlers derived from it stand for one replay.
            ("id", Value::Int(i)) if &**name == crate::replay::HANDLER => Some(Ident::Replay(*i)),
            _ => None,
        }),
        _ => None,
    }
}

/// The identities of `h` and of each handler it derives from, nearest first.
pub(crate) fn lineage(it: &Interp, h: &Value) -> Vec<Ident> {
    let mut out = Vec::new();
    let mut h = h.clone();
    while let Some(i) = ident(&h) {
        out.push(i);
        h = match &h {
            Value::Seeded { stream, .. } => match it.rng_parents[*stream] {
                Some(p) => Value::Seeded {
                    stream: p,
                    seed: it.rngs[p].seed(),
                },
                None => break,
            },
            Value::Data { fields, .. } => match inner(fields) {
                Some(p) => p.clone(),
                None => break,
            },
            _ => break,
        };
    }
    out
}

/// The handler that one with `fields` derives from, if it does.
fn inner(fields: &[(super::Sym, Value)]) -> Option<&Value> {
    (fields.iter().find(|(n, _)| &**n == "inner")).map(|(_, h)| h)
}

/// A task path as a trace names it: indices joined by `.`.
pub(crate) fn task_path(task: &[usize]) -> String {
    task.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(".")
}

struct Entry {
    task: Vec<usize>,
    index: i128,
    /// The capability and its operation.
    what: (&'static str, &'static str),
    args: i128,
    /// The `Outcome` as canonical `Wire` bytes (`tracewire`).
    result: Rc<[u8]>,
}

/// The recorders that are on. Nested recorders each log from their start (#2497): the trace
/// file of `yan run --record` stays complete, and the trace of an in-program `record(caps)`
/// holds the operations of its capabilities since it began.
#[derive(Default)]
pub(crate) struct Recs {
    /// The recorder of `yan run --record` (or of the debugger), which writes the trace file.
    run: Option<Rec>,
    /// The recorders the program made with `record(caps)`, by `Recorder.id`.
    made: Vec<Rec>,
    retained: usize,
}

#[derive(Default)]
pub(crate) struct Rec {
    /// The capabilities whose operations it logs, as `record(caps)` names them; `None` for the
    /// recorder of `yan run --record` (or of the debugger), which logs every operation.
    caps: Option<Vec<String>>,
    /// The handlers `record(caps)` was given, by capability and identity; it logs an operation
    /// run under one of them or under a handler derived from one (RFC 0176 D3, #3678).
    through: Vec<(String, Ident)>,
    entries: Vec<Entry>,
    next: HashMap<Vec<usize>, i128>,
    /// `capability=handler` for each handler an operation ran under and its seeds, as the header
    /// names them.
    bound: yan_rt::tracewire::Bound,
}

/// `std.<module>.<op>` as its capability and operation.
pub(crate) fn split(id: Id) -> (&'static str, &'static str) {
    let mut parts = entry(id).path.splitn(3, '.').skip(1);
    (parts.next().unwrap_or(""), parts.next().unwrap_or(""))
}

/// The toolchain minor that writes a trace; a trace replays on the minor that wrote it (20.2).
pub(crate) fn toolchain() -> String {
    format!(
        "{}.{}",
        env!("CARGO_PKG_VERSION_MAJOR"),
        env!("CARGO_PKG_VERSION_MINOR")
    )
}

/// Whether std function `id` is a capability operation: one a trace records and the wall-clock
/// profile times (R305, R307).
pub(crate) fn is_capability_op(id: Id) -> bool {
    entry(id).effect == Effect::Cap
}

/// The digest of a capability operation's arguments, without its handler; none for a call that
/// is not a capability operation.
pub(crate) fn digest(id: Id, args: &[Value]) -> Option<i128> {
    if !is_capability_op(id) {
        return None;
    }
    let args = args.get(1..).unwrap_or_default();
    Some(yan_rt::tracewire::digest(
        split(id).0,
        args.iter().map(tracewire::to_dyn).collect(),
    ))
}

/// How a trace header names a handler of the host.
pub(crate) const LIVE: &str = "live";

/// How a trace header names `handler`: its binding and its seed, if it has one. `fs.only`,
/// `env.only` and `log.span` derive a handler, which is named as the one it derives from, since
/// its operations end there. A seed is a
/// 64-bit word, a `seeded` handler's `uint64` or a `sim` handler's `int`, so none is dropped
/// (#2504); the header holds each as the `int` with the same bits (`seed_word`).
pub(crate) fn bound(handler: &Value) -> (&str, Option<u64>) {
    match handler {
        Value::Net(k, _) => (k.name(), None),
        Value::Seeded { seed, .. } => ("Seeded", Some(*seed)),
        Value::Cap(_) => (LIVE, None),
        // A header named the bare file map of `fake_fs` so before it had an identity.
        Value::Data { name, .. } if &**name == crate::native::FAKE_FS => ("handler", None),
        Value::Data { fields, .. } if let Some(h) = inner(fields) => bound(h),
        Value::Data { name, fields } => (
            name.strip_prefix('#').unwrap_or(name),
            fields.iter().find_map(|(n, v)| match (n.as_str(), v) {
                ("seed", Value::Int(s)) => u64::try_from(*s)
                    .ok()
                    .or_else(|| i64::try_from(*s).ok().map(|s| s as u64)),
                _ => None,
            }),
        ),
        _ => ("handler", None),
    }
}

/// A seed as `TraceHeader.seeds` holds it, and as the trace file's `Int` does: the `int` with
/// the seed's 64 bits, so a `uint64` seed of 2^63 or more reads as negative (#2504).
pub(crate) fn seed_word(seed: u64) -> i128 {
    i128::from(seed as i64)
}

impl Recs {
    /// The recorders of a run, with the trace file's when `run` is set.
    pub(crate) fn new(run: bool) -> Self {
        Self {
            run: run.then(Rec::default),
            made: Vec::new(),
            retained: 0,
        }
    }

    pub(crate) fn on(&self) -> bool {
        self.run.is_some() || !self.made.is_empty()
    }

    /// `record(caps)`: a fresh recorder of the capabilities `caps` beside those that are on; its
    /// `Recorder.id`.
    fn start(&mut self, caps: Vec<String>, heap: usize, limit: usize) -> R<usize> {
        let names = caps.iter().map(|c| c.len() + std::mem::size_of::<String>());
        self.reserve(
            1,
            std::mem::size_of::<Rec>() + names.sum::<usize>(),
            heap,
            limit,
        )?;
        self.made.push(Rec {
            caps: Some(caps),
            ..Rec::default()
        });
        Ok(self.made.len() - 1)
    }

    fn reserve(&mut self, count: usize, width: usize, heap: usize, limit: usize) -> R<()> {
        let left = heap.min(limit.saturating_sub(self.retained));
        self.retained = self
            .retained
            .checked_add(crate::allocation(count, width, left)?)
            .ok_or(crate::Stop::Limit("heap"))?;
        Ok(())
    }

    /// Logs one operation run under a handler the header names `bound`, in every recorder that
    /// is on, its result after the capability's redaction hook (`yan_rt::tracewire::HOOKS`): a
    /// `Secret` is recorded as the hash of its content.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn log(
        &mut self,
        id: Id,
        bound: (&str, Option<u64>),
        lineage: &[Ident],
        task: &[usize],
        args: i128,
        r: &Result<Value, Value>,
        heap: usize,
        limit: usize,
    ) -> R<()> {
        let capability = split(id).0;
        let per_rec = std::mem::size_of::<Entry>()
            + std::mem::size_of::<Vec<usize>>()
            + 2 * std::mem::size_of::<i128>()
            + 2 * std::mem::size_of::<String>()
            + bound.0.len()
            + capability.len()
            + 1
            + std::mem::size_of_val(task).saturating_mul(2);
        let count = self
            .made
            .iter()
            .filter(|r| r.logs(capability, lineage))
            .count()
            + usize::from(self.run.is_some());
        if count == 0 {
            return Ok(());
        }
        let entries = crate::allocation(
            count,
            per_rec,
            heap.min(limit.saturating_sub(self.retained)),
        )?;
        let working = heap.saturating_sub(entries);
        // Conversion keeps a Dyn tree live while encoding. Allow for the Val wrappers,
        // wire tags, buffer growth, and the later copy into Rc. Scalar outcomes and the
        // fixed schema also need scratch space when the value has no retained children.
        const CODEC_SCRATCH: usize = 4096;
        let available = working
            .checked_sub(CODEC_SCRATCH)
            .ok_or(crate::Stop::Limit("heap"))?;
        if !(r.is_ok() && tracewire::is_handler_op(id)) {
            let mut budget = available / 8;
            let v = match r {
                Ok(v) | Err(v) => v,
            };
            value_storage::value(v, &mut budget, true)?;
        }
        let result = match r {
            Ok(_) if tracewire::is_handler_op(id) => tracewire::handler_outcome(capability),
            _ => tracewire::outcome(capability, r),
        };
        crate::allocation(
            1,
            result
                .capacity()
                .saturating_add(result.len())
                .saturating_add(2 * std::mem::size_of::<usize>()),
            working,
        )?;
        self.reserve(
            1,
            entries.saturating_add(result.len() + 2 * std::mem::size_of::<usize>()),
            heap,
            limit,
        )?;
        let result: Rc<[u8]> = result.into();
        // The debugger indexes the operations of its own recording, the trace file's.
        if let Some(index) = self
            .run
            .as_mut()
            .map(|rec| rec.log(id, bound, task, args, &result))
            && crate::cov::mode() == crate::cov::Mode::Debug
        {
            let (capability, op) = split(id);
            crate::debug::sink::cap(task_path(task), index, capability, op);
        }
        for rec in self.made.iter_mut().filter(|r| r.logs(capability, lineage)) {
            rec.log(id, bound, task, args, &result);
        }
        Ok(())
    }

    /// The run records a trace file.
    pub(crate) fn to_file(&self) -> bool {
        self.run.is_some()
    }

    /// Logs in the trace file how a wait of `task` ended (`waits`).
    pub(crate) fn log_wait(
        &mut self,
        task: &[usize],
        op: &'static str,
        result: Vec<u8>,
        heap: usize,
        limit: usize,
    ) -> R<()> {
        if self.run.is_none() {
            return Ok(());
        }
        let bytes = result.len() + 2 * std::mem::size_of_val(task);
        self.reserve(1, std::mem::size_of::<Entry>() + bytes, heap, limit)?;
        let what = (yan_rt::waits::CAPABILITY, op);
        let index = (self.run.as_mut()).map(|rec| rec.push(task, what, 0, &result.into()));
        if let Some(index) = index
            && crate::cov::mode() == crate::cov::Mode::Debug
        {
            crate::debug::sink::cap(task_path(task), index, what.0, op);
        }
        Ok(())
    }

    /// The trace file `yan run --record` writes (7.6), when the run records one.
    pub(crate) fn file(&self, heap: usize) -> R<Option<Vec<u8>>> {
        if let Some(rec) = &self.run {
            rec.check_output(heap, 6)?;
            Ok(Some(rec.file()))
        } else {
            Ok(None)
        }
    }
}

impl Rec {
    /// Whether it logs an operation of `capability` run under a handler of `lineage`.
    fn logs(&self, capability: &str, lineage: &[Ident]) -> bool {
        self.caps.is_none()
            || self
                .through
                .iter()
                .any(|(c, i)| c == capability && lineage.contains(i))
    }

    /// Logs one operation and its recorded `result`; its index in its task.
    fn log(
        &mut self,
        id: Id,
        bound: (&str, Option<u64>),
        task: &[usize],
        args: i128,
        result: &Rc<[u8]>,
    ) -> i128 {
        self.bind(split(id).0, bound);
        self.push(task, split(id), args, result)
    }

    fn push(
        &mut self,
        task: &[usize],
        what: (&'static str, &'static str),
        args: i128,
        result: &Rc<[u8]>,
    ) -> i128 {
        let next = self.next.entry(task.to_vec()).or_default();
        let index = *next;
        *next += 1;
        self.entries.push(Entry {
            task: task.to_vec(),
            index,
            what,
            args,
            result: result.clone(),
        });
        index
    }

    fn bind(&mut self, capability: &str, (name, seed): (&str, Option<u64>)) {
        self.bound.note(&format!("{capability}={name}"), seed);
    }

    /// The encoded file temporarily holds several copies; the in-program trace shares results.
    fn check_output(&self, heap: usize, copies: usize) -> R<()> {
        let mut left = heap;
        for e in &self.entries {
            value_storage::take(&mut left, 1, std::mem::size_of::<Value>() * 16 + 64)?;
            value_storage::take(&mut left, e.task.len(), 24)?;
            if copies > 0 {
                value_storage::take(&mut left, e.result.len(), copies)?;
            }
        }
        Ok(())
    }

    /// The trace file `yan run --record` writes (7.6): header, then every entry.
    fn file(&self) -> Vec<u8> {
        yan_rt::tracewire::file(&yan_rt::tracewire::File {
            toolchain: &toolchain(),
            build: &yan_rt::tracewire::build(),
            bound: &self.bound,
            entries: self
                .entries
                .iter()
                .map(|e| {
                    let (capability, op) = e.what;
                    (
                        task_path(&e.task),
                        e.index,
                        capability.into(),
                        op.into(),
                        e.args,
                        e.result.to_vec(),
                    )
                })
                .collect(),
        })
    }

    fn trace(&self) -> Value {
        let entries = self
            .entries
            .iter()
            .map(|e| {
                let (capability, op) = e.what;
                let task = task_path(&e.task);
                Value::Data {
                    name: crate::std_origin::name("test", "TraceEntry"),
                    fields: vec![
                        ("task".into(), Value::Str(task.into())),
                        ("index".into(), Value::Int(e.index)),
                        ("capability".into(), Value::Str(capability.into())),
                        ("op".into(), Value::Str(op.into())),
                        ("args".into(), Value::Int(e.args)),
                        ("result".into(), Value::Bytes(e.result.clone())),
                    ],
                }
            })
            .collect();
        let strs =
            |xs: &[String]| Value::List(xs.iter().map(|x| Value::Str(x.as_str().into())).collect());
        let build = yan_rt::tracewire::build();
        let header = Value::Data {
            name: crate::std_origin::name("test", "TraceHeader"),
            fields: vec![
                ("toolchain".into(), Value::Str(toolchain().into())),
                ("roots".into(), strs(&build.roots)),
                ("edition".into(), Value::Str(build.edition.as_str().into())),
                ("bindings".into(), strs(self.bound.bindings())),
                (
                    "seeds".into(),
                    Value::List(
                        self.bound
                            .seeds()
                            .into_iter()
                            .map(|s| Value::Int(seed_word(s)))
                            .collect(),
                    ),
                ),
            ],
        };
        Value::Data {
            name: crate::std_origin::name("test", "Trace"),
            fields: vec![
                ("header".into(), header),
                ("entries".into(), Value::List(entries)),
            ],
        }
    }
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_RECORD,
        Bind::Cap(|it, a| {
            let [Value::List(xs)] = a else {
                return bad_args(STD_TEST_RECORD);
            };
            let mut caps = Vec::with_capacity(xs.len());
            for x in xs {
                let Value::Str(c) = x else {
                    return bad_args(STD_TEST_RECORD);
                };
                caps.push(c.to_string());
            }
            let id = it.recs.start(caps, it.remaining_heap(), it.heap_limit())?;
            Ok(Value::Data {
                name: crate::std_origin::name("test", "Recorder"),
                fields: vec![("id".into(), Value::Int(id as i128))],
            })
        }),
    ),
    (
        STD_TEST_RECORD_THROUGH,
        Bind::Cap(|it, a| match a {
            [Value::Data { fields, .. }, Value::Str(c), h] => match fields.first() {
                Some((_, Value::Int(id))) => {
                    let Some(r) = usize::try_from(*id)
                        .ok()
                        .filter(|&r| r < it.recs.made.len())
                    else {
                        return bad_args(STD_TEST_RECORD_THROUGH);
                    };
                    // A handler written in Yan has no host identity, so it adds nothing.
                    let Some(i) = ident(h) else {
                        return Ok(Value::Unit);
                    };
                    let (heap, limit) = (it.remaining_heap(), it.heap_limit());
                    let width = std::mem::size_of::<(String, Ident)>() + c.len();
                    it.recs.reserve(1, width, heap, limit)?;
                    it.recs.made[r].through.push((c.to_string(), i));
                    Ok(Value::Unit)
                }
                _ => bad_args(STD_TEST_RECORD_THROUGH),
            },
            _ => bad_args(STD_TEST_RECORD_THROUGH),
        }),
    ),
    (
        STD_TEST_TRACE,
        Bind::Cap(|it, a| match a {
            [Value::Data { fields, .. }] => match fields.first() {
                Some((_, Value::Int(id))) => {
                    match usize::try_from(*id).ok().and_then(|i| it.recs.made.get(i)) {
                        Some(rec) => {
                            rec.check_output(it.remaining_heap(), 0)?;
                            Ok(rec.trace())
                        }
                        None => bad_args(STD_TEST_TRACE),
                    }
                }
                _ => bad_args(STD_TEST_TRACE),
            },
            _ => bad_args(STD_TEST_TRACE),
        }),
    ),
];

/// The capabilities a test recorder names: every one a trace records.
#[cfg(test)]
fn all() -> Vec<String> {
    ["rand", "cluster", "metrics"].map(String::from).into()
}

/// The handler every test operation runs under.
#[cfg(test)]
fn t() -> [Ident; 1] {
    [Ident::Root("t".into())]
}

/// A recorder of `all()`, given the test handler of each.
#[cfg(test)]
fn start_all(recs: &mut Recs) -> usize {
    let id = recs.start(all(), usize::MAX, usize::MAX).unwrap();
    recs.made[id].through = all().into_iter().map(|c| (c, t()[0].clone())).collect();
    id
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_capability_operation_has_a_redaction_hook() {
        let missing: Vec<&str> = yan_std::registry::ENTRIES
            .iter()
            .enumerate()
            .filter(|(_, e)| e.effect == Effect::Cap)
            .map(|(i, _)| split(Id(i as u16)).0)
            .filter(|c| yan_rt::tracewire::hook(c).is_none())
            .collect();
        assert!(missing.is_empty(), "no redaction hook: {missing:?}");
    }

    /// Nested recorders each log every operation from their start (#2497): `--record`'s keeps
    /// what came before the program's `record()`, and the program's ids do not count it.
    #[test]
    fn nested_recorders_each_log_from_their_start() {
        let mut recs = Recs::new(true);
        let ok = Ok(Value::Int(4));
        let below = |recs: &mut Recs, task: &[usize]| {
            recs.log(
                STD_RAND_BELOW,
                ("Seeded", Some(3)),
                &t(),
                task,
                0,
                &ok,
                usize::MAX,
                usize::MAX,
            )
            .unwrap();
        };
        below(&mut recs, &[]);
        assert_eq!(start_all(&mut recs), 0);
        below(&mut recs, &[]);
        assert_eq!(start_all(&mut recs), 1);
        below(&mut recs, &[]);
        below(&mut recs, &[0]);
        let count = |r: &Rec| r.entries.len();
        let run = recs.run.as_ref().expect("the run's recorder");
        assert_eq!(
            (count(run), count(&recs.made[0]), count(&recs.made[1])),
            (4, 3, 2)
        );
        let indices: Vec<(Vec<usize>, i128)> = recs.made[1]
            .entries
            .iter()
            .map(|e| (e.task.clone(), e.index))
            .collect();
        assert_eq!(indices, [(vec![], 0), (vec![0], 0)]);
        assert_eq!(recs.made[1].bound.bindings(), ["rand=Seeded"]);
        assert_eq!(recs.made[1].bound.seeds(), [3]);
        assert!(Recs::new(false).file(usize::MAX).unwrap().is_none());
    }

    /// A seed that does not fit an `int`, a `seeded` handler's `uint64` of 2^63 or more, is kept
    /// in the header as the `int` with its bits, as native code keeps it (#2504).
    #[test]
    fn a_seed_beyond_an_int_is_kept_with_its_bits() {
        let seeded = |s: i128| Value::Data {
            name: "Seeded".into(),
            fields: vec![("seed".into(), Value::Int(s))],
        };
        assert_eq!(bound(&seeded(u64::MAX.into())), ("Seeded", Some(u64::MAX)));
        assert_eq!(bound(&seeded(-5)), ("Seeded", Some(-5i64 as u64)));
        assert_eq!(bound(&seeded(1 << 64)).1, None);
        let mut recs = Recs::new(true);
        let id = start_all(&mut recs);
        recs.log(
            STD_RAND_BELOW,
            ("Seeded", Some(1 << 63)),
            &t(),
            &[],
            0,
            &Ok(Value::Int(4)),
            usize::MAX,
            usize::MAX,
        )
        .unwrap();
        let Value::Data { fields, .. } = recs.made[id].trace() else {
            panic!("a trace")
        };
        let Value::Data { fields: header, .. } = &fields[0].1 else {
            panic!("a header")
        };
        assert!(matches!(&header[4].1, Value::List(xs)
            if matches!(xs[..], [Value::Int(s)] if s == i128::from(i64::MIN))));
    }

    /// A `rand` seed and a `sim` seed with the same bits are both in the header, each with its
    /// binding, never merged by value (#2512).
    #[test]
    fn seeds_of_different_bindings_are_not_merged() {
        let mut recs = Recs::new(false);
        let id = start_all(&mut recs);
        let ok = Ok(Value::Int(4));
        recs.log(
            STD_CLUSTER_NODES,
            ("Sim", Some(7)),
            &t(),
            &[],
            0,
            &ok,
            usize::MAX,
            usize::MAX,
        )
        .unwrap();
        recs.log(
            STD_RAND_BELOW,
            ("Seeded", Some(7)),
            &t(),
            &[],
            0,
            &ok,
            usize::MAX,
            usize::MAX,
        )
        .unwrap();
        recs.log(
            STD_RAND_BELOW,
            ("Seeded", Some(9)),
            &t(),
            &[],
            0,
            &ok,
            usize::MAX,
            usize::MAX,
        )
        .unwrap();
        recs.log(
            STD_RAND_BELOW,
            ("Seeded", Some(7)),
            &t(),
            &[],
            0,
            &ok,
            usize::MAX,
            usize::MAX,
        )
        .unwrap();
        let rec = &recs.made[id];
        assert_eq!(rec.bound.bindings(), ["cluster=Sim", "rand=Seeded"]);
        assert_eq!(rec.bound.seeds(), [7, 7, 9]);
    }

    /// A recorder logs only the operations run through the handlers it was given or derived from
    /// them, and its header names only their bindings; the run's recorder still logs every one
    /// (RFC 0176 D3, R1470).
    #[test]
    fn a_recorder_logs_only_the_handlers_it_was_given() {
        let mut recs = Recs::new(true);
        let id = recs
            .start(vec!["metrics".into()], usize::MAX, usize::MAX)
            .unwrap();
        let m = Ident::Root("m".into());
        recs.made[id].through = vec![("metrics".into(), m.clone())];
        let ok = Ok(Value::Int(4));
        let other = [Ident::Root("other".into())];
        for (op, lineage) in [
            (STD_RAND_BELOW, &[m.clone()][..]),
            (STD_METRICS_COUNTER, &[m.clone()][..]),
            (STD_METRICS_COUNTER, &other[..]),
            (STD_RAND_BELOW, &[Ident::Made(1), m.clone()][..]),
        ] {
            recs.log(
                op,
                ("H", None),
                lineage,
                &[],
                0,
                &ok,
                usize::MAX,
                usize::MAX,
            )
            .unwrap();
        }
        let rec = &recs.made[id];
        assert_eq!(recs.run.as_ref().map(|r| r.entries.len()), Some(4));
        let logged: Vec<(&str, i128)> = rec.entries.iter().map(|e| (e.what.0, e.index)).collect();
        assert_eq!(logged, [("metrics", 0)]);
        assert_eq!(rec.bound.bindings(), ["metrics=H"]);
    }

    #[test]
    fn the_digest_of_a_counter_matches_the_native_runtime() {
        let args = [Value::Int(0), Value::Str("hits".into()), Value::Int(2)];
        assert_eq!(
            digest(STD_METRICS_COUNTER, &args),
            Some(7_801_101_558_306_293_586)
        );
    }

    #[test]
    fn the_digest_of_a_command_matches_the_native_runtime() {
        let cmd = crate::proc::command(
            Value::Str("git".into()),
            Value::List([Value::Str("--version".into())].into_iter().collect()),
        );
        assert_eq!(
            digest(STD_PROC_RUN, &[Value::Unit, cmd]),
            Some(1_127_572_574_985_189_565)
        );
    }
}

#[cfg(test)]
#[test]
fn recorder_fanout_is_reserved_before_any_entry_is_added() {
    let mut recs = Recs::new(true);
    start_all(&mut recs);
    start_all(&mut recs);
    let result = recs.log(
        STD_RAND_BELOW,
        ("Seeded", None),
        &t(),
        &[],
        0,
        &Ok(Value::Int(4)),
        256,
        256,
    );
    assert!(matches!(result, Err(crate::Stop::Limit("heap"))));
    assert!(recs.run.as_ref().unwrap().entries.is_empty());
    assert!(recs.made.iter().all(|r| r.entries.is_empty()));
}

#[cfg(test)]
#[test]
fn recorder_rejects_a_result_whose_encoding_buffers_cannot_overlap() {
    let value = Ok(Value::Bytes(vec![0; 16 * 1024].into()));
    let mut recs = Recs::new(true);
    let record = |recs: &mut Recs, bytes| {
        recs.log(
            STD_RAND_BELOW,
            ("Seeded", None),
            &t(),
            &[],
            0,
            &value,
            bytes,
            usize::MAX,
        )
    };
    assert!(matches!(
        record(&mut recs, 24 * 1024),
        Err(crate::Stop::Limit("heap"))
    ));
    assert!(recs.run.as_ref().unwrap().entries.is_empty());
    record(&mut recs, 256 * 1024).unwrap();
    assert_eq!(recs.run.as_ref().unwrap().entries.len(), 1);
}
