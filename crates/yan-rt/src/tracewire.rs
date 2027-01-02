//! The canonical `Wire` bytes of a trace (7.6, R305), shared by both backends: a capability
//! result as an `Outcome`, an argument digest, and a whole trace file. All use fixed schemas, so
//! a result decodes without knowing its type. Every value passes its capability's redaction hook
//! ([`redact`]) before it is encoded, and the build a trace was recorded on ([`Build`]) heads the
//! file.

use crate::os::Mutex;
#[allow(unused_imports)]
use crate::os::prelude::*;

use crate::wire::{Def, Limits, Schema, Schemas, Val, decode, encode};

fn dyn_() -> Schema {
    Schema::Named("Dyn".into())
}

fn list_of_dyn() -> Schema {
    Schema::List(Box::new(dyn_()))
}

/// Variant indices of `Dyn`, in declaration order.
pub const UNIT: usize = 0;
pub const BOOL: usize = 1;
pub const INT: usize = 2;
pub const FLOAT: usize = 3;
pub const CHAR: usize = 4;
pub const STR: usize = 5;
pub const BYTES: usize = 6;
pub const LIST: usize = 7;
pub const TUPLE: usize = 8;
pub const SET: usize = 9;
pub const DICT: usize = 10;
pub const DATA: usize = 11;
pub const SECRET: usize = 12;
pub const WIDE: usize = 13;
pub const DURATION: usize = 14;
pub const INSTANT: usize = 15;
pub const MONO: usize = 16;
pub const OPAQUE: usize = 17;

/// The `Dyn` of a record or of a variant of a sum: `Data` named `name`, with its fields in order.
pub fn data(name: &str, fields: Vec<(&str, Val)>) -> Val {
    Val::Variant(
        DATA,
        vec![
            Val::Str(name.into()),
            Val::List(
                fields
                    .into_iter()
                    .map(|(n, v)| Val::Tuple(vec![Val::Str(n.into()), v]))
                    .collect(),
            ),
        ],
    )
}

fn field(n: &str, t: Schema) -> (String, Schema) {
    (n.into(), t)
}

pub fn schemas(root: &str) -> Schemas {
    let v = |n: &str, f: Vec<(String, Schema)>| (n.to_owned(), f);
    let dyn_def = Def::Sum(vec![
        v("Unit", vec![]),
        v("Bool", vec![field("value", Schema::Bool)]),
        v("Int", vec![field("value", Schema::Int)]),
        v("Float", vec![field("value", Schema::Float)]),
        v("Char", vec![field("value", Schema::Char)]),
        v("Str", vec![field("value", Schema::Str)]),
        v("Bytes", vec![field("value", Schema::Bytes)]),
        v("List", vec![field("items", list_of_dyn())]),
        v("Tuple", vec![field("items", list_of_dyn())]),
        v("Set", vec![field("items", list_of_dyn())]),
        v(
            "Dict",
            vec![field(
                "items",
                Schema::List(Box::new(Schema::Tuple(vec![dyn_(), dyn_()]))),
            )],
        ),
        v(
            "Data",
            vec![
                field("name", Schema::Str),
                field(
                    "fields",
                    Schema::List(Box::new(Schema::Tuple(vec![Schema::Str, dyn_()]))),
                ),
            ],
        ),
        // A `Secret[T]` is recorded as the hash of its content (17.4), never the content.
        v("Secret", vec![field("hash", Schema::Bytes)]),
        // An integer beyond 64 bits, in decimal.
        v("Wide", vec![field("value", Schema::Str)]),
        v("Duration", vec![field("nanos", Schema::Int)]),
        v("Instant", vec![field("nanos", Schema::Int)]),
        v("Mono", vec![field("nanos", Schema::Int)]),
        // A value with no recorded form; replay of it is refused.
        v("Opaque", vec![field("kind", Schema::Str)]),
    ]);
    let outcome = Def::Sum(vec![
        v("Ok", vec![field("value", dyn_())]),
        v("Fail", vec![field("value", dyn_())]),
    ]);
    let entry = Def::Record(vec![
        field("task", Schema::Str),
        field("index", Schema::Int),
        field("capability", Schema::Str),
        field("op", Schema::Str),
        field("args", Schema::Int),
        field("result", Schema::Bytes),
    ]);
    let file = Def::Record(vec![
        field("toolchain", Schema::Str),
        field("roots", Schema::List(Box::new(Schema::Str))),
        field("edition", Schema::Str),
        field("bindings", Schema::List(Box::new(Schema::Str))),
        field("seeds", Schema::List(Box::new(Schema::Int))),
        field(
            "entries",
            Schema::List(Box::new(Schema::Named("Entry".into()))),
        ),
    ]);
    Schemas {
        root: root.into(),
        defs: [
            ("Dyn".to_owned(), dyn_def),
            ("Outcome".to_owned(), outcome),
            ("Entry".to_owned(), entry),
            ("File".to_owned(), file),
        ]
        .into(),
        elems: Vec::new(),
    }
}

/// What a capability's redaction hook (7.6) keeps of the values its operations exchange, before
/// they are recorded or digested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Redaction {
    /// Every value as it is, except that a `Secret[T]` keeps only the hash of its content (17.4).
    /// The results of the built-in capabilities are ones `yan replay` reproduces (7.1), so the
    /// hook may drop nothing else: a redacted result cannot be fed back.
    Secrets,
}

/// The redaction hook of each built-in capability, by the name a trace entry gives it, sorted.
/// A capability operation of std whose capability is missing here is a toolchain bug; the
/// interpreter's tests check the table against the registry.
pub const HOOKS: &[(&str, Redaction)] = &[
    ("cluster", Redaction::Secrets),
    ("crypto_rand", Redaction::Secrets),
    ("env", Redaction::Secrets),
    ("fault", Redaction::Secrets),
    ("fs", Redaction::Secrets),
    ("io", Redaction::Secrets),
    ("log", Redaction::Secrets),
    ("metrics", Redaction::Secrets),
    ("net", Redaction::Secrets),
    ("proc", Redaction::Secrets),
    ("rand", Redaction::Secrets),
    ("sched", Redaction::Secrets),
    ("time", Redaction::Secrets),
    ("toolchain", Redaction::Secrets),
];

/// The redaction hook of `capability`.
pub fn hook(capability: &str) -> Option<Redaction> {
    HOOKS
        .binary_search_by(|(c, _)| (*c).cmp(capability))
        .ok()
        .map(|i| HOOKS[i].1)
}

/// A `Secret` whose content, the `Dyn` `content`, has not passed a redaction hook yet. Only
/// [`redact`] turns it into what a trace holds; encoding it before that fails, so a content never
/// reaches the bytes.
pub fn unredacted_secret(content: Val) -> Val {
    Val::Variant(SECRET, vec![content])
}

/// The hash a trace holds for a secret's content: BLAKE3 in key-derivation mode, with a context
/// of its own, over the canonical bytes of the content's `Dyn`.
fn secret_hash(content: &Val) -> Vec<u8> {
    let bytes = encode(&schemas("Dyn"), content).expect("a value of the fixed schema");
    blake3::derive_key("yan 2026-12-02 trace secret hash (7.6, 17.4)", &bytes).to_vec()
}

/// `v` as the hook `r` lets a trace hold it.
fn apply(r: Redaction, v: Val) -> Val {
    match (r, v) {
        (Redaction::Secrets, Val::Variant(SECRET, mut f)) => match f.pop() {
            Some(Val::Bytes(h)) if f.is_empty() => Val::Variant(SECRET, vec![Val::Bytes(h)]),
            Some(content) if f.is_empty() => {
                Val::Variant(SECRET, vec![Val::Bytes(secret_hash(&content))])
            }
            other => Val::Variant(SECRET, f.into_iter().chain(other).collect()),
        },
        (r, Val::Variant(k, f)) => Val::Variant(k, f.into_iter().map(|x| apply(r, x)).collect()),
        (r, Val::List(xs)) => Val::List(xs.into_iter().map(|x| apply(r, x)).collect()),
        (r, Val::Tuple(xs)) => Val::Tuple(xs.into_iter().map(|x| apply(r, x)).collect()),
        (r, Val::Record(xs)) => Val::Record(xs.into_iter().map(|x| apply(r, x)).collect()),
        (_, v) => v,
    }
}

/// The `Dyn` `v`, exchanged by an operation of `capability`, as its redaction hook lets a trace
/// hold it.
pub fn redact(capability: &str, v: Val) -> Val {
    let r = hook(capability).unwrap_or_else(|| {
        panic!("capability `{capability}` has no redaction hook (tracewire::HOOKS)")
    });
    apply(r, v)
}

/// The text a replayed secret holds in place of its content, which the trace does not have: a
/// NUL, which no environment variable can hold, then a tag and the recorded hash in hex.
/// `expose` of such a secret panics `diverged` on both backends.
pub fn redacted_text(hash: &[u8]) -> String {
    let hex: String = hash.iter().map(|b| format!("{b:02x}")).collect();
    format!("{REDACTED}{hex}")
}

const REDACTED: &str = "\0yan:redacted:";

/// Whether `s` is the text of a replayed, redacted secret.
pub fn is_redacted(s: &str) -> bool {
    s.starts_with(REDACTED)
}

/// The message of the `diverged` panic of `expose` on a replayed, redacted secret.
pub const REDACTED_EXPOSE: &str =
    "`expose` of a replayed secret: the trace holds only the hash of its content (7.6, 17.4)";

/// The canonical bytes of the outcome of an operation of `capability` whose value is the `Dyn`
/// `v`, after the capability's redaction hook.
pub fn outcome(capability: &str, ok: bool, v: Val) -> Vec<u8> {
    let k = usize::from(!ok);
    encode(
        &schemas("Outcome"),
        &Val::Variant(k, vec![redact(capability, v)]),
    )
    .expect("a value of the fixed schema")
}

/// The outcome in `bytes`: whether it succeeded, and its `Dyn` value.
pub fn from_outcome(bytes: &[u8]) -> Option<(bool, Val)> {
    let Val::Variant(k, mut f) = decode(&schemas("Outcome"), bytes, Limits::default()).ok()? else {
        return None;
    };
    Some((k == 0, f.pop()?))
}

/// The digest of the arguments of an operation of `capability` (its handler excluded): FNV-1a of
/// the canonical bytes of the `Dyn` list of the arguments after the capability's redaction hook,
/// so both backends agree on it.
pub fn digest(capability: &str, args: Vec<Val>) -> i128 {
    let args = redact(capability, Val::Variant(LIST, vec![Val::List(args)]));
    let bytes = encode(&schemas("Dyn"), &args).expect("a value of the fixed schema");
    let mut h = 0xcbf2_9ce4_8422_2325_u64;
    for b in bytes {
        h = (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    i128::from(h >> 1)
}

/// The build a trace is recorded on, which its header names besides the toolchain minor (7.6):
/// the edition of the package (20.4), and the identity hashes (3.6, R348) of the run's root
/// items, the functions the run started from. An identity hash, not the salted one, because a
/// trace replays on every patch of the minor that wrote it (20.2) and the header names the minor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Build {
    pub edition: String,
    pub roots: Vec<String>,
}

/// The edition of a module outside every package, and of a run no driver described: the edition
/// in progress (20.4).
pub const NEXT_EDITION: &str = "next";

static BUILD: Mutex<Option<Build>> = Mutex::new(None);

/// Names the build of the run about to start; the driver calls it once per run, before `main`.
pub fn set_build(b: Build) {
    *BUILD.lock().expect("the build of the run") = Some(b);
}

/// The build of the current run: the `next` edition and no root items when no driver named it.
pub fn build() -> Build {
    BUILD
        .lock()
        .expect("the build of the run")
        .clone()
        .unwrap_or_else(|| Build {
            edition: NEXT_EDITION.into(),
            roots: Vec::new(),
        })
}

/// The handlers a recording's operations ran under, as its header names them (7.6), the one
/// record both backends keep: each `capability=handler` binding once, in first-use order, and
/// each seed once for each binding it seeds. A seed is keyed by its binding, never by its bits
/// alone, so a `rand` seed and a `sim` seed with the same 64 bits are both kept (#2512).
#[derive(Clone, Debug, Default)]
pub struct Bound {
    bindings: Vec<String>,
    /// Each seed with the index of its binding in `bindings`, in first-use order.
    seeds: Vec<(usize, u64)>,
}

impl Bound {
    /// Notes that an operation ran under `binding` (`capability=handler`), seeded by `seed`.
    pub fn note(&mut self, binding: &str, seed: Option<u64>) {
        let b = match self.bindings.iter().position(|x| x == binding) {
            Some(b) => b,
            None => {
                self.bindings.push(binding.to_owned());
                self.bindings.len() - 1
            }
        };
        if let Some(s) = seed
            && !self.seeds.contains(&(b, s))
        {
            self.seeds.push((b, s));
        }
    }

    pub fn bindings(&self) -> &[String] {
        &self.bindings
    }

    /// The header's seeds: the seeds of each binding, all 64 bits, in the order of `bindings`
    /// and, within one binding, of first use (#2504, #2512). The header's `Int` holds each as
    /// the signed word with the same bits, so a seed of 2^63 or more is kept, and a seed below
    /// 2^63 has the bytes it always had.
    pub fn seeds(&self) -> Vec<u64> {
        let mut seeds = self.seeds.clone();
        seeds.sort_by_key(|&(b, _)| b);
        seeds.into_iter().map(|(_, s)| s).collect()
    }
}

/// A trace file: the header and each entry, as `Wire` bytes.
pub struct File<'a> {
    pub toolchain: &'a str,
    pub build: &'a Build,
    pub bound: &'a Bound,
    /// Each entry's task path, index, capability, operation, argument digest and result.
    pub entries: Vec<(String, i128, String, String, i128, Vec<u8>)>,
}

/// What a replay takes from a trace file.
pub struct Trace {
    /// The identity hashes of the root items its header names.
    pub roots: Vec<String>,
    pub entries: Vec<TraceEntry>,
}

/// One entry of a [`Trace`], in the order of its task.
pub struct TraceEntry {
    pub task: String,
    pub capability: String,
    pub op: String,
    pub args: i128,
    pub result: Vec<u8>,
}

/// Reads the file `bytes` that toolchain minor `toolchain` is to replay.
pub fn read(bytes: &[u8], toolchain: &str) -> Result<Trace, String> {
    let lim = Limits {
        depth: 16,
        bytes: bytes.len(),
        len: usize::MAX,
    };
    let strs = |v: Val| match v {
        Val::List(xs) => (xs.into_iter())
            .map(|x| match x {
                Val::Str(s) => Some(s),
                _ => None,
            })
            .collect::<Option<Vec<String>>>(),
        _ => None,
    };
    let parts = || {
        let Val::Record(f) = decode(&schemas("File"), bytes, lim).ok()? else {
            return None;
        };
        let [Val::Str(by), roots, _, _, _, Val::List(entries)] = <[Val; 6]>::try_from(f).ok()?
        else {
            return None;
        };
        let entries = (entries.into_iter())
            .map(|e| {
                let Val::Record(e) = e else { return None };
                let [
                    Val::Str(task),
                    _,
                    Val::Str(capability),
                    Val::Str(op),
                    Val::Int(args),
                    Val::Bytes(result),
                ] = <[Val; 6]>::try_from(e).ok()?
                else {
                    return None;
                };
                Some(TraceEntry {
                    task,
                    capability,
                    op,
                    args: i128::from(args),
                    result,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some((by, strs(roots)?, entries))
    };
    let (by, roots, entries) = parts().ok_or("not a trace file (7.6)")?;
    if by != toolchain {
        return Err(format!(
            "the trace was written by toolchain {by}, and a trace replays only on the minor that wrote it (20.2)"
        ));
    }
    Ok(Trace { roots, entries })
}

pub fn file(f: &File) -> Vec<u8> {
    let entries = f
        .entries
        .iter()
        .map(|(task, index, capability, op, args, result)| {
            Val::Record(vec![
                Val::Str(task.clone()),
                Val::Int(*index as i64),
                Val::Str(capability.clone()),
                Val::Str(op.clone()),
                Val::Int(*args as i64),
                Val::Bytes(result.clone()),
            ])
        })
        .collect();
    let v = Val::Record(vec![
        Val::Str(f.toolchain.into()),
        Val::List(f.build.roots.iter().map(|r| Val::Str(r.clone())).collect()),
        Val::Str(f.build.edition.clone()),
        Val::List(
            f.bound
                .bindings()
                .iter()
                .map(|b| Val::Str(b.clone()))
                .collect(),
        ),
        Val::List(
            f.bound
                .seeds()
                .into_iter()
                .map(|s| Val::Int(s as i64))
                .collect(),
        ),
        Val::List(entries),
    ]);
    encode(&schemas("File"), &v).expect("a value of the fixed schema")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(s: &str) -> Val {
        Val::Variant(STR, vec![Val::Str(s.into())])
    }

    #[test]
    fn the_hooks_are_sorted_and_each_capability_is_found() {
        assert!(HOOKS.windows(2).all(|w| w[0].0 < w[1].0));
        for (c, r) in HOOKS {
            assert_eq!(hook(c), Some(*r));
        }
        assert_eq!(hook("audit"), None);
    }

    #[test]
    fn a_secret_inside_a_result_keeps_only_its_hash() {
        let v = Val::Variant(
            LIST,
            vec![Val::List(vec![unredacted_secret(text("pin 1234"))])],
        );
        let bytes = outcome("env", true, v.clone());
        assert!(!bytes.windows(8).any(|w| w == b"pin 1234"));
        assert_eq!(bytes, outcome("env", true, v));
        let (_, back) = from_outcome(&bytes).unwrap();
        let Val::Variant(LIST, f) = back else {
            panic!("a list")
        };
        let [Val::List(xs)] = &f[..] else {
            panic!("its items")
        };
        assert!(
            matches!(&xs[0], Val::Variant(SECRET, h) if matches!(&h[..], [Val::Bytes(h)] if h.len() == 32))
        );
    }

    #[test]
    fn an_argument_digest_covers_the_secret_hash_not_its_content() {
        let a = digest("env", vec![unredacted_secret(text("a"))]);
        assert_eq!(a, digest("env", vec![unredacted_secret(text("a"))]));
        assert_ne!(a, digest("env", vec![unredacted_secret(text("b"))]));
    }

    #[test]
    fn a_secret_that_skipped_its_hook_cannot_be_encoded() {
        let v = Val::Variant(0, vec![unredacted_secret(text("x"))]);
        assert!(encode(&schemas("Outcome"), &v).is_err());
    }

    #[test]
    #[should_panic(expected = "no redaction hook")]
    fn a_capability_without_a_hook_is_refused() {
        redact("audit", text("x"));
    }

    #[test]
    fn the_redacted_text_is_recognised_and_holds_no_content() {
        let t = redacted_text(&[0xab, 0x01]);
        assert!(is_redacted(&t) && t.ends_with("ab01"));
        assert!(!is_redacted("yan:redacted:ab01"));
    }

    /// A seed of 2^63 or more is kept, as the `Int` with its bits; a smaller one has the bytes it
    /// always had (#2504).
    #[test]
    fn the_file_header_keeps_every_seed_bit_for_bit() {
        let b = Build {
            edition: "next".into(),
            roots: Vec::new(),
        };
        let mut bound = Bound::default();
        for s in [7, 1 << 63, u64::MAX] {
            bound.note("rand=Seeded", Some(s));
        }
        let bytes = file(&File {
            toolchain: "0.0",
            build: &b,
            bound: &bound,
            entries: Vec::new(),
        });
        let Ok(Val::Record(f)) = decode(&schemas("File"), &bytes, Limits::default()) else {
            panic!("a file")
        };
        assert_eq!(
            f[4],
            Val::List(vec![Val::Int(7), Val::Int(i64::MIN), Val::Int(-1)])
        );
    }

    /// A seed is kept once for each binding it seeds, never merged with another handler's seed
    /// of the same bits, and listed in the order of the bindings (#2512).
    #[test]
    fn seeds_are_keyed_by_their_binding() {
        let mut bound = Bound::default();
        bound.note("cluster=Sim", Some(7));
        bound.note("rand=Seeded", Some(7));
        bound.note("io=live", None);
        bound.note("rand=Seeded", Some(9));
        bound.note("cluster=Sim", Some(5));
        bound.note("rand=Seeded", Some(7));
        assert_eq!(bound.bindings(), ["cluster=Sim", "rand=Seeded", "io=live"]);
        assert_eq!(bound.seeds(), [7, 5, 7, 9]);
    }

    #[test]
    fn the_file_header_names_the_build_in_the_order_of_7_6() {
        let b = Build {
            edition: "2027".into(),
            roots: vec!["r1".into()],
        };
        let mut bound = Bound::default();
        bound.note("io=live", None);
        let bytes = file(&File {
            toolchain: "0.0",
            build: &b,
            bound: &bound,
            entries: Vec::new(),
        });
        let Ok(Val::Record(f)) = decode(&schemas("File"), &bytes, Limits::default()) else {
            panic!("a file")
        };
        assert_eq!(
            f[..4],
            [
                Val::Str("0.0".into()),
                Val::List(vec![Val::Str("r1".into())]),
                Val::Str("2027".into()),
                Val::List(vec![Val::Str("io=live".into())]),
            ]
        );
    }
}
