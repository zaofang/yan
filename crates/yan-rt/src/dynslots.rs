//! A native value of any shape a trace records, as its `Dyn` (7.6, R305). The lowering describes
//! the value's shape as a [`Form`] (`yan-mir`'s `lower/hook/form.rs`), and [`read`] gives the `Dyn`
//! that the interpreter records for the same value (`yan-interp/src/tracewire.rs`): a record is
//! `Data` named by its type (an instance by the name it was declared with, as `show` names it), a
//! variant of a sum is `Data` named by the variant, a member of a union is that member, and a
//! number is what it is whatever its type.
//!
//! A trace gives no value back from here: what replays is the element of the program's own list
//! that has the recorded form ([`chosen`]), so a value needs no second layout.

use alloc::collections::BTreeMap;

use crate::abi::List;
use crate::dq::yan_rt_dq_maxlen;
use crate::map::Map;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::tracewire::{
    BOOL, BYTES, CHAR, DICT, DURATION, FLOAT, INSTANT, INT, LIST, MONO, OPAQUE, SET, STR, TUPLE,
    UNIT, WIDE, data, outcome, unredacted_secret,
};
use crate::wire::Val;

/// What a value's slots hold.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Form {
    Unit,
    Bool,
    /// An integer of at most 64 bits: whether it is signed.
    Int(bool),
    /// A 128-bit integer in two words, the upper one first: whether it is signed.
    Wide(bool),
    Float,
    Char,
    /// A `Str` block: a text or a path.
    Str,
    Bytes,
    BigInt,
    /// A list block: a `list`, or a `heap` in array order.
    List(Box<Form>),
    /// A list block that holds its `maxlen` too.
    Deque(Box<Form>),
    Set(Box<Form>),
    Dict(Box<Form>, Box<Form>),
    Tuple(Vec<Form>),
    /// A record or sum by its key in [`Forms::defs`], so types may be recursive.
    Named(String),
    /// A field held in a block of its own (5.1).
    Boxed(Box<Form>),
    /// A tag, then the slots of each member in order.
    Union(Vec<Form>),
    Secret(Box<Form>),
    /// Nanoseconds in two words, the upper one first: the variant of `Dyn`.
    Nanos(usize),
    /// A civil type of `n` words, `crate::civil::key_iso`'s `kind`, by its name.
    Civil(String, u8, usize),
    Zone,
    /// A `Command` as native code holds it: its program and its list of arguments.
    Command,
}

#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Def {
    /// The name its `Data` has, and its fields.
    Record(String, Vec<(String, Form)>),
    Sum(Vec<(String, Vec<(String, Form)>)>),
}

/// The definitions are in key order, so a compiler emits the same text on every run.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Forms {
    pub root: Form,
    pub defs: BTreeMap<String, Def>,
}

impl Forms {
    pub fn json(&self) -> String {
        serde_json::to_string(self).expect("forms serialize")
    }

    pub fn parse(json: &str) -> Forms {
        serde_json::from_str(json).expect("the lowering's form")
    }

    /// The form of a `list` of the values this one is of.
    pub fn of_list(self) -> Forms {
        Forms {
            root: Form::List(Box::new(self.root)),
            defs: self.defs,
        }
    }

    /// The slots of a value of the root.
    pub fn slots(&self) -> usize {
        self.width(&self.root)
    }

    fn def(&self, key: &str) -> &Def {
        &self.defs[key]
    }

    fn width(&self, f: &Form) -> usize {
        let all = |fs: &[(String, Form)]| fs.iter().map(|(_, f)| self.width(f)).sum::<usize>();
        match f {
            Form::Wide(_) | Form::Nanos(_) | Form::Command => 2,
            Form::Civil(_, _, n) => *n,
            Form::Secret(f) => self.width(f),
            Form::Tuple(fs) => fs.iter().map(|f| self.width(f)).sum(),
            Form::Union(fs) => 1 + fs.iter().map(|f| self.width(f)).sum::<usize>(),
            Form::Named(k) => match self.def(k) {
                Def::Record(_, fs) => all(fs),
                Def::Sum(vs) => 1 + vs.iter().map(|(_, fs)| all(fs)).sum::<usize>(),
            },
            _ => 1,
        }
    }

    /// # Safety
    /// `w` holds a value of form `f`, exactly its slots, and its blocks are live.
    unsafe fn read(&self, f: &Form, w: &[u64]) -> Val {
        // SAFETY: each part has the slots of its form, as the caller's contract has the whole.
        let parts = |fs: &mut dyn Iterator<Item = &Form>, w: &[u64]| -> Vec<Val> {
            let mut at = 0;
            fs.map(|f| {
                let from = at;
                at += self.width(f);
                unsafe { self.read(f, &w[from..at]) }
            })
            .collect()
        };
        let items = |kind: usize, xs: Vec<Val>| Val::Variant(kind, vec![Val::List(xs)]);
        // SAFETY: a block's slots are its elements', one after the other; an element of no slots
        // has an image of one word.
        let each = |f: &Form, w: &[u64]| -> Vec<Val> {
            let n = self.width(f);
            (w.chunks(n.max(1)))
                .map(|x| unsafe { self.read(f, &x[..n]) })
                .collect()
        };
        let text = |s: String| Val::Variant(STR, vec![Val::Str(s)]);
        let wide = |w: &[u64]| (i128::from(w[0] as i64) << 64) | i128::from(w[1]);
        match f {
            Form::Unit => Val::Variant(UNIT, vec![]),
            Form::Bool => Val::Variant(BOOL, vec![Val::Bool(w[0] & 0xff != 0)]),
            Form::Int(true) => int(i128::from(w[0] as i64)),
            Form::Int(false) => int(i128::from(w[0])),
            Form::Wide(true) => int(wide(w)),
            Form::Wide(false) => match i128::try_from(wide(w) as u128) {
                Ok(n) => int(n),
                Err(_) => Val::Variant(WIDE, vec![Val::Str((wide(w) as u128).to_string())]),
            },
            Form::Float => Val::Variant(FLOAT, vec![Val::Float(f64::from_bits(w[0]))]),
            Form::Char => {
                let c = char::from_u32(w[0] as u32).expect("a `char` slot holds a code point");
                Val::Variant(CHAR, vec![Val::Char(c)])
            }
            // SAFETY: the slot is a live `Str` block.
            Form::Str => text(unsafe { &*(w[0] as *const String) }.clone()),
            // SAFETY: the slot is a live `bytes` block.
            Form::Bytes => {
                let b = unsafe { &*(w[0] as *const Vec<u8>) };
                Val::Variant(BYTES, vec![Val::Bytes(b.clone())])
            }
            // SAFETY: the slot is a live `bigint` block.
            Form::BigInt => big(&crate::bigint::show(unsafe { &*(w[0] as *const Vec<u8>) })),
            Form::List(e) => {
                // SAFETY: the slot is a live `List` block.
                let l = unsafe { &*(w[0] as *const List) };
                items(LIST, each(e, &l.slots()))
            }
            Form::Deque(e) => {
                let l = w[0] as *const List;
                // SAFETY: the slot is a live `List` block.
                let (xs, maxlen) = unsafe { (each(e, &(*l).slots()), yan_rt_dq_maxlen(l)) };
                deque(xs, maxlen)
            }
            Form::Set(e) => {
                // SAFETY: the slot is a live `Map` block.
                let m = unsafe { &*(w[0] as *const Map) };
                items(SET, each(e, m.slots()))
            }
            Form::Dict(k, v) => {
                // SAFETY: the slot is a live `Map` block.
                let m = unsafe { &*(w[0] as *const Map) };
                let (kw, vw) = (self.width(k), self.width(v));
                let pair = |x: &[u64]| {
                    // SAFETY: an entry is its key's slots, then its value's.
                    let (k, v) = unsafe { (self.read(k, &x[..kw]), self.read(v, &x[kw..])) };
                    Val::Tuple(vec![k, v])
                };
                items(DICT, m.slots().chunks(kw + vw).map(pair).collect())
            }
            Form::Tuple(fs) => items(TUPLE, parts(&mut fs.iter(), w)),
            Form::Named(k) => {
                let named = |name: &str, fs: &[(String, Form)], w: &[u64]| {
                    let vs = parts(&mut fs.iter().map(|(_, f)| f), w);
                    data(name, fs.iter().map(|(n, _)| n.as_str()).zip(vs).collect())
                };
                match self.def(k) {
                    Def::Record(name, fs) => named(name, fs, w),
                    Def::Sum(vs) => {
                        let tag = w[0] as usize;
                        let before = vs[..tag].iter().flat_map(|(_, fs)| fs);
                        let at = 1 + before.map(|(_, f)| self.width(f)).sum::<usize>();
                        named(&vs[tag].0, &vs[tag].1, &w[at..])
                    }
                }
            }
            Form::Boxed(f) => {
                let n = self.width(f);
                // SAFETY: the slot is a live block of the slots of `f`.
                unsafe { self.read(f, core::slice::from_raw_parts(w[0] as *const u64, n)) }
            }
            Form::Union(fs) => {
                let tag = w[0] as usize;
                let at = 1 + fs[..tag].iter().map(|f| self.width(f)).sum::<usize>();
                // SAFETY: as above.
                unsafe { self.read(&fs[tag], &w[at..at + self.width(&fs[tag])]) }
            }
            // SAFETY: as above.
            Form::Secret(f) => unredacted_secret(unsafe { self.read(f, w) }),
            Form::Nanos(kind) => nanos(wide(w), *kind),
            Form::Civil(name, kind, _) => {
                let w: Vec<i64> = w.iter().map(|&x| x as i64).collect();
                civil(name, &crate::civil::key_iso(*kind, &w))
            }
            Form::Command => {
                // SAFETY: the slots are a live `Str` block and a live `List` block of them.
                let (program, args) = unsafe {
                    let args = each(&Form::Str, &(*(w[1] as *const List)).slots());
                    (self.read(&Form::Str, &w[..1]), args)
                };
                command(program, items(LIST, args))
            }
            Form::Zone => text(crate::envhandler::zone_id(w[0] as i64)),
        }
    }
}

/// The `Dyn` of an integer: `Int` where 64 bits hold it.
pub fn int(n: i128) -> Val {
    match i64::try_from(n) {
        Ok(n) => Val::Variant(INT, vec![Val::Int(n)]),
        Err(_) => Val::Variant(WIDE, vec![Val::Str(n.to_string())]),
    }
}

/// The `Dyn` of an integer of any size by its digits.
pub fn big(digits: &str) -> Val {
    match digits.parse() {
        Ok(n) => int(n),
        Err(_) => Val::Variant(WIDE, vec![Val::Str(digits.into())]),
    }
}

/// The `Dyn` of `n` nanoseconds of the kind `DURATION`, `INSTANT` or `MONO`.
pub fn nanos(n: i128, kind: usize) -> Val {
    debug_assert!([DURATION, INSTANT, MONO].contains(&kind));
    match i64::try_from(n) {
        Ok(n) => Val::Variant(kind, vec![Val::Int(n)]),
        Err(_) => Val::Variant(OPAQUE, vec![Val::Str("time beyond 64 bits".into())]),
    }
}

/// The `Dyn` of a deque of `items`, whose `maxlen` is -1 for none.
pub fn deque(items: Vec<Val>, maxlen: i64) -> Val {
    let items = Val::Variant(LIST, vec![Val::List(items)]);
    data(
        "deque",
        vec![("items", items), ("maxlen", int(maxlen.into()))],
    )
}

/// The `Dyn` of a `Command` of `program` and `args`, every other field at its default.
pub fn command(program: Val, args: Val) -> Val {
    let (no, none) = (
        || Val::Variant(BOOL, vec![Val::Bool(false)]),
        || Val::Variant(UNIT, vec![]),
    );
    data(
        "proc.Command",
        vec![
            ("program", program),
            ("args", args),
            ("vars", Val::Variant(LIST, vec![Val::List(vec![])])),
            ("clear_env", no()),
            ("cwd", none()),
            ("input", none()),
            ("unconfined", no()),
        ],
    )
}

/// The `Dyn` of a civil value, by its ISO 8601 text.
pub fn civil(name: &str, iso: &str) -> Val {
    let value = Val::Variant(STR, vec![Val::Str(iso.into())]);
    data(name, vec![("iso", value)])
}

/// The `Dyn` of the value in `w`.
///
/// # Safety
/// `w` holds a value of the form's root, exactly its slots, and its blocks are live.
pub unsafe fn read(forms: &Forms, w: &[u64]) -> Val {
    // SAFETY: the caller's contract.
    unsafe { forms.read(&forms.root, w) }
}

/// Which of `elems` a recorded choice took: the first with the recorded form `v`; or why it does
/// not replay. The program that replays has the list of the one that recorded, by the digest of
/// the arguments, so the element is there unless a part of it has no recorded form.
pub fn chosen(v: &Val, elems: impl IntoIterator<Item = Val>) -> Result<usize, &'static str> {
    fn opaque(v: &Val) -> bool {
        match v {
            Val::Variant(OPAQUE, _) => true,
            Val::Variant(_, xs) | Val::List(xs) | Val::Tuple(xs) => xs.iter().any(opaque),
            _ => false,
        }
    }
    if opaque(v) {
        return Err("replay of `rand.choice`: an element with no recorded form (an opaque value)");
    }
    // By their bytes, so that a NaN is itself and a secret is its hash.
    let want = outcome("rand", true, v.clone());
    (elems.into_iter())
        .position(|x| outcome("rand", true, x) == want)
        .ok_or("replay of `rand.choice`: an element that its list does not hold")
}

/// The index that [`chosen`] gives in the live list block `l` of elements of the form's root.
///
/// # Safety
/// `l` is a live `List` block of elements of the form's root.
pub unsafe fn chosen_in(forms: &Forms, v: &Val, l: &List) -> Result<usize, &'static str> {
    let n = forms.slots();
    let slots = l.slots();
    let elems = slots.chunks(n.max(1)).map(|x| {
        // SAFETY: the caller's contract.
        unsafe { read(forms, &x[..n]) }
    });
    chosen(v, elems)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn forms(root: Form, defs: Vec<(&str, Def)>) -> Forms {
        let defs = defs.into_iter().map(|(k, d)| (k.to_owned(), d)).collect();
        let f = Forms { root, defs };
        // What the lowering writes is what the runtime reads.
        assert_eq!(Forms::parse(&f.json()), f);
        f
    }

    fn list(xs: Vec<Val>, kind: usize) -> Val {
        Val::Variant(kind, vec![Val::List(xs)])
    }

    #[test]
    fn a_tuple_of_a_record_an_option_and_numbers_is_the_interpreters_dyn() {
        let record = Def::Record(
            "geo.P".into(),
            vec![("x".into(), Form::Int(true)), ("c".into(), Form::Char)],
        );
        let option = Def::Sum(vec![
            ("Some".into(), vec![("value".into(), Form::Int(true))]),
            ("None".into(), vec![]),
        ]);
        let root = Form::Tuple(vec![
            Form::Named("p".into()),
            Form::Named("o".into()),
            Form::Union(vec![Form::Bool, Form::Float]),
            Form::Int(false),
            Form::Wide(true),
            Form::Tuple(vec![]),
        ]);
        let f = forms(root, vec![("p", record), ("o", option)]);
        let w = [
            7,
            u64::from('é'),
            1,
            0,
            1,
            0,
            2.5f64.to_bits(),
            u64::MAX,
            u64::MAX,
            -3i64 as u64,
        ];
        assert_eq!(f.width(&f.root), w.len());
        // SAFETY: no pointer slots.
        let got = unsafe { read(&f, &w) };
        let p = data(
            "geo.P",
            vec![
                ("x", int(7)),
                ("c", Val::Variant(CHAR, vec![Val::Char('é')])),
            ],
        );
        let want = vec![
            p,
            data("None", vec![]),
            Val::Variant(FLOAT, vec![Val::Float(2.5)]),
            Val::Variant(WIDE, vec![Val::Str(u64::MAX.to_string())]),
            int(-3),
            list(vec![], TUPLE),
        ];
        assert_eq!(got, list(want, TUPLE));
    }

    #[test]
    fn a_choice_is_the_first_element_of_its_form() {
        let nan = || Val::Variant(FLOAT, vec![Val::Float(f64::NAN)]);
        assert_eq!(chosen(&int(2), [int(1), int(2), int(2)]), Ok(1));
        assert_eq!(chosen(&nan(), [int(1), nan()]), Ok(1));
        assert!(chosen(&int(3), [int(1)]).is_err());
        let lost = || Val::Variant(OPAQUE, vec![Val::Str("closure".into())]);
        assert!(chosen(&list(vec![lost()], LIST), [list(vec![lost()], LIST)]).is_err());
        // A secret is known by its hash, and the program's own value is what replays.
        let secret = |s: &str| unredacted_secret(Val::Variant(STR, vec![Val::Str(s.into())]));
        let held = crate::tracewire::redact("rand", secret("b"));
        assert_eq!(chosen(&held, [secret("a"), secret("b")]), Ok(1));
    }
}
