//! The derived generators of `yan_core::arbitrary`, run on the interpreter, against the Rust
//! generator they replaced (#4093). Before it was deleted, the two drew the same values, choices,
//! bounds and steps for each type and input below, and `prop_arbitrary_frozen.txt` keeps a digest
//! of what the Rust generator drew for each: a change to what a choice sequence means fails here.

use yan_rt::rand::{ChaCha8, split};

use super::{Limits, Runner, Stop, Value};

/// Records, sums and generic ones for the cases below.
const DECLS: &str = "record P { a: i64, b: Str }
record Box[T: Type] { v: T, xs: List[T] }
sum Tree { Leaf, Node { l: Tree, x: i8, r: Tree } }
sum Shape[T: Type] { Dot, Line { a: T, b: T }, Many { ps: List[Shape[T]] } }
sum Loop { More { next: Loop } }
";

/// The parameter types drawn, as Yan Core.
const TYPES: &[&str] = &[
    "i8",
    "u8",
    "i16",
    "u32",
    "i64",
    "u64",
    "i128",
    "u128",
    "i7",
    "u3",
    "i1",
    "u63",
    "Addr",
    "bool",
    "Unit",
    "f64",
    "f32",
    "char",
    "Str",
    "Bytes",
    "List[i64]",
    "Set[i8]",
    "Map[i8, Str]",
    "Deque[u8]",
    "Heap[i16]",
    "SortedSet[i8]",
    "SortedMap[u8, i64]",
    "Result[i64, Str]",
    "Option[bool]",
    "Tuple(i64, Str, bool)",
    "P",
    "Tree",
    "Box[f32]",
    "Shape[u8]",
    "List[List[Option[Tree]]]",
    "Map[Tuple(u8, bool), List[char]]",
    "List[Fn(let i64) -> i64]",
    "Option[Fn(let i64) -> i64]",
    "Nope",
    "List",
];

/// A module whose `test_x` takes a `ty` and a `bool`.
fn module(ty: &str) -> yan_core::ast::Module {
    let src =
        format!("module t\n{DECLS}fn test_x(let x: {ty}, let y: bool) -> Unit {{\n ret ()\n}}\n");
    let (m, d) = yan_core::parse("t.yir", &src);
    assert!(d.is_empty(), "{ty}: {d:?}");
    m.unwrap()
}

/// `v` with every float as its bits.
fn print(v: &Value) -> String {
    let list = |xs: &mut dyn Iterator<Item = &Value>| xs.map(print).collect::<Vec<_>>().join(", ");
    match v {
        Value::Float(x) => format!("f64:{:#x}", x.to_bits()),
        Value::F32(x) => format!("f32:{:#x}", x.to_bits()),
        Value::Tuple(xs) => format!("({})", list(&mut xs.iter())),
        Value::List(xs) => format!("[{}]", list(&mut xs.iter())),
        Value::Heap(xs) => format!("heap[{}]", list(&mut xs.iter())),
        Value::SortedSet(xs) => format!("sorted_set[{}]", list(&mut xs.iter())),
        Value::Deque(xs, m) => format!("deque{m:?}[{}]", list(&mut xs.iter())),
        Value::Set(xs) => format!("set{{{}}}", list(&mut xs.iter().map(|k| &k.0))),
        Value::Dict(kv) => format!(
            "dict{{{}}}",
            kv.iter()
                .map(|(k, v)| format!("{}: {}", print(&k.0), print(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::SortedMap(kv) => format!(
            "sorted_dict{{{}}}",
            kv.iter()
                .map(|(k, v)| format!("{}: {}", print(k), print(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Data { name, fields } => format!(
            "{name}{{{}}}",
            fields
                .iter()
                .map(|(f, v)| format!("{f}: {}", print(v)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        v => format!("{v:?}"),
    }
}

/// What one draw gave: the values or the stop, the choices, their bounds, the steps charged
/// and those left.
fn outcome(r: crate::R<Option<super::Drawn>>, run: &super::Gen) -> String {
    let what = match r {
        Ok(Some((vals, drawn))) => format!(
            "{} drawn {drawn:?}",
            vals.iter().map(print).collect::<Vec<_>>().join(" ; ")
        ),
        Ok(None) => "overrun".into(),
        Err(Stop::Unsupported(w)) => format!("unsupported {w}"),
        Err(Stop::Limit(l)) => format!("limit {l}"),
        Err(e) => format!("stop {e:?}"),
    };
    format!(
        "{what} bounds {:?} steps {}",
        run.bounds.clone().unwrap_or_default(),
        run.limits.steps
    )
}

/// The inputs drawn for each type: random streams, then prefixes made from them.
fn inputs() -> Vec<(Vec<u64>, Option<u64>)> {
    let mut v: Vec<(Vec<u64>, Option<u64>)> = (0..24).map(|n| (Vec::new(), Some(n))).collect();
    v.push((vec![u64::MAX; 64], None));
    v.push((vec![1; 64], None));
    v.push((vec![7, 3, 2, 1, 0, 5, 9, 40, 2, 2, 31, 1, 6, 0], None));
    // Each special float, of each sign, then a short tail.
    for k in 27..=31 {
        for s in 0..=1 {
            v.push((vec![k, s, 5, 3, 7, 2, 1], None));
        }
    }
    v
}

/// One draw of `ty`, and a `bool`, from `input` under `steps`: the values or the stop, the
/// choices, their bounds, the steps charged and those left, and the arguments as shown.
fn draw(ty: &str, input: &(Vec<u64>, Option<u64>), steps: u64) -> String {
    let m = module(ty);
    let mut spent = 0;
    let limits = Limits {
        steps,
        ..Limits::default()
    };
    super::on_test_thread(|| {
        let mut run = Runner::new(&m, &m, "test_x", limits, &mut spent, None).unwrap();
        let rng = input.1.map(|n| ChaCha8::new(split(0x5eed, 0, n)));
        let mut args = Vec::new();
        let r = run.engine.draws.generate(&input.0, rng, &mut args);
        let o = outcome(r, &run.engine.draws);
        format!("{o} spent {} args {args:?}", run.engine.draws.spent)
    })
    .expect("no crash")
}

/// The step budgets each input is drawn under: none, and two that run out part way.
const STEPS: [u64; 3] = [u64::MAX, 3, 40];

/// A digest of `ty` drawn from `input` under each of [`STEPS`].
fn digest(ty: &str, input: &(Vec<u64>, Option<u64>)) -> String {
    let mut h = blake3::Hasher::new();
    for steps in STEPS {
        h.update(draw(ty, input, steps).as_bytes());
        h.update(b"\n");
    }
    h.finalize().to_hex()[..16].to_owned()
}

#[test]
fn derived_generators_draw_what_the_rust_generator_drew() {
    let frozen = include_str!("prop_arbitrary_frozen.txt");
    let mut lines = frozen.lines();
    for ty in TYPES {
        for (i, input) in inputs().iter().enumerate() {
            let want = lines.next().expect("a frozen line per type and input");
            let got = format!("{ty}\t{i}\t{}", digest(ty, input));
            assert_eq!(
                got,
                want,
                "{ty} from {input:?}: {}",
                draw(ty, input, u64::MAX)
            );
        }
    }
    assert_eq!(lines.next(), None, "a frozen line per type and input");
}
