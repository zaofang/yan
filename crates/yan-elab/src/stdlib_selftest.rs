use super::*;

fn run(src: &str) -> String {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (y, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    assert!(d.is_empty(), "{d:?}");
    let checked = yan_check::check("t.yag", src, &y);
    assert!(checked.is_empty(), "{checked:?}\n{}", yan_core::print(&y));
    let mut out = Vec::new();
    yan_interp::run(&y, &mut out).expect("runs");
    String::from_utf8(out).expect("utf-8")
}

#[test]
fn prelude_bodies_come_from_std() {
    let src = "pub def main() uses io:\n    xs = [1, 2, 3]\n\
               \x20   io.print(f\"{sum(xs)} {any([False, True])} {all([True, False])}\")\n";
    assert_eq!(run(src), "6 True False\n");
}

#[test]
fn prelude_sum_takes_floats_in_the_fixed_order() {
    let src = "pub def main() uses io:\n    xs = [0.5, 0.25, -0.0]\n\
               \x20   io.print(f\"{sum(xs)} {sum([-0.0])}\")\n";
    assert_eq!(run(src), "0.75 -0.0\n");
}

#[test]
fn methods_take_their_signature_from_std() {
    let src = "pub def main() uses io:\n    d: dict[str, int] = {\"a\": 1, \"b\": 2}\n\
               \x20   r = d.remove(\"a\") else 0\n    xs = [1, 2]\n    xs.append(r)\n\
               \x20   io.print(f\"{len(d)} {xs} {xs.index(2) else -1}\")\n";
    assert_eq!(run(src), "1 [1, 2, 1] 1\n");
}

/// #2749: a std function typed at its call (a closure parameter) resolves in an impl method and a
/// trait default method as in a function, though no function of the module calls it.
#[test]
fn std_calls_in_method_bodies_resolve() {
    let src = "type W = W(n: int)\n\n\
               trait Work:\n\
               \x20   def work(self: Self, o: Once[int]) -> int: ...\n\
               \x20   def again(self: Self, o: Once[int]) -> int:\n\
               \x20       return o.get_or_init(lambda: 8)\n\
               \x20   def total(self: Self, xs: list[int]) -> int: ...\n\n\
               impl Work for W:\n\
               \x20   def work(self: Self, o: Once[int]) -> int:\n\
               \x20       return o.get_or_init(lambda: 7)\n\
               \x20   def total(self: Self, xs: list[int]) -> int:\n\
               \x20       return xs.iter().map(lambda v: v * 2).sum()\n\n\
               pub def main() uses io:\n\
               \x20   w = W(n=1)\n    o = Once[int]()\n\
               \x20   io.print(f\"{w.work(o)} {w.again(o)} {w.again(Once[int]())} {w.total([1, 2])}\")\n";
    assert_eq!(run(src), "7 7 8 6\n");
}

/// #2749: a module function hides the prelude function of its name, not a std method of it.
#[test]
fn a_module_function_does_not_hide_a_std_method() {
    let src = "def get_or_init(x: int) -> int:\n    return x\n\n\
               pub def main() uses io:\n    o = Once[int]()\n\
               \x20   io.print(f\"{o.get_or_init(lambda: 5) + get_or_init(1)}\")\n";
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (y, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    assert!(d.iter().all(|d| d.code == "W819"), "{d:?}");
    let mut out = Vec::new();
    yan_interp::run(&y, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).expect("utf-8"), "6\n");
}

#[test]
fn every_intrinsic_method_instantiates() {
    let recv = |module: &str| match module {
        "text" => Some(Ty::Str),
        "list" => Some(Ty::List(Box::new(Ty::Int))),
        "set" => Some(Ty::Set(Box::new(Ty::Int))),
        "dict" => Some(Ty::Dict(Box::new(Ty::Str), Box::new(Ty::Int))),
        "result" => Some(Ty::Result(Box::new(Ty::Int), Box::new(Ty::Str))),
        m if m.starts_with("collections.") => {
            let (n, k) = crate::ty::collection(&m["collections.".len()..]).expect("a type");
            Some(Ty::Coll(n, vec![Ty::Int; k]))
        }
        _ => None,
    };
    for &(module, src) in yan_std::SOURCES {
        let Some(t) = recv(module) else { continue };
        let (m, _) = yan_yag::parse(module, src, true);
        for it in m.expect("parses").items {
            let j::ItemKind::Func(f) = &it.kind else {
                continue;
            };
            let is_method = f
                .params
                .first()
                .is_some_and(|p| matches!(p, j::Param::Value { name, .. } if name == "self"));
            // `char` and `StrIndex` methods are declared in `std.text` beside the `str` ones.
            let on_char = matches!(
                f.params.first(),
                Some(j::Param::Value { ty: j::Type::Named { path, .. }, .. })
                    if path == &["char"] || path == &["StrIndex"]
            );
            let path = format!("std.{module}.{}", f.name);
            let d = stdlib::decl(&path).expect("declared");
            if is_method && !on_char && d.intrinsic && !d.typed_at_call() {
                assert!(d.method(&t, &Default::default()).is_some(), "{path} on {t}");
            }
        }
    }
}

/// #3823: `yan check` types a std call in Yan Core by `yan_core::std_call`, the elaborator by
/// its own reading of the same declaration. Wherever the first spells a result, the two agree,
/// so a well-typed elaborated call is never reported.
#[test]
fn core_std_results_agree_with_the_elaborator() {
    let (mut spelled, mut checked) = (0, 0);
    for (i, e) in yan_std::registry::ENTRIES.iter().enumerate() {
        let id = yan_std::registry::Id(u16::try_from(i).expect("an id"));
        let Some((_, core)) = yan_core::std_call::declared(id) else {
            continue;
        };
        spelled += 1;
        let d = stdlib::decl(e.path).unwrap_or_else(|| panic!("{} is declared", e.path));
        let Some(ours) = d.result() else { continue };
        checked += 1;
        // The elaborator spells `Addr` as the target's address-width integer, which the
        // checker reads it as at a std call (#4585).
        let mut core = core.clone();
        yan_core::target::Target::current().addr_as_word(&mut core);
        assert_eq!(
            yan_core::type_text(&core).to_string(),
            yan_core::type_text(&ours.core()).to_string(),
            "{}",
            e.path
        );
    }
    // Most std results have a Core spelling, and the elaborator types every one of those.
    assert!(spelled > 600, "{spelled}");
    assert_eq!(checked, spelled);
}

#[test]
fn fake_fs_reads_and_fails_with_fs_error() {
    let src = "pub def main() uses io:\n    with fs = fake_fs({\"a\": \"x\"}):\n\
               \x20       a = fs.read(\"a\") else \"?\"\n\
               \x20       b = fs.read(\"b\") else err -> err.reason.copy()\n\
               \x20       io.print(f\"{a} {b}\")\n";
    assert_eq!(run(src), "x not found\n");
}

#[test]
fn crypto_rand_fills_in_place_and_returns_bytes() {
    let src = "pub def main() uses crypto_rand, io:\n    \
               buf = bytearray.from_bytes(bytes.from_list([0] * 64))\n    \
               crypto_rand.fill_bytes(&buf)\n    \
               io.print(f\"{len(buf)} {len(crypto_rand.random_bytes(5))}\")\n";
    assert_eq!(run(src), "64 5\n");
}

#[test]
fn failures_inject_into_error_with_context() {
    let src = "class Bad:\n    msg: str\n\n\
               def inner() -> int fail Bad:\n    fail Bad(msg=\"inner\")\n\n\
               def plain() -> int fail Error:\n    return inner()?\n\n\
               def outer() -> int fail Error:\n    return inner().context(\"outer\")?\n\n\
               pub def main() uses io:\n    a = plain() else err -> len(err.context)\n\
               \x20   b = outer() else err -> err.message.char_count()\n    io.print(f\"{a} {b}\")\n";
    assert_eq!(run(src), "0 16\n");
}

#[test]
fn generic_std_bodies_lower_at_their_instance() {
    let src = "pub def main() uses io:\n    xs = [3, 1, 2]\n\
               \x20   for i, x in enumerate(xs):\n        io.print(f\"{i} {x}\")\n\
               \x20   ys = [9]\n    xs.extend(ys)\n\
               \x20   io.print(f\"{zip(xs, ['a', 'b'])} {reversed(xs)}\")\n";
    assert_eq!(
        run(src),
        "0 3\n1 1\n2 2\n[(3, 'a'), (1, 'b')] [9, 2, 1, 3]\n"
    );
}

#[test]
fn regex_matches_like_python() {
    let src = "pub def main() uses io:\n    r = regex.compile(r\"(?P<y>\\d+)-(\\d+)\")\n\
               \x20   m = r.search(\"on 2024-10\") else return\n\
               \x20   io.print(f\"{m.text()} {m.group(2)} {m.named('y')} {m.start()} {m.end()}\")\n\
               \x20   io.print(f\"{len(r.find_all('1-2 3-4'))} {r.sub('\\\\2/\\\\g<y>', 'a 1-2 b')}\")\n\
               \x20   io.print(f\"{regex.compile('(,)').split('a,b')}\")\n\
               \x20   v = regex.compile(r\"\\w+\").search(\"  h\u{e9}llo\") else return\n\
               \x20   io.print(f\"{v.start()} {v.end()}\")\n";
    assert_eq!(
        run(src),
        "2024-10 10 2024 3 10\n2 a 2/1 b\n['a', ',', 'b']\n2 7\n"
    );
}

#[test]
fn literal_patterns_are_checked_at_stage_0() {
    let src = "def f() -> int:\n    r = regex.compile(\"(a)\\\\1\")\n    return len(r.pattern)\n";
    let (m, _) = yan_yag::parse("t.yag", src, false);
    let (_, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    assert!(d.iter().any(|d| d.code == "E545"), "{d:?}");
}

#[test]
fn collections_build_query_and_show() {
    let src = "pub def main() uses io:\n    d = deque([1, 2, 3], maxlen=3)\n\
               \x20   d.append(4)\n    d.rotate(1)\n    h = heap([5, 1, 3])\n    h.push(0)\n\
               \x20   m: sorted_dict[int, str] = sorted_dict()\n    m[2] = \"b\"\n    m[1] = \"a\"\n\
               \x20   s = sorted_set([3, 1, 2])\n    total = 0\n    for x in s:\n        total += x\n\
               \x20   io.print(f\"{d} {d.first() else -1} {h.pop()} {h} {m} {m.get(2) else '?'} {m.floor(5)} {s.range(2, 9)} {total}\")\n";
    assert_eq!(
        run(src),
        "deque([4, 2, 3], maxlen=3) 4 0 heap([1, 3, 5]) sorted_dict({1: 'a', 2: 'b'}) b (2, 'b') [2, 3] 6\n"
    );
}

#[test]
fn list_sorts_and_bisects_like_python() {
    let src = "pub def main() uses io:\n    xs = [3, 1, 2, 2]\n    xs.sort()\n\
               \x20   xs.insort(2)\n    xs.insert(-1, 9)\n\
               \x20   io.print(f\"{xs} {xs.bisect_left(2)} {xs.bisect_right(2)} {xs.slice_exact(1, 3)}\")\n";
    assert_eq!(run(src), "[1, 2, 2, 2, 9, 3] 1 4 [2, 2]\n");
}

/// The registry yan-std generates by line scan agrees with the parsed declarations (R561).
#[test]
fn registry_matches_declarations() {
    use yan_std::registry::{self, Effect};
    let mut declared = 0;
    for &(module, src) in yan_std::SOURCES {
        let (m, _) = yan_yag::parse(module, src, true);
        for it in m.expect("parses").items {
            let has = |d: &str| it.decorators.iter().any(|x| x.path == [d]);
            let defs: Vec<(j::FuncDef, bool)> = match it.kind {
                j::ItemKind::Func(f) if has("intrinsic") => vec![(f, false)],
                j::ItemKind::Trait(t) if has("capability") => {
                    t.sigs.into_iter().map(|(_, f)| (f, true)).collect()
                }
                _ => continue,
            };
            for (f, cap) in defs {
                declared += 1;
                let path = format!("std.{module}.{}", f.name);
                let id = registry::id(&path).unwrap_or_else(|| panic!("{path} not registered"));
                let e = registry::entry(id);
                let vals: Vec<_> = f
                    .params
                    .iter()
                    .filter_map(|p| match p {
                        j::Param::Value {
                            conv, default, ty, ..
                        } => Some((conv, default, ty)),
                        _ => None,
                    })
                    .collect();
                let effect = if cap {
                    Effect::Cap
                } else if vals.iter().any(|(c, ..)| **c == Some(j::Conv::Var)) {
                    Effect::Mutates
                } else {
                    Effect::Pure
                };
                let min = vals.iter().filter(|(_, d, _)| d.is_none()).count();
                let fails = f.ret.as_ref().is_some_and(|r| !r.fail.is_empty());
                let callback = vals.iter().any(|(.., t)| has_callable(t));
                assert_eq!(
                    (e.min_args, e.max_args, e.effect, e.fails, e.callback),
                    (min, vals.len(), effect, fails, callback),
                    "{path}"
                );
            }
        }
    }
    let registered = registry::ENTRIES
        .iter()
        .filter(|e| e.path.starts_with("std."))
        .count();
    assert_eq!(declared, registered);
}

fn has_callable(t: &j::Type) -> bool {
    match t {
        j::Type::Callable { .. } => true,
        j::Type::Named { args, .. } => args
            .iter()
            .any(|a| matches!(a, j::TArg::Type(t) if has_callable(t))),
        j::Type::Call { .. } | j::Type::Dyn { .. } | j::Type::None => false,
    }
}

/// RFC 0172 D11: an empty float sum is `+0.0`, an empty int sum `0`.
#[test]
fn empty_float_sum_is_positive_zero() {
    let src = "pub def main() uses io:\n    xs: list[float] = []\n    ys: list[int] = []\n\
               \x20   io.print(f\"{sum(xs)} {xs.iter().sum()} {sum(ys)} {ys.iter().sum()}\")\n";
    assert_eq!(run(src), "0.0 0.0 0 0\n");
}

#[test]
fn empty_float32_sum_is_positive_zero() {
    // #2918: the interpreter cannot see an empty list's element type; `f32` sums take a typed
    // zero, and `sum(xs)` raises back as written.
    let src = "pub def main() uses io:\n    xs: list[float32] = []\n    zs: list[float32] = [-0.0]\n\
               \x20   io.print(f\"{sum(xs)} {xs.iter().sum()} {sum(zs)} {zs.iter().sum()}\")\n";
    assert_eq!(run(src), "0.0 0.0 -0.0 -0.0\n");
}

#[test]
fn a_rand_state_restores_the_stream_and_at_seeks_into_it() {
    // R823: `seeded(state)` resumes where `rand.state()` was taken, its split counter too (R685),
    // and `seeded(seed, at=n)` starts `n` bytes in, 8 per `next_u64`.
    let src = "pub def main() uses io:\n    with rand = seeded(7):\n\
               \x20       a = rand.next_u64()\n        first = rand.split(0)\n\
               \x20       s = rand.state()\n        b = rand.next_u64()\n\
               \x20       child = rand.split(0)\n\
               \x20       with rand = child:\n            cb = rand.next_u64()\n\
               \x20       if s is not None:\n\
               \x20           with rand = seeded(s):\n\
               \x20               again = rand.split(0)\n\
               \x20               io.print(f\"{rand.next_u64() == b} {a != b}\")\n\
               \x20               with rand = again:\n\
               \x20                   io.print(f\"{rand.next_u64() == cb}\")\n\
               \x20       with rand = first:\n            io.print(f\"{rand.next_u64() != cb}\")\n\
               \x20   with rand = seeded(7, at=8):\n        io.print(f\"{rand.next_u64()}\")\n\
               \x20   with rand = seeded(7):\n        io.print(f\"{rand.next_u64()} {rand.next_u64()}\")\n";
    let out = run(src);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines[..3], ["True True", "True", "True"], "{out}");
    let second = lines[4].split(' ').nth(1).expect("two words");
    assert_eq!(lines[3], second, "{out}");
}

/// An intrinsic std method binds its arguments as any std method does: by the declared name, and a
/// `StrView` where a `str` is expected as its copy (#3325).
#[test]
fn intrinsic_methods_take_names_and_views() {
    let src = "pub def main() uses io:\n    s = \"abcabc\"\n    p: StrView = \"bc\"\n\
               \x20   v: StrView = s\n    a = s.find(part=\"bc\")\n    b = s.rfind(p)\n\
               \x20   c = v.find(part=p)\n    d = v.rfind(\"bc\")\n\
               \x20   io.print(f\"{a} {b} {c} {d}\")\n";
    assert_eq!(run(src), "1 4 1 4\n");
}

/// The error codes of lowering and checking `src`.
fn codes(src: &str) -> Vec<String> {
    let (m, d) = yan_yag::parse("t.yag", src, false);
    assert!(d.is_empty(), "{d:?}");
    let (m, d) =
        elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
    let checked = yan_check::check_after("t.yag", src, &m, false, &d);
    d.iter()
        .chain(&checked)
        .filter(|d| d.code.starts_with('E'))
        .map(|d| d.code.clone())
        .collect()
}

/// A std function with no parameter is no method: `xs.new()` is E203 (#3589).
#[test]
fn a_std_function_without_parameters_is_no_method() {
    let src = "pub def main() uses io:\n    xs: list[int] = [1]\n    io.print(f\"{xs.new()}\")\n";
    assert_eq!(codes(src), ["E203"]);
}

/// A `StrView` stored by a method that takes a `str` is stored as its copy, so it borrows
/// nothing, by position or by name; stored where a `StrView` is expected it still is E414
/// (#3589).
#[test]
fn a_view_stored_as_its_copy_borrows_nothing() {
    let src = "def add(var out: list[T], n: int) -> None:\n    s = \"ab\" * n\n\
               \x20   v: StrView = s\n    out.append(ARG)\n";
    for arg in ["v", "x=v"] {
        let src = src.replace("ARG", arg);
        assert!(codes(&src.replace("T", "str")).is_empty(), "{arg}");
        assert_eq!(codes(&src.replace("T", "StrView")), ["E414"], "{arg}");
    }
    // An array of views holds them too.
    let arr = "def add(var out: list[Array[2, StrView]], n: int) -> None:\n    s = \"ab\" * n\n\
               \x20   v: StrView = s\n    out.append([v, v])\n";
    assert_eq!(codes(arr), ["E414"]);
}

/// E501 on `find_all_text` counts the groups of the std module's `compile` only: a parameter
/// named `regex` whose own `compile` returns a `Regex` hides the module (#3680).
#[test]
fn a_shadowed_regex_is_not_counted_for_find_all_text() {
    let decls = "class Rx:\n    n: int\n\ntrait Compiles:\n\
                 \x20   def compile(self: Self, _: str) -> Regex: ...\n\n\
                 impl Compiles for Rx:\n    def compile(self: Self, _: str) -> Regex:\n\
                 \x20       return regex.compile(r\"\\d\")\n\n";
    let shadowed = format!(
        "{decls}def pairs(regex: Rx, s: str) -> list[str]:\n\
         \x20   return regex.compile(r\"(\\d)(x)\").find_all_text(s)\n\n\
         pub def main() uses io:\n    io.print(f\"{{pairs(Rx(n=0), 'a1x2')}}\")\n"
    );
    assert_eq!(codes(&shadowed), Vec::<String>::new());
    assert_eq!(run(&shadowed), "['1', '2']\n");
    let std = "def pairs(s: str) -> list[str]:\n\
               \x20   return regex.compile(r\"(\\d)(x)\").find_all_text(s)\n";
    assert_eq!(codes(std), ["E501"]);
}

/// #3968: hand-written Yan Core gets the std bodies its calls reach, so it runs as Yan Agent does.
#[test]
fn yan_core_calls_of_std_bodies_link_them() {
    let src = "module t\n\nfn main(cap io: Io) -> Unit {\n\
               \x20   var xs: List[i64] = std.list.new[i64]()\n\
               \x20   std.list.append[i64](inout xs, sink 3)\n\
               \x20   std.list.append[i64](inout xs, sink 3)\n\
               \x20   let v: View[i64] = std.list.view[i64](let xs)\n\
               \x20   let n: i64 = std.slices.count[i64](let v, let 3)\n\
               \x20   let b: bool = std.slices.contains[i64](let v, let 1)\n\
               \x20   let s: Str = std.fmt.show[i64](let n)\n\
               \x20   std.io.print(cap io, let s)\n\
               \x20   let t: Str = std.fmt.show[bool](let b)\n\
               \x20   std.io.print(cap io, let t)\n\
               \x20   ret ()\n}\n";
    let (m, d) = yan_core::parse("t.yir", src);
    assert!(d.is_empty(), "{d:?}");
    let mut m = m.expect("parses");
    let linked = crate::std_bodies(&m);
    let names: Vec<String> = (linked.iter())
        .filter_map(|it| match &it.kind {
            y::ItemKind::Fn(f) => Some(f.path.join(".")),
            _ => None,
        })
        .collect();
    assert!(names.contains(&"std.slices.count".to_owned()), "{names:?}");
    assert!(
        names.contains(&"std.slices.contains".to_owned()),
        "{names:?}"
    );
    m.items.extend(linked);
    let checked = yan_check::check("t.yir", src, &m);
    assert!(checked.is_empty(), "{checked:?}");
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).expect("utf-8"), "2\nFalse\n");
}

/// #4015 review: Yan Agent's Core with its linked std bodies taken out gets them back, those
/// over a std class (`Match`) and bare prelude calls (`all`) included, and runs the same.
#[test]
fn yan_core_without_its_std_bodies_links_them_again() {
    let src = "pub def main() uses io:\n    r = regex.compile(r\"(\\d+)-(\\d+)\")\n\
               \x20   m = r.search(\"on 2024-10\") else return\n\
               \x20   io.print(f\"{m.text()} {m.group(2)} {m.start()} {m.end()}\")\n\
               \x20   xs = [True, False]\n    io.print(f\"{all(xs)} {any(xs)}\")\n";
    let want = run(src);
    let (h, _) = yan_yag::parse("t.yag", src, false);
    let (full, _) = elaborate("t.yag", src, &h.expect("parses"), Options::default()).expect("ok");
    let linked = |it: &y::Item| {
        matches!(&it.kind, y::ItemKind::Fn(f)
            if f.path[0] == "std" || matches!(f.path.as_slice(), [n] if n == "all" || n == "any"))
    };
    let mut m = full.clone();
    m.items.retain(|it| !linked(it));
    assert!(m.items.len() < full.items.len());
    let back = crate::std_bodies(&m);
    let names = |items: &[y::Item]| -> Vec<String> {
        let mut v: Vec<String> = (items.iter())
            .filter_map(|it| match &it.kind {
                y::ItemKind::Fn(f) if linked(it) => Some(f.path.join(".")),
                _ => None,
            })
            .collect();
        v.sort();
        v
    };
    assert_eq!(names(&back), names(&full.items));
    m.items.extend(back);
    let mut out = Vec::new();
    yan_interp::run(&m, &mut out).expect("runs");
    assert_eq!(String::from_utf8(out).expect("utf-8"), want);
}

/// #3559: `**`, `abs` of a `bigint` and a format spec call the prelude's helpers by their full
/// path, so a module function named like one never captures them, and a bare call still reaches
/// the module's own.
#[test]
fn a_module_function_named_like_a_prelude_helper_keeps_its_calls() {
    let src = "def int_pow(a: int, b: int) -> int:\n    return a + b\n\n\
               def bigint_abs(x: bigint) -> bigint:\n    return x\n\n\
               def fmt_pad(s: str, width: int, align: int, fill: str) -> str:\n    return f\"{s}{width}{align}{fill}\"\n\n\
               pub def main() uses io:\n    s = \"ab\"\n\
               \x20   io.print(f\"{int_pow(2, 3)} {2 ** 3} {abs(bigint(-4))} {bigint_abs(bigint(-4))} {s:>4} {fmt_pad(s, 4, 1, '*')}\")\n";
    assert_eq!(run(src), "5 8 4 -4   ab ab41*\n");
}

/// #4098: hand-written Yan Core that names a std type gets its declaration, with the std types
/// its fields name, as Yan Agent that names it does; none where the module declares it.
#[test]
fn yan_core_names_of_std_types_declare_them() {
    let decls = |m: &y::Module| -> Vec<String> {
        let mut v: Vec<String> = (m.items.iter())
            .filter_map(|it| match &it.kind {
                y::ItemKind::Record(r) => Some(format!("record {}", r.path.join("."))),
                y::ItemKind::Sum(s) => Some(format!("sum {}", s.path.join("."))),
                _ => None,
            })
            .collect();
        v.sort();
        v
    };
    let src = "module t\n\nfn main() -> Unit {\n    ret ()\n}\n";
    let (m, _) = yan_core::parse("t.yir", src);
    let mut m = m.expect("parses");
    let got = crate::std_types(&["EncodingError"], &m).expect("no own declaration");
    let module = |items: Vec<y::Item>| y::Module {
        header: Vec::new(),
        path: m.path.clone(),
        items,
    };
    assert_eq!(
        decls(&module(got.clone())),
        ["record EncodingError", "sum EncodingReason"]
    );
    // The same declarations as a Yan Agent module that names the type.
    let agent = "def f(n: int) -> char fail EncodingError:\n    return chr(n)?\n";
    let (h, _) = yan_yag::parse("a.yag", agent, false);
    let (a, _) = elaborate("a.yag", agent, &h.expect("parses"), Options::default()).expect("ok");
    for it in &got {
        assert!(a.items.contains(it), "{it:?}");
    }
    m.items.extend(got);
    assert_eq!(crate::std_types(&["EncodingError"], &m), Ok(Vec::new()));
    assert_eq!(crate::std_types(&["NoSuchType"], &m), Ok(Vec::new()));
}

/// #4110: a std signature resolves its type names in std. Beside a module's own
/// `EncodingError`, `chr` fails with std's, copied in as `std.encoding.EncodingError`, and the
/// bare name stays the module's; beside a module's own `EncodingReason`, std's `EncodingError`
/// keeps std's reason. `encoding.EncodingError` names the copy (R1274). A module that shadows
/// nothing gets no copy.
#[test]
fn a_std_signature_keeps_its_std_types_beside_a_module_of_the_same_names() {
    let core = |src: &str| {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let (y, d) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
        assert!(d.is_empty(), "{d:?}");
        yan_core::print(&y)
    };
    let error = "type Foo = A() | B()\n\nclass EncodingError:\n    at: int\n    reason: Foo\n\n\
                 def code(e: encoding.EncodingError) -> int:\n    return e.at\n\n\
                 def f(n: int) -> char:\n    return chr(n) else e -> c'?'\n\n\
                 def mine() -> EncodingError:\n    return EncodingError(at=1, reason=A())\n";
    let text = core(error);
    for want in [
        "pub record std.encoding.EncodingError { pub at: i64, pub reason: EncodingReason }",
        "record EncodingError { at: i64, reason: Foo }",
        "fn code(let e: std.encoding.EncodingError) -> i64",
        "Result[char, std.encoding.EncodingError] = try std.prelude.chr(let n)",
        "fn mine() -> EncodingError",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    let reason = "type EncodingReason = Custom()\n\n\
                  def f(n: int) -> char:\n    return chr(n) else e -> c'?'\n";
    let text = core(reason);
    for want in [
        "pub record EncodingError { pub at: i64, pub reason: std.encoding.EncodingReason }",
        "pub sum std.encoding.EncodingReason { Utf8, Hex, Base64, Scalar }",
        "sum EncodingReason { Custom }",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    let plain = core("def f(n: int) -> char:\n    return chr(n) else e -> c'?'\n");
    assert!(!plain.contains("std.encoding."), "{plain}");
    let src = "type Foo = A() | B()\n\nclass EncodingError:\n    at: int\n    reason: Foo\n\n\
               def text(n: int) -> str fail encoding.EncodingError:\n    c = chr(n)?\n    return f\"{c}\"\n\n\
               pub def main() uses io:\n    io.print(text(65) else e -> f\"{e} {e.at}\")\n\
               \x20   io.print(text(-1) else e -> f\"{e} {e.at}\")\n\
               \x20   io.print(f\"{EncodingError(at=3, reason=B()).at}\")\n";
    assert_eq!(run(src), "A\ninvalid scalar value at 0 0\n3\n");
}

/// #4125: what elaboration makes or recognizes of a std type names it as the module has it, the
/// copy beside a module's own type of that name (`Globals::std_name`): an omitted std default
/// and a module-qualified std variant (`Round`), `seeded(state)` (`RandState`), `Regex`'s
/// methods, the log levels (`Level`) and a derived `From` (`EncodingError`). Each Core passes
/// the checker and runs.
#[test]
fn elaboration_names_a_std_type_by_its_copy_beside_a_modules_own() {
    let round = "type Round = NearestEven() | Up()\n\n\
                 pub def main() uses io:\n\
                 \x20   io.print(f\"{math.floor_div(7.0, 2.0)} {math.floor_div(7.0, 2.0, round=math.Up())}\")\n\
                 \x20   io.print(f\"{Up() == Up()}\")\n";
    assert_eq!(run(round), "3.0 3.0\nTrue\n");
    let rand = "class RandState:\n    n: int\n\n\
                pub def main() uses io, rand:\n\
                \x20   with rand = seeded(7):\n\
                \x20       st = rand.state() else return\n\
                \x20       x = rand.next_u64()\n\
                \x20       with rand = seeded(st):\n\
                \x20           io.print(f\"{rand.next_u64() == x}\")\n";
    assert_eq!(run(rand), "True\n");
    let regex = "class Regex:\n    pat: str\n\n\
                 def find(p: str, s: str) -> list[str] fail regex.RegexError:\n\
                 \x20   r = regex.compile(p)?\n    return r.find_all_text(s)\n\n\
                 pub def main() uses io:\n\
                 \x20   io.print(f\"{find('[0-9]+', 'a12b3') else e -> []}\")\n";
    assert_eq!(run(regex), "['12', '3']\n");
    let level = "type Level = InfoLevel() | Loud()\n\n\
                 pub def main() uses io, log:\n\
                 \x20   log.info(\"a\")\n    log.warn(\"b\")\n    io.print(\"ok\")\n";
    assert_eq!(run(level), "ok\n");
    let from = "class EncodingError:\n    note: str\n\n\
                @derive(From)\n\
                type AppError = Enc(e: encoding.EncodingError) | Mine(m: EncodingError)\n\n\
                def letter(n: int) -> char fail AppError:\n    return chr(n)?\n\n\
                def text(n: int) -> str fail AppError:\n    c = letter(n)?\n    return f\"{c}\"\n\n\
                def kind(e: AppError) -> str:\n    match e:\n\
                \x20       case Enc(e=x):\n            return f\"enc {x.at}\"\n\
                \x20       case Mine(m=x):\n            return x.note\n\n\
                pub def main() uses io:\n\
                \x20   io.print(text(65) else e -> kind(e))\n\
                \x20   io.print(text(-1) else e -> kind(e))\n";
    assert_eq!(run(from), "A\nenc 0\n");
}

/// #4145: std.chan's `Full[T]` holds the bare name and std.actor's `Full` its full path, so each
/// is its own std type, named through its module.
#[test]
fn two_std_classes_of_one_name_keep_their_own_keys() {
    use crate::stdlib::{class_module, is_std_path, std_key};
    assert_eq!(std_key("chan", "Full").as_deref(), Some("Full"));
    assert_eq!(std_key("actor", "Full").as_deref(), Some("std.actor.Full"));
    assert_eq!(class_module("Full"), Some("chan"));
    assert_eq!(class_module("std.actor.Full"), Some("actor"));
    assert_eq!(std_key("error", "Stopped").as_deref(), Some("Stopped"));
    assert_eq!(std_key("util", "Stopped"), None);
    assert_eq!(std_key("actor", "NoSuchType"), None);
    assert!(is_std_path("std.actor.Full"));
    assert!(is_std_path("std.chan.Full"));
    assert!(!is_std_path("Full"));
    assert_eq!(
        crate::Ty::Data("std.actor.Full".into()).to_string(),
        "actor.Full"
    );
}

/// #4145: a failure elaboration adds where no signature names it is std's beside a module's own
/// type of its name: a handler call's `Stopped`, copied in with the `StopReason` its field
/// names, a send's `Full`, std.actor's beside a module's own and std.chan's, and a remote
/// call's transport failures. A module that declares none of those names gets no copy. Each
/// Core passes the checker and runs.
#[test]
fn a_synthesized_failure_is_std_beside_a_modules_own() {
    let core = |src: &str| {
        let (m, d) = yan_yag::parse("t.yag", src, false);
        assert!(d.is_empty(), "{d:?}");
        let (y, d) =
            elaborate("t.yag", src, &m.expect("parses"), Options::default()).expect("supported");
        assert!(d.is_empty(), "{d:?}");
        yan_core::print(&y)
    };
    let stopped = "class Stopped:\n    why: str\n\nclass C:\n    n: int\n\n\
                   def get(var self: C) -> int:\n    return self.n\n\n\
                   pub def main() uses io:\n    c = actor.spawn(C(n=4))\n\
                   \x20   io.print(f\"{c.get() else e -> -2}\")\n\
                   \x20   io.print(Stopped(why=\"mine\").why)\n";
    let text = core(stopped);
    for want in [
        "pub record std.error.Stopped { pub reason: StopReason }",
        "pub sum StopReason {",
        "record Stopped { why: Str }",
        "std.error.Stopped | Timeout | Cancelled | Deadlock",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    assert_eq!(run(stopped), "4\nmine\n");
    let full = "class Full:\n    why: str\n\nclass Log:\n    n: int\n\n\
                def add(var self: Log, v: int):\n    self.n += v\n\n\
                pub def main() uses io, nondet:\n\
                \x20   a: Actor[Log, Reject] = actor.spawn(Log(n=0), capacity=1)\n\
                \x20   actor.send(a).add(1) else e -> io.print(f\"{e}\")\n\
                \x20   actor.send(a).add(2) else e -> io.print(f\"{e}\")\n\
                \x20   io.print(Full(why=\"mine\").why)\n";
    let text = core(full);
    for want in [
        "pub record std.actor.Full {}",
        "record Full { why: Str }",
        "Stopped | std.actor.Full",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    // The module declares a `Full`, so it holds `std.chan.Full`'s copy too, reached or not
    // (#4188), and the bare `Full` stays its own.
    assert!(
        text.contains("pub record std.chan.Full[T: Type] { pub value: T }"),
        "{text}"
    );
    assert_eq!(run(full), "Undelivered(reason=Full(), args=(2,))\nmine\n");
    let both = "class Full:\n    why: str\n\nclass Log:\n    n: int\n\n\
                def add(var self: Log, v: int):\n    self.n += v\n\n\
                def push(var tx: Sender[int], v: int) -> str fail chan.Full[int] | Cancelled uses nondet:\n\
                \x20   tx.try_send(v)?\n    return \"sent\"\n\n\
                pub def main() uses io, nondet:\n\
                \x20   a: Actor[Log, Reject] = actor.spawn(Log(n=0), capacity=1)\n\
                \x20   actor.send(a).add(1) else e -> io.print(f\"{e}\")\n\
                \x20   actor.send(a).add(2) else e -> io.print(f\"{e}\")\n\
                \x20   tx, rx = Channel[int](1)\n\
                \x20   io.print(push(&tx, 1) else e -> f\"{e}\")\n\
                \x20   io.print(push(&tx, 2) else e -> f\"{e}\")\n\
                \x20   io.print(Full(why=\"mine\").why)\n\
                \x20   _ = rx\n";
    let text = core(both);
    for want in [
        "pub record std.actor.Full {}",
        "pub record std.chan.Full[T: Type] { pub value: T }",
        "record Full { why: Str }",
    ] {
        assert!(text.contains(want), "{want}\n{text}");
    }
    assert_eq!(
        run(both),
        "Undelivered(reason=Full(), args=(2,))\nsent\nFull(value=2)\nmine\n"
    );
    let plain = core(&stopped.replace("Stopped", "Mine"));
    assert!(!plain.contains("std.error."), "{plain}");
}

/// Every std body, generic over its type parameters, keeps the ownership rules a program's
/// functions do. `slices.get` once gave out an element its list went on owning.
#[test]
fn every_std_body_passes_the_checks_of_yan_core() {
    let std = &crate::stdlib::STD;
    let mut seeds: Vec<String> = (std.fns_with_bodies()).map(str::to_owned).collect();
    seeds.sort_unstable();
    assert!(seeds.contains(&"std.slices.get".to_owned()));
    let (h, _) = yan_yag::parse("bodies.yag", "", false);
    let h = h.expect("parses");
    let (mut errors, mut apart) = (Vec::new(), Vec::new());
    for seed in seeds {
        let one = || elaborate("bodies.yag", "", &h, Options::default());
        let Ok((m, _)) = crate::stdlib::with_seeds(vec![seed.clone()], one) else {
            apart.push(seed);
            continue;
        };
        let found = yan_check::check("bodies.yag", "", &m).into_iter();
        let found = found.filter(|d| d.severity == yan_diag::Severity::Error);
        errors.extend(found.map(|d| format!("{seed}: {} {}: {}", d.code, d.item, d.message)));
    }
    // Each names a type of its module, which only a program that names the type declares.
    let named = [
        "array.checked2",
        "math.fp_class",
        "sync.atomic.fetch_update",
    ];
    assert_eq!(apart, named.map(|f| format!("std.{f}")));
    assert!(errors.is_empty(), "{errors:#?}");
}
