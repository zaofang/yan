//! The item attributes of Yan Core (3.5): the closed set an item may carry, which items each
//! applies to and the arguments each takes. The elaborator writes them to carry facts for later
//! passes (`@linear`, `@layout`, `@std`, ...); hand-written Yan Core may write the same. Any
//! other attribute, one on an item it does not apply to or with arguments it does not take, and
//! one written twice on an item, is E146 at the item, and so is `@std` on a trait the std
//! sources do not declare (decision #2782 item 2). Nothing is dropped silently (practice 13).

use std::collections::HashSet;
use std::sync::OnceLock;

use crate::arbitrary::DRAWS;
use crate::ast::{Attr, AttrArg, ConstVal, Item, ItemKind, Literal};
use crate::facts::Repr;
use crate::sharing::SHARED;
use crate::trait_call::{STD_MARK, std_trait};

/// The attribute of a function that C calls by the name in it (12.7).
pub const EXPORT: &str = "export";

/// The attribute of a function that the `kernel` profile applies to (17.1).
pub const KERNEL: &str = "kernel";

/// The keywords of C that start with a small letter: C17's, and three that compilers take besides.
const C_WORDS: [&str; 37] = [
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "asm",
    "typeof",
    "constexpr",
];

/// The names that the C libraries of Linux and macOS have, and the runtime (`tools/c_names.py`).
const C_LIBRARY: &str = include_str!("c_names.txt");

/// What starts the names that C leaves to its implementation, and those of Yan's runtime and of two
/// libraries in it.
const TAKEN: [&str; 5] = ["_", "yan_rt_", "yan_world_", "blake3_", "cr_"];

/// Whether C can call a function of a program by the name `s`: a C identifier that no C program
/// has already, nor the name of what frees its result. A program or library with a `free` or a
/// `write` of its own would put it in the place of the one that the runtime and the C library call.
pub fn is_c_name(s: &str) -> bool {
    static LIBRARY: OnceLock<HashSet<&str>> = OnceLock::new();
    let word = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let library = LIBRARY.get_or_init(|| C_LIBRARY.lines().collect());
    s.bytes().all(word)
        && s.bytes().next().is_some_and(|b| !b.is_ascii_digit())
        && s != "main"
        && !C_WORDS.contains(&s)
        && !TAKEN.iter().any(|t| s.starts_with(t))
        && !library.contains(s)
        && !library.contains(format!("{s}_free").as_str())
}

/// The export that has the C name `s` for what frees its result or its error (12.7, RFC 0265). It
/// has the name whatever its type is, so a new type of one export takes no name from another.
pub fn frees(s: &str) -> Option<&str> {
    (s.strip_suffix("_free")).or_else(|| s.strip_suffix("_free_err"))
}

/// The C name of `it`, a function with [`EXPORT`].
pub fn exported(it: &Item) -> Option<&str> {
    let a = it.attrs.iter().find(|a| a.name == EXPORT)?;
    match a.args.as_deref()? {
        [
            AttrArg {
                value: ConstVal::Lit(Literal::Str(s)),
                ..
            },
        ] => Some(s),
        _ => None,
    }
}

/// The code of an item attribute Yan Core does not define where it is written (3.5).
pub const CODE: &str = "E146";

/// The kinds of item an attribute applies to.
#[derive(Clone, Copy, PartialEq, Eq)]
enum On {
    Record,
    Sum,
    Newtype,
    Fn,
    Gen,
    Inst,
    Test,
    Trait,
    Extern,
    /// An impl, const or lazy: no attribute applies to one.
    Other,
}

/// Whether arguments `args` are the ones an attribute takes.
type Takes = fn(Option<&[AttrArg]>) -> bool;

fn none(args: Option<&[AttrArg]>) -> bool {
    args.is_none()
}

/// One positive integer: `@cases(200)`.
fn count(args: Option<&[AttrArg]>) -> bool {
    matches!(
        args,
        Some([AttrArg { name: None, value: ConstVal::Lit(Literal::Int(n)) }])
            if n.parse::<u32>().is_ok_and(|n| n > 0)
    )
}

/// None, or the handler a test pins: `@explore`, `@explore(pct(3, 100))`.
fn handler(args: Option<&[AttrArg]>) -> bool {
    matches!(
        args,
        None | Some([AttrArg {
            name: None,
            value: ConstVal::Call(..)
        }])
    )
}

/// One string, a C name: `@export("add")`.
fn c_name(args: Option<&[AttrArg]>) -> bool {
    matches!(
        args,
        Some([AttrArg {
            name: None,
            value: ConstVal::Lit(Literal::Str(s))
        }]) if is_c_name(s)
    )
}

/// One string, the tool's schema: `@tool("{...}")`.
fn text(args: Option<&[AttrArg]>) -> bool {
    matches!(
        args,
        Some([AttrArg {
            name: None,
            value: ConstVal::Lit(Literal::Str(_))
        }])
    )
}

/// A function for each of the parameters named, none twice.
fn functions(args: Option<&[AttrArg]>) -> bool {
    args.is_some_and(|args| {
        !args.is_empty()
            && args.iter().enumerate().all(|(k, a)| {
                a.name.is_some()
                    && matches!(&a.value, ConstVal::Path { fields: None, .. })
                    && args[..k].iter().all(|b| b.name != a.name)
            })
    })
}

/// A layout `facts::Repr` reads (5.2).
fn layout(args: Option<&[AttrArg]>) -> bool {
    Repr::of(&[Attr {
        name: "layout".into(),
        args: args.map(<[AttrArg]>::to_vec),
    }])
    .is_some()
}

/// Each item attribute of Yan Core: its name, the items it applies to and the arguments it
/// takes.
const ATTRS: [(&str, &[On], Takes); 15] = [
    // 5.4: values of the type are consumed exactly once (E412).
    ("linear", &[On::Record, On::Sum], none),
    // A record that stands for a newtype of the surfaces: one `value` field.
    ("newtype", &[On::Record], none),
    // 5.2, RFC 0083 D5.
    ("layout", &[On::Record, On::Sum, On::Newtype], layout),
    // 12.1, R1267: the library's capability is neither Send nor Sync.
    ("thread_affine", &[On::Extern], none),
    // R342: tasks that may run at once share the capability the trait declares.
    (SHARED, &[On::Trait], none),
    // R301: a property test's case budget.
    ("cases", &[On::Fn, On::Test], count),
    // RFC 0131 D3: the functions that draw a property test's arguments.
    (DRAWS, &[On::Fn], functions),
    // R304: the handler `yan test --explore` runs the test under.
    ("explore", &[On::Fn, On::Test], handler),
    // 7.6: the stored trace a test replays.
    ("replay", &[On::Fn, On::Test], text),
    // The schema of a function served as a tool.
    ("tool", &[On::Fn], text),
    // R1351: the declaration of a std trait.
    (STD_MARK, &[On::Trait], none),
    // 12.7: the C name of a function that C calls.
    (EXPORT, &[On::Fn], c_name),
    // 17.1: the function and what it calls keep the `kernel` profile (E320).
    (KERNEL, &[On::Fn], none),
    // 10.6: optimization hints.
    ("inline", &[On::Fn, On::Gen, On::Inst], none),
    ("cold", &[On::Fn, On::Gen, On::Inst], none),
];

fn on(k: &ItemKind) -> On {
    match k {
        ItemKind::Record(_) => On::Record,
        ItemKind::Sum(_) => On::Sum,
        ItemKind::Newtype(_) => On::Newtype,
        ItemKind::Fn(_) => On::Fn,
        ItemKind::Gen(_) => On::Gen,
        ItemKind::Inst(_) => On::Inst,
        ItemKind::Test(_) => On::Test,
        ItemKind::Trait(_) => On::Trait,
        ItemKind::Extern(_) => On::Extern,
        ItemKind::Impl(_) | ItemKind::Const(_) | ItemKind::Lazy(_) => On::Other,
    }
}

/// What is wrong with one attribute of an item: its index among the item's attributes, and a
/// message key of E146 with its arguments.
pub type Problem = (usize, &'static str, Vec<(&'static str, String)>);

/// Each attribute of `it` that Yan Core does not define where it is written, in order.
pub fn problems(it: &Item) -> Vec<Problem> {
    let mut out = Vec::new();
    let kind = item_word(&it.kind);
    for (k, a) in it.attrs.iter().enumerate() {
        let name = a.name.clone();
        let Some((_, ons, takes)) = ATTRS.iter().find(|(n, ..)| *n == a.name) else {
            out.push((k, "E146.unknown", vec![("name", name)]));
            continue;
        };
        if it.attrs[..k].iter().any(|b| b.name == a.name) {
            out.push((k, "E146.twice", vec![("name", name)]));
        } else if !ons.contains(&on(&it.kind)) {
            out.push((
                k,
                "E146.misplaced",
                vec![("name", name), ("kind", kind.into())],
            ));
        } else if !takes(a.args.as_deref()) {
            out.push((k, "E146.arguments", vec![("name", name)]));
        } else if a.name == EXPORT && matches!(&it.kind, ItemKind::Fn(f) if !f.tparams.is_empty()) {
            let kind = "generic fn".into();
            out.push((k, "E146.misplaced", vec![("name", name), ("kind", kind)]));
        } else if a.name == STD_MARK
            && let ItemKind::Trait(t) = &it.kind
            && !std_trait(&t.path.join("."))
        {
            out.push((k, "E146.not_std", vec![("tr", t.path.join("."))]));
        }
    }
    out
}

/// The keyword of an item kind, as Yan Core writes it.
fn item_word(k: &ItemKind) -> &'static str {
    match k {
        ItemKind::Fn(_) => "fn",
        ItemKind::Gen(_) => "gen",
        ItemKind::Record(_) => "record",
        ItemKind::Sum(_) => "sum",
        ItemKind::Newtype(_) => "newtype",
        ItemKind::Trait(_) => "trait",
        ItemKind::Impl(_) => "impl",
        ItemKind::Const(_) => "const",
        ItemKind::Lazy(_) => "lazy",
        ItemKind::Test(_) => "test",
        ItemKind::Extern(_) => "extern",
        ItemKind::Inst(_) => "inst",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn keys(src: &str) -> Vec<Vec<&'static str>> {
        let (m, d) = crate::parse("t.yir", src);
        assert!(d.is_empty(), "{d:?}");
        let m = m.expect("parses");
        (m.items.iter())
            .map(|it| problems(it).into_iter().map(|(_, k, _)| k).collect())
            .collect()
    }

    #[test]
    fn each_attribute_is_checked_by_name_place_and_arguments() {
        let src = "module t
@linear
@layout(c)
record A { x: i64 }
@bogus
record B { x: i64 }
@linear
fn f() -> Unit {
    ret ()
}
@cases(0)
@inline
@inline
fn test_g() -> Unit {
    ret ()
}
@std
pub trait Sched {
    fn width(let self: Self) -> i64
}
@std
pub trait Mine {
    fn width(let self: Self) -> i64
}
@std(x)
pub trait Exit {
    fn code(let self: Self) -> u8
}
";
        assert_eq!(
            keys(src),
            [
                vec![],
                vec!["E146.unknown"],
                vec!["E146.misplaced"],
                vec!["E146.arguments", "E146.twice"],
                vec![],
                vec!["E146.not_std"],
                vec!["E146.arguments"],
            ]
        );
    }
}
