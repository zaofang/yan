//! The text of every panic message (8.3), one source for the interpreter, the checked machine and
//! native code: `panic(kind): message` reads the same on each backend, so an
//! `ex E panics kind "text"` gives one verdict (RFC 0128 D6, #2681 item 4).
//!
//! A raise site names a *site key*. A kind of [`crate::panic_kind::KINDS`] is a key whose message
//! is the kind's [`generic`] text, or the text its operand fields give (`bounds` with `index` and
//! `length`). `kind.site` is a site of [`SITES`] with a message of its own. The interpreter calls
//! the functions below with the values it holds; native code passes the key and the operand
//! fields of R796 to `yan_rt_panic*`, which call [`describe`]. A key outside both lists is a
//! compiler bug and stops the process (fail loud).

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::cell::Cell;
use core::fmt::Display;

use crate::abi::PanicOperand;

/// Kinds raised outside the closed list of 8.3, each for the reason RFC 0128 D5 gives:
/// `compile_error` and `toolchain` stop stage 0 at compile time and are reported as
/// diagnostics; so do `reify`, a `record_type` or `sum_type` of stage 0 that names a field or
/// variant twice (RFC 0051 D3), `reify_params`, a reifier call that breaks the parameter rule
/// (E292, RFC 0107 D4), `reify_type_name` and `reify_field_name`, a reifier call that declares a
/// name 13.1 does not allow (E112 and E110, RFC 0176 D4), and `layout_default`, `no_layout` and `no_field`, a layout
/// query of stage 0 with no answer, which the elaborator reports as E914, E915 and E203
/// (RFC 0083 D3). `stage0_extern` rejects a foreign call at stage 0 (E268).
/// `forged` is undefined behaviour (6.7 item 9), reported as such under `--ub`.
pub const OUTSIDE: &[&str] = &[
    "compile_error",
    "toolchain",
    "reify",
    "reify_params",
    "reify_type_name",
    "reify_field_name",
    "layout_default",
    "no_layout",
    "no_field",
    "stage0_extern",
    "forged",
];

/// A raise site with a message of its own: `key` is `kind.site`.
pub struct Site {
    pub key: &'static str,
    pub kind: &'static str,
    pub text: &'static str,
}

const fn site(key: &'static str, kind: &'static str, text: &'static str) -> Site {
    Site { key, kind, text }
}

/// Every raise site with a message of its own. The operand sites (`overflow.add` and the
/// rest) take their message from their fields; their text is the one printed without them.
pub const SITES: &[Site] = &[
    site("overflow.add", "overflow", "integer overflow"),
    site("overflow.sub", "overflow", "integer overflow"),
    site("overflow.mul", "overflow", "integer overflow"),
    site("overflow.floordiv", "overflow", "integer overflow"),
    site(
        "overflow.float_to_int",
        "overflow",
        "float to integer conversion of NaN or of a value outside the integer type",
    ),
    site("div_zero.floordiv", "div_zero", "division by zero"),
    site("div_zero.mod", "div_zero", "division by zero"),
    site("bounds.pop_list", "bounds", "pop from an empty list"),
    site("bounds.pop_deque", "bounds", "pop from an empty deque"),
    site(
        "bounds.popleft_deque",
        "bounds",
        "popleft from an empty deque",
    ),
    site("bounds.pop_heap", "bounds", "pop from an empty heap"),
    site(
        "bounds.pop_bytearray",
        "bounds",
        "pop from an empty bytearray",
    ),
    site("contract.ensures", "contract", "postcondition failed"),
    site("contract.invariant", "contract", "loop invariant failed"),
    site("contract.decreases", "contract", "decreases measure failed"),
    site(
        "contract.sender_closed",
        "contract",
        "a `Sender` was used after `close`",
    ),
    site(
        "contract.undeclared_failure",
        "contract",
        "a failure outside the declared fail type",
    ),
    site(
        "contract.pct_args",
        "contract",
        "precondition `depth >= 1 and steps >= 1` of `pct` failed",
    ),
    site(
        "contract.spawn_capacity",
        "contract",
        "precondition `capacity >= 1` of `spawn` failed",
    ),
    site(
        "contract.sim_nodes",
        "contract",
        "precondition `nodes >= 1` of `sim` failed",
    ),
    site(
        "contract.cluster_node",
        "contract",
        "`On(node)` names a node outside this cluster",
    ),
    site(
        "deadlock.mutex_relock",
        "deadlock",
        "a task locked a `Mutex` it already holds",
    ),
    site(
        "deadlock.lazy_reentry",
        "deadlock",
        "a `Lazy` forced inside its own initializer",
    ),
    site(
        "value.closure_copy",
        "value",
        "a copy of a closure that owns a value native code cannot copy",
    ),
    site("alloc.exhausted", "alloc", "out of memory"),
    site(
        "unreachable.ref_dropped",
        "unreachable",
        "a `Ref` was used after its arena was dropped",
    ),
    site(
        "unreachable.no_value",
        "unreachable",
        "the value of an `Option` that is `None`",
    ),
];

/// The message of a panic of `kind` whose site gives no specific one. Every kind of 8.3 and of
/// [`OUTSIDE`] has one; any other name is a compiler bug.
pub fn generic(kind: &str) -> &'static str {
    match kind {
        "overflow" => "integer overflow",
        "div_zero" => "division by zero",
        "contract" => "precondition failed",
        "exclusivity" => "two mutable accesses to the same place",
        "bounds" => "index out of range",
        "shape" => "the shapes of the operands do not agree",
        "unreachable" => "reached code marked unreachable",
        "assert" => "assertion failed",
        "deadlock" => "every task is blocked",
        "diverged" => "a replayed operation differs from its trace",
        "value" => "invalid value",
        "conversion" => "the value does not fit the target type",
        "alloc" => "a count too large to allocate",
        "crypto_rand" => "the operating system's random generator failed",
        "shutdown" => "a task outlived the cancel grace of a drained scope",
        "supervisor" => "a supervisor exceeded its restart intensity",
        "wire" => "a value the Wire codec rejects",
        "stack" => "the stack overflowed",
        "compile_error" => "stage 0 reached `compile_error`",
        "toolchain" => "a toolchain query failed",
        "reify" => "a reified type names a field or variant twice",
        "reify_params" => "a reified type's parameters are not its own",
        "reify_type_name" => "a reified type or variant name is not a 13.1 type name",
        "reify_field_name" => "a reified field name is not a 13.1 value name",
        "layout_default" => "a default layout, which only an ffi module or std may observe",
        "no_layout" => "a type with no layout to ask for",
        "no_field" => "a type with no such field",
        "stage0_extern" => "a foreign call at stage 0",
        "forged" => "a capability made from bytes",
        _ => panic!("`{kind}` is no panic kind of 8.3 (yan_rt::panic_kind::KINDS)"),
    }
}

/// The kind a site key raises, or `None` for a key that is no kind of 8.3, of [`OUTSIDE`] or of
/// [`SITES`].
pub fn kind_of(key: &str) -> Option<&'static str> {
    if let Some(k) = crate::panic_kind::KINDS
        .iter()
        .chain(OUTSIDE)
        .find(|k| **k == key)
    {
        return Some(k);
    }
    SITES.iter().find(|s| s.key == key).map(|s| s.kind)
}

/// The kind a panic raised at site `key` reports.
///
/// # Panics
/// When `key` names no kind or site: a compiler bug.
pub fn raised_kind(key: &str) -> &'static str {
    match kind_of(key) {
        Some(kind) => kind,
        None => panic!("`{key}` is no panic kind of 8.3 and no site of yan_rt::panic_text::SITES"),
    }
}

/// The integer operation of an `overflow` or `div_zero` panic.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    Add,
    Sub,
    Mul,
    FloorDiv,
    Mod,
}

impl Arith {
    /// The operation of an operand site key (`overflow.add`, `div_zero.mod`).
    fn of_key(key: &str) -> Option<Arith> {
        Some(match key.split_once('.')?.1 {
            "add" => Arith::Add,
            "sub" => Arith::Sub,
            "mul" => Arith::Mul,
            "floordiv" => Arith::FloorDiv,
            "mod" => Arith::Mod,
            _ => return None,
        })
    }

    /// The site key of an `overflow` (`div_zero` false) or `div_zero` panic of this operation.
    pub fn key(self, div_zero: bool) -> &'static str {
        match (self, div_zero) {
            (Arith::Add, false) => "overflow.add",
            (Arith::Sub, false) => "overflow.sub",
            (Arith::Mul, false) => "overflow.mul",
            (Arith::FloorDiv | Arith::Mod, false) => "overflow.floordiv",
            (Arith::Mod, true) => "div_zero.mod",
            (_, true) => "div_zero.floordiv",
        }
    }
}

/// `index i is out of range for length len`: a `bounds` panic of an index.
pub fn index(i: i128, len: i128) -> String {
    format!("index {i} is out of range for length {len}")
}

/// `slice i:j is out of range for length len`: a `bounds` panic of an exact slice.
pub fn slice(i: i128, j: i128, len: i128) -> String {
    format!("slice {i}:{j} is out of range for length {len}")
}

/// `a + b overflows ty` and the like: an `overflow` panic of `op` on operands of type `ty`.
pub fn overflow(op: Arith, a: impl Display, b: impl Display, ty: &str) -> String {
    let what = match op {
        Arith::Add => format!("{a} + {b}"),
        Arith::Sub => format!("{a} - {b}"),
        Arith::Mul => format!("{a} * {b}"),
        Arith::FloorDiv | Arith::Mod => format!("floor division of {a} by {b}"),
    };
    format!("{what} overflows {ty}")
}

/// A `supervisor` panic: a supervisor restarted more than `n` children in `period_ns` (R981).
pub fn supervisor_intensity(
    n: impl core::fmt::Display,
    period_ns: impl core::fmt::Display,
) -> String {
    format!("a supervisor exceeded its restart intensity of {n} per {period_ns} ns")
}

/// A `wire` panic: a start argument of `cluster.spawn` that the Wire codec rejects, for the
/// shown reason `why` (R989).
pub fn wire_start(why: impl core::fmt::Display) -> String {
    format!("a start argument: {why}")
}

/// A `conversion` panic of `int(s)` on text `s` that is no integer literal (R935): `s` shows as a
/// `Str` side of an `assert` does, its type name or in a local debug run an excerpt (R1495).
pub fn int_literal(s: &str) -> String {
    int_literal_shown(s, local_debug())
}

fn int_literal_shown(s: &str, excerpts: bool) -> String {
    format!("invalid literal for int(): {}", str_side(s).shown(excerpts))
}

/// A `conversion` panic of `float(s)` on text `s` that is no float literal (R1057), `s` shown as
/// in [`int_literal`].
pub fn float_literal(s: &str) -> String {
    float_literal_shown(s, local_debug())
}

fn float_literal_shown(s: &str, excerpts: bool) -> String {
    format!(
        "could not convert string to float: {}",
        str_side(s).shown(excerpts)
    )
}

/// The input of `int(s)` or `float(s)`, a `Str`.
fn str_side(text: &str) -> Side<'_> {
    Side::Text {
        ty: TEXT_TYPES[0],
        text,
    }
}

/// A `bounds` panic of indexing a dict, or a sorted dict when `sorted`, with a key it does not
/// hold (R884): the key shows as a side of an `assert` does, a number by value, other keys by
/// their type name, and a text key in a local debug run as an excerpt (R1495).
pub fn missing_key(key: Side<'_>, sorted: bool) -> String {
    missing_key_shown(key, sorted, local_debug())
}

fn missing_key_shown(key: Side<'_>, sorted: bool, excerpts: bool) -> String {
    let dict = if sorted { "sorted dict" } else { "dict" };
    format!("key {} is not in the {dict}", key.shown(excerpts))
}

/// The static types whose `assert` sides are text (8.3, R796): a local debug run may show an
/// excerpt of such a side. [`Side::code`] numbers them from 2.
pub const TEXT_TYPES: [&str; 3] = ["Str", "char", "StrView"];

/// The static types other than the integers whose `assert` sides are numbers, as Yan Core prints
/// them: the types R796 gives operand fields, a float, a `bool` or a unit-carrying number.
const NUMBER_TYPES: &[&str] = &["f32", "f64", "bool", "Duration", "Instant"];

/// Whether `ty` is an integer type as Yan Core prints it (3.4, 11): a fixed or arbitrary width
/// `iN` or `uN` of 1 to 128 bits, `bigint`, or an address, `Addr`. Each is a number of R796.
pub fn is_integer_type(ty: &str) -> bool {
    if matches!(ty, "bigint" | "Addr") {
        return true;
    }
    ty.split_at_checked(1).is_some_and(|(sign, bits)| {
        matches!(sign, "i" | "u")
            && !bits.starts_with('0')
            && bits.bytes().all(|b| b.is_ascii_digit())
            && bits.parse::<u8>().is_ok_and(|n| (1..=128).contains(&n))
    })
}

/// The generic types whose instances are unit-carrying numbers (11.4).
const NUMBER_HEADS: &[&str] = &["Quantity", "QuantityPoint"];

/// The longest excerpt of a text side a local debug run shows, in chars of its escaped form,
/// quotes left out (8.3).
pub const EXCERPT_CHARS: usize = 64;

/// How an `assert` message shows a side of the comparison it tested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SideKind {
    /// A number (R796): its value, as `repr` shows it inside a container.
    Value,
    /// Text, of type `TEXT_TYPES[i]`: its type name, or in a local debug run an escaped excerpt.
    Text(usize),
    /// Anything else (text inside a container, bytes, a collection, a record or sum, `Secret`,
    /// `Untrusted`, a pointer): its type name only.
    Type,
}

/// How an `assert` message shows a side of static type `ty`, the type as Yan Core prints it
/// (`yan_core::type_text`). The interpreter and native code both ask here, so a side reads the
/// same on every backend.
pub fn side_kind(ty: &str) -> SideKind {
    if let Some(i) = TEXT_TYPES.iter().position(|t| *t == ty) {
        return SideKind::Text(i);
    }
    let head = ty.split_once('[').map_or(ty, |(h, _)| h);
    if is_integer_type(ty) || NUMBER_TYPES.contains(&ty) || NUMBER_HEADS.contains(&head) {
        SideKind::Value
    } else {
        SideKind::Type
    }
}

/// One side of the comparison a failed `assert` tested.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side<'a> {
    /// A number, as `repr` shows it inside a container.
    Value(&'a str),
    /// Text: its type name `ty` and its content `text`, unescaped.
    Text { ty: &'a str, text: &'a str },
    /// Its type name.
    Type(&'a str),
}

impl<'a> Side<'a> {
    /// The side of kind `kind` and static type `ty`, with `s` its `repr` for a number, its content
    /// for text, and unused otherwise.
    pub fn new(kind: SideKind, ty: &'a str, s: &'a str) -> Side<'a> {
        match kind {
            SideKind::Value => Side::Value(s),
            SideKind::Text(_) => Side::Text { ty, text: s },
            SideKind::Type => Side::Type(ty),
        }
    }

    /// The number native code passes for a side of `kind` (`yan_rt_assert_text`): 0 for a number,
    /// 1 for a type name, `2 + i` for text of type `TEXT_TYPES[i]`.
    pub fn code(kind: SideKind) -> i64 {
        match kind {
            SideKind::Value => 0,
            SideKind::Type => 1,
            SideKind::Text(i) => 2 + i as i64,
        }
    }

    /// The side native code passes as `code` with the string `s`: a number's `repr`, a type name,
    /// or text's content.
    ///
    /// # Panics
    /// On a code [`Side::code`] does not give: a compiler bug.
    pub fn decode(code: i64, s: &'a str) -> Side<'a> {
        match code {
            0 => Side::Value(s),
            1 => Side::Type(s),
            _ => match usize::try_from(code - 2)
                .ok()
                .and_then(|i| TEXT_TYPES.get(i))
            {
                Some(ty) => Side::Text { ty, text: s },
                None => panic!("{code} is no `assert` side code (yan_rt::panic_text::Side::code)"),
            },
        }
    }

    fn shown(self, excerpts: bool) -> String {
        match self {
            Side::Value(s) | Side::Type(s) => s.to_owned(),
            Side::Text { text, .. } if excerpts => excerpt(text),
            Side::Text { ty, .. } => ty.to_owned(),
        }
    }
}

crate::os::per_thread! {
    /// Whether the run on this thread is a local debug run (8.3, R1492): the one place the mode
    /// lives. It is per thread, not per process, so runs that overlap in one process (the MCP
    /// server's `run_tests` and `query`, tests of the toolchain) keep their own modes; a thread a
    /// run starts takes the run's mode with [`Mode::here`] and [`Mode::enter`]. Off on a thread
    /// that was given none, so a thread that misses it shows type names, never an excerpt.
    static LOCAL_DEBUG: Cell<bool> = const { Cell::new(false) };
}

/// Mark the run this thread starts as a local debug run (8.3), or as none: a run `yan run`
/// starts at level `check`, or one of `yan debug`, `yan replay` and `yan profile`. Text sides
/// of a failed `assert` then show an excerpt in place of their type name. Off by default, so an
/// executable `yan build` wrote never shows one. The threads the run starts inherit the mode
/// through [`Mode`].
pub fn set_local_debug(on: bool) {
    LOCAL_DEBUG.with(|m| m.set(on));
}

/// A local debug run on this thread for as long as it lives: [`LocalDebugRun::start`] marks the
/// thread's run as one, and the drop puts back what was set before, on every exit, an error or
/// an unwind included. A command that runs programs inside a longer-lived process (the MCP
/// server's `run_tests`) leaves the mode as it found it for the next request, and a run on
/// another thread never sees it. The guard is not `Send`: it ends on the thread it began on.
#[must_use = "the mode ends when the guard drops"]
pub struct LocalDebugRun {
    before: bool,
    _here: core::marker::PhantomData<*const ()>,
}

impl LocalDebugRun {
    /// Mark this thread's run as a local debug run until the guard drops.
    pub fn start() -> LocalDebugRun {
        LocalDebugRun {
            before: LOCAL_DEBUG.with(|m| m.replace(true)),
            _here: core::marker::PhantomData,
        }
    }
}

impl Drop for LocalDebugRun {
    fn drop(&mut self) {
        LOCAL_DEBUG.with(|m| m.set(self.before));
    }
}

/// The mode of the run on this thread, carried to a thread the run starts: take it with
/// [`Mode::here`] before the spawn and run the thread's body under [`Mode::enter`]. Every
/// thread that runs program code for a run (the interpreter's deep-stack thread, the machine's,
/// a native `par` worker) takes it so; one that does not shows type names only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use = "a mode does nothing until a thread enters it"]
pub struct Mode {
    local_debug: bool,
}

impl Mode {
    /// The mode of the run on this thread.
    pub fn here() -> Mode {
        Mode {
            local_debug: local_debug(),
        }
    }

    /// No local debug run, whatever the run on this thread: stage 0 (8.3).
    pub const OFF: Mode = Mode { local_debug: false };

    /// Run `f` on this thread in this mode, and put back the thread's own mode after it, on
    /// every exit, an unwind included.
    pub fn enter<T>(self, f: impl FnOnce() -> T) -> T {
        struct Restore(bool);
        impl Drop for Restore {
            fn drop(&mut self) {
                LOCAL_DEBUG.with(|m| m.set(self.0));
            }
        }
        let _restore = Restore(LOCAL_DEBUG.with(|m| m.replace(self.local_debug)));
        f()
    }
}

/// Whether a panic raised on this thread shows text excerpts: the run on this thread is a local
/// debug run, outside [`outside_local_debug`].
pub fn local_debug() -> bool {
    LOCAL_DEBUG.with(Cell::get)
}

/// Run `f` with text excerpts off on this thread, whatever the run: stage 0 evaluates at
/// compile time, and its panics become diagnostics that read the same in every command (8.3).
pub fn outside_local_debug<T>(f: impl FnOnce() -> T) -> T {
    Mode::OFF.enter(f)
}

/// The escape of `c` inside an excerpt quoted with `q`, or `None` when it prints as itself:
/// backslash and the quote, then as R1444 escapes diagnostic text a control character, U+2028
/// and U+2029, and also the bidirectional controls, which reorder a terminal line.
fn escape(c: char, q: char) -> Option<String> {
    Some(match c {
        '\\' => "\\\\".to_owned(),
        '\n' => "\\n".to_owned(),
        '\r' => "\\r".to_owned(),
        '\t' => "\\t".to_owned(),
        c if c == q => format!("\\{c}"),
        c if c.is_control()
            || matches!(
                c,
                '\u{2028}'
                    | '\u{2029}'
                    | '\u{61c}'
                    | '\u{200e}'
                    | '\u{200f}'
                    | '\u{202a}'..='\u{202e}'
                    | '\u{2066}'..='\u{2069}'
            ) =>
        {
            format!("\\u{{{:x}}}", c as u32)
        }
        _ => return None,
    })
}

/// The excerpt of a text side a local debug run shows (8.3): quoted as `repr` quotes text, each
/// character [`escape`] names escaped, cut at [`EXCERPT_CHARS`] chars of escaped text; a cut
/// excerpt ends `... (N chars)`, with `N` the length of the whole text.
pub fn excerpt(text: &str) -> String {
    let q = if text.contains('\'') && !text.contains('"') {
        '"'
    } else {
        '\''
    };
    let (mut body, mut width, mut cut) = (String::new(), 0, false);
    for c in text.chars() {
        let e = escape(c, q);
        let w = e.as_ref().map_or(1, |e| e.chars().count());
        if width + w > EXCERPT_CHARS {
            cut = true;
            break;
        }
        width += w;
        match e {
            Some(e) => body.push_str(&e),
            None => body.push(c),
        }
    }
    if cut {
        format!("{q}{body}{q}... ({} chars)", text.chars().count())
    } else {
        format!("{q}{body}{q}")
    }
}

/// An `assert` panic at source line `line` (R885): `line N`, and when the asserted bool was bound
/// by a comparison, `: left is L, right is R`. A number shows its value and any other side its
/// type name, except that a local debug run shows an excerpt of a text side (8.3, R796).
pub fn assert(line: impl Display, sides: Option<[Side<'_>; 2]>) -> String {
    assert_shown(line, sides, local_debug())
}

/// [`assert`], with `excerpts` in place of whether this is a local debug run.
pub fn assert_shown(line: impl Display, sides: Option<[Side<'_>; 2]>, excerpts: bool) -> String {
    match sides {
        Some([l, r]) => format!(
            "line {line}: left is {}, right is {}",
            l.shown(excerpts),
            r.shown(excerpts)
        ),
        None => format!("line {line}"),
    }
}

/// The `assert` panic of `std.test.assume(False)` outside a property test (R301).
pub const ASSUME_OUTSIDE: &str = "assume(False) outside a property test";

/// A `bounds` panic of `named(name)` on a match whose pattern has no group `name` (R910).
pub fn no_group(name: &str) -> String {
    format!("the pattern has no group named `{name}`")
}

/// What a run did where its trace holds another operation: it ended (R1484).
pub const END_OF_RUN: &str = "the end of the run";

/// A `diverged` panic (R1202): operation `index` of task `task` replayed as `got` where the
/// trace holds `expected`.
pub fn diverged(index: impl core::fmt::Display, task: &str, expected: &str, got: &str) -> String {
    format!("operation {index} of task `{task}`: expected {expected}, got {got}")
}

/// `floor division of a by zero` or `a modulo zero`: a `div_zero` panic of `op`.
pub fn div_zero(op: Arith, a: impl Display) -> String {
    match op {
        Arith::Mod => format!("{a} modulo zero"),
        _ => format!("floor division of {a} by zero"),
    }
}

fn int(fields: &[(&str, PanicOperand)], name: &str) -> Option<i128> {
    fields.iter().find_map(|(n, v)| match v {
        PanicOperand::Int(i) if *n == name => Some(*i),
        _ => None,
    })
}

fn ty<'a>(fields: &'a [(&str, PanicOperand)]) -> Option<&'a str> {
    fields.iter().find_map(|(n, v)| match v {
        PanicOperand::Type(t) if *n == "type" => Some(t.as_str()),
        _ => None,
    })
}

/// The kind and message of a panic raised at site `key` with operand `fields` (R796).
///
/// # Panics
/// When `key` names no kind or site: a compiler bug.
pub fn describe(key: &str, fields: &[(&str, PanicOperand)]) -> (&'static str, String) {
    let kind = raised_kind(key);
    let built = match kind {
        // An index, or an exact slice's `start` and `stop` (R499).
        "bounds" if key == kind => match int(fields, "index") {
            Some(i) => int(fields, "length").map(|n| index(i, n)),
            None => (|| {
                Some(slice(
                    int(fields, "start")?,
                    int(fields, "stop")?,
                    int(fields, "length")?,
                ))
            })(),
        },
        "overflow" => Arith::of_key(key).and_then(|op| {
            let (a, b, t) = (int(fields, "left")?, int(fields, "right")?, ty(fields)?);
            Some(overflow(op, a, b, t))
        }),
        "div_zero" => {
            Arith::of_key(key).and_then(|op| Some(div_zero(op, int(fields, "dividend")?)))
        }
        _ => None,
    };
    let text = || match SITES.iter().find(|s| s.key == key) {
        Some(s) => s.text,
        None => generic(kind),
    };
    (kind, built.unwrap_or_else(|| text().to_owned()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::panic_kind::{KINDS, is_kind};

    #[test]
    fn every_kind_has_a_generic_text() {
        for k in KINDS.iter().chain(OUTSIDE) {
            assert!(!generic(k).is_empty(), "{k}");
        }
    }

    #[test]
    fn every_site_is_a_kind_of_the_list() {
        for s in SITES {
            assert!(is_kind(s.kind), "{} raises `{}`", s.key, s.kind);
            assert_eq!(
                s.key.split_once('.').map(|p| p.0),
                Some(s.kind),
                "{}",
                s.key
            );
            assert_eq!(kind_of(s.key), Some(s.kind));
        }
        let mut keys: Vec<_> = SITES.iter().map(|s| s.key).collect();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), SITES.len(), "a site key twice");
    }

    #[test]
    fn assert_names_the_line_and_both_sides() {
        assert_eq!(assert_shown(9, None, true), "line 9");
        let text = Side::Text {
            ty: "Str",
            text: "a",
        };
        let sides = [text, Side::Type("List[i64]")];
        assert_eq!(
            assert_shown(8, Some(sides), true),
            "line 8: left is 'a', right is List[i64]"
        );
        assert_eq!(
            assert_shown(8, Some(sides), false),
            "line 8: left is Str, right is List[i64]"
        );
        let nums = [Side::Value("0.5"), Side::Value("1.0")];
        for excerpts in [false, true] {
            assert_eq!(
                assert_shown(3, Some(nums), excerpts),
                "line 3: left is 0.5, right is 1.0"
            );
        }
    }

    #[test]
    fn sides_are_classed_by_their_static_type() {
        assert_eq!(side_kind("i64"), SideKind::Value);
        assert_eq!(side_kind("bool"), SideKind::Value);
        assert_eq!(side_kind("Quantity[f64, m]"), SideKind::Value);
        for ty in ["u8", "i128", "u128", "i24", "u7", "i1", "bigint", "Addr"] {
            assert_eq!(side_kind(ty), SideKind::Value, "{ty}");
        }
        for ty in [
            "i0",
            "i129",
            "u08",
            "int",
            "item",
            "T",
            "List[bigint]",
            "Ptr[Addr]",
        ] {
            assert_eq!(side_kind(ty), SideKind::Type, "{ty}");
        }
        assert_eq!(side_kind("Str"), SideKind::Text(0));
        assert_eq!(side_kind("char"), SideKind::Text(1));
        for ty in [
            "Secret[Str]",
            "Untrusted[Str]",
            "List[Str]",
            "Bytes",
            "Color",
            "Unit",
        ] {
            assert_eq!(side_kind(ty), SideKind::Type, "{ty}");
        }
        for kind in [SideKind::Value, SideKind::Type, SideKind::Text(2)] {
            let s = Side::new(kind, "StrView", "x");
            assert_eq!(
                Side::decode(
                    Side::code(kind),
                    if kind == SideKind::Type {
                        "StrView"
                    } else {
                        "x"
                    }
                ),
                s
            );
        }
    }

    #[test]
    fn a_long_text_side_is_cut_at_the_bound() {
        let short = "a".repeat(EXCERPT_CHARS);
        assert_eq!(excerpt(&short), format!("'{short}'"));
        let long = "b".repeat(300);
        assert_eq!(
            excerpt(&long),
            format!("'{}'... (300 chars)", "b".repeat(EXCERPT_CHARS))
        );
        // An escape is never split: the cut falls before it.
        let text = format!("{}\u{1b}", "c".repeat(EXCERPT_CHARS - 2));
        assert_eq!(
            excerpt(&text),
            format!(
                "'{}'... ({} chars)",
                "c".repeat(EXCERPT_CHARS - 2),
                EXCERPT_CHARS - 1
            )
        );
        assert_eq!(excerpt("\u{e9}t\u{e9}"), "'\u{e9}t\u{e9}'");
    }

    #[test]
    fn a_text_side_escapes_controls_and_quotes() {
        assert_eq!(excerpt("al\"ice"), "'al\"ice'");
        assert_eq!(excerpt("it's"), "\"it's\"");
        assert_eq!(excerpt("'\""), "'\\'\"'");
        assert_eq!(
            excerpt("a\tb\nc\r\\\u{1b}[31m\u{7f}\u{85}"),
            "'a\\tb\\nc\\r\\\\\\u{1b}[31m\\u{7f}\\u{85}'"
        );
        assert_eq!(
            excerpt("x\u{2028}y\u{202e}z\u{2066}"),
            "'x\\u{2028}y\\u{202e}z\\u{2066}'"
        );
    }

    #[test]
    fn stage_zero_never_shows_an_excerpt() {
        let side = Side::Text {
            ty: "Str",
            text: "s",
        };
        assert_eq!(
            outside_local_debug(|| assert(1, Some([side, side]))),
            "line 1: left is Str, right is Str"
        );
    }

    #[test]
    fn a_local_debug_run_ends_with_its_guard() {
        let side = Side::Text {
            ty: "Str",
            text: "s",
        };
        let before = local_debug();
        {
            let _run = LocalDebugRun::start();
            assert_eq!(
                assert(1, Some([side, side])),
                "line 1: left is 's', right is 's'"
            );
        }
        assert_eq!(local_debug(), before);
        let unwound = std::panic::catch_unwind(|| {
            let _run = LocalDebugRun::start();
            panic!("a failed run");
        });
        assert!(unwound.is_err());
        assert_eq!(local_debug(), before);
    }

    #[test]
    fn overlapping_runs_keep_their_own_modes() {
        // Run `a` starts, then run `b`; a request `c` that is no local debug run reads its mode
        // while both are open; `a` ends while `b` is still open, and `b` reads its mode after
        // that (#4091). Each thread records what it read, so a wrong mode fails the asserts
        // below and never leaves a thread stuck at the barrier.
        let side = Side::Text {
            ty: "Str",
            text: "s",
        };
        let shown = || assert(1, Some([side, side]));
        let step = std::sync::Barrier::new(3);
        let (b, c) = std::thread::scope(|s| {
            s.spawn(|| {
                let run = LocalDebugRun::start();
                step.wait();
                step.wait();
                step.wait();
                drop(run);
                step.wait();
            });
            let b = s.spawn(|| {
                step.wait();
                let _run = LocalDebugRun::start();
                step.wait();
                step.wait();
                step.wait();
                shown()
            });
            let c = s.spawn(|| {
                step.wait();
                step.wait();
                let c = shown();
                step.wait();
                step.wait();
                c
            });
            (b.join().unwrap(), c.join().unwrap())
        });
        assert_eq!(
            [b.as_str(), c.as_str()],
            [
                "line 1: left is 's', right is 's'",
                "line 1: left is Str, right is Str"
            ],
            "run b after run a ended, and a request while both ran"
        );
    }

    #[test]
    fn outside_kinds_are_not_in_the_list() {
        for k in OUTSIDE {
            assert!(!is_kind(k), "{k}");
        }
    }

    #[test]
    fn operand_sites_render_their_fields() {
        let f = [
            ("index", PanicOperand::Int(9)),
            ("length", PanicOperand::Int(2)),
        ];
        assert_eq!(
            describe("bounds", &f),
            ("bounds", "index 9 is out of range for length 2".to_owned())
        );
        assert_eq!(
            describe("bounds", &[]),
            ("bounds", "index out of range".to_owned())
        );
        let f = [
            ("type", PanicOperand::Type("i64".into())),
            ("left", PanicOperand::Int(i128::from(i64::MAX))),
            ("right", PanicOperand::Int(1)),
        ];
        assert_eq!(
            describe(Arith::Add.key(false), &f).1,
            "9223372036854775807 + 1 overflows i64"
        );
        let f = [
            ("dividend", PanicOperand::Int(1)),
            ("divisor", PanicOperand::Int(0)),
        ];
        assert_eq!(
            describe(Arith::FloorDiv.key(true), &f).1,
            "floor division of 1 by zero"
        );
        assert_eq!(describe(Arith::Mod.key(true), &f).1, "1 modulo zero");
        assert_eq!(
            describe("bounds.pop_list", &[]),
            ("bounds", "pop from an empty list".to_owned())
        );
    }

    #[test]
    fn a_failed_float_to_int_conversion_is_overflow() {
        let (kind, text) = describe(crate::num::FLOAT_TO_INT, &[]);
        assert_eq!(kind, "overflow");
        assert!(text.contains("NaN"), "{text}");
        assert_eq!(crate::num::trunc_i64(f64::NAN), None);
        assert_eq!(crate::num::round_i64(2f64.powi(63)), None);
        assert_eq!(crate::num::trunc_i64(-(2f64.powi(63))), Some(i64::MIN));
    }

    #[test]
    fn conversion_texts_show_their_input_as_a_str_side() {
        assert_eq!(
            int_literal_shown("4x", false),
            "invalid literal for int(): Str"
        );
        assert_eq!(
            int_literal_shown("4x\t", true),
            "invalid literal for int(): '4x\\t'"
        );
        assert_eq!(
            float_literal_shown("z\t", false),
            "could not convert string to float: Str"
        );
        assert_eq!(
            float_literal_shown("a\"b\u{202e}", true),
            "could not convert string to float: 'a\"b\\u{202e}'"
        );
        let long = "9".repeat(100);
        assert_eq!(
            float_literal_shown(&long, true),
            format!(
                "could not convert string to float: '{}'... (100 chars)",
                "9".repeat(EXCERPT_CHARS)
            )
        );
        assert_eq!(
            outside_local_debug(|| int_literal("secret")),
            "invalid literal for int(): Str"
        );
    }

    #[test]
    fn a_missing_key_shows_as_an_assert_side() {
        let text = Side::Text {
            ty: "Str",
            text: "al\u{202e}ice",
        };
        assert_eq!(
            missing_key_shown(text, false, true),
            "key 'al\\u{202e}ice' is not in the dict"
        );
        assert_eq!(
            missing_key_shown(text, true, false),
            "key Str is not in the sorted dict"
        );
        for excerpts in [false, true] {
            assert_eq!(
                missing_key_shown(Side::Value("7"), false, excerpts),
                "key 7 is not in the dict"
            );
            assert_eq!(
                missing_key_shown(Side::Type("Tuple(i64, Str)"), true, excerpts),
                "key Tuple(i64, Str) is not in the sorted dict"
            );
        }
    }

    #[test]
    fn value_texts_quote_what_they_name() {
        assert_eq!(no_group("b"), "the pattern has no group named `b`");
        assert_eq!(
            diverged(0, "", "m.c(1)", "m.c(2)"),
            "operation 0 of task ``: expected m.c(1), got m.c(2)"
        );
    }

    #[test]
    #[should_panic(expected = "no panic kind")]
    fn an_unknown_key_fails_loud() {
        describe("match", &[]);
    }
}
