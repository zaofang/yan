//! What the machine code of the runtime leaves open: what a call through a pointer reaches, and
//! what a program enters once. Each line is a claim about `yan-rt` or about Rust's own libraries.
//! A call through a pointer that no line covers makes the depth unknown.

use yan_mir::RtFn;

/// What a call through a pointer in one of the runtime's functions reaches.
#[derive(Clone, Copy)]
pub enum Reached {
    /// The function that `abort` of the manifest names (R1645).
    Abort,
    /// The handlers of `alloc` that the program binds.
    Alloc,
    /// The functions that the program hands over in such calls, which the runtime keeps.
    Given(fn(RtFn) -> bool),
    /// The functions of the runtime with such a name.
    Named(fn(&str) -> bool),
}

const FUSED: &str = "::arch::x86::fma::fma";

/// What the function called `name` reaches through a pointer.
pub fn through(name: &str) -> Option<Reached> {
    Some(match name {
        "yan_rt::abort::first" => Reached::Abort,
        _ if name.starts_with("yan_rt::bound::") || name.starts_with("<yan_rt::bound::Bound>") => {
            Reached::Alloc
        }
        "yan_rt_free_env" | "yan_rt_closure_copy" => {
            Reached::Given(|f| matches!(f, RtFn::ClosureAlloc))
        }
        "yan_rt_arena_free" => Reached::Given(|f| matches!(f, RtFn::ArenaAlloc)),
        _ if ["yan_rt::actor::", "yan_rt_actor_", "yan_rt_sup_"]
            .iter()
            .any(|p| name.starts_with(p)) =>
        {
            Reached::Given(|f| matches!(f, RtFn::ActorSpawn | RtFn::ActorSend | RtFn::ActorPut))
        }
        // The processor chooses one at the first call.
        "fma" | "libm::math::fma::fma" => Reached::Named(|n| n.contains(FUSED)),
        _ if name.ends_with("::fma::initializer") && name.contains(FUSED) => {
            Reached::Named(|n| n.contains(FUSED) && !n.ends_with("::initializer"))
        }
        // How a heap of the program compares two elements.
        _ if name.contains("yan_rt::pq::Heap<&dyn ") => {
            Reached::Named(|n| n.starts_with("yan_rt::pq::") && n.contains("::{closure"))
        }
        // How a table hashes an entry that it moves.
        "<hashbrown::raw::RawTableInner>::rehash_in_place" => Reached::Named(|n| {
            n.starts_with("<hashbrown::raw::RawTable<")
                && n.contains("::reserve_rehash::<")
                && n.ends_with(">::{closure#0}")
        }),
        // Every text of the runtime goes into a string, and none is laid out over lines (`{:#?}`).
        "core::fmt::write" => Reached::Named(is_string),
        _ if writes_values(name) || name.starts_with("<core::fmt::Formatter>::") => {
            Reached::Named(is_string)
        }
        _ if formats(name) => Reached::Named(is_string),
        _ => return None,
    })
}

fn is_string(name: &str) -> bool {
    let write = name.strip_prefix("<alloc::string::String as core::fmt::Write>::write_");
    matches!(write, Some("str" | "char"))
}

/// What a program enters once, by a flag of the runtime or by what it calls there. A second entry
/// runs nothing.
pub const ONCE: [&str; 5] = [
    "yan_rt::abort::first",
    "yan_rt::bound::report",
    // While one runs, memory comes from the board and no table is asked.
    "<yan_rt::bound::Owners>::made",
    "<yan_rt::bound::Owners>::gone",
    // It cuts the text that it shows, at a place where a character starts.
    "core::str::slice_error_fail_rt",
];

/// How often `name` can be on the stack at once, where it calls itself for a part of a list: the
/// board has room for no list of more than 2^28 elements.
pub fn halves(name: &str) -> Option<usize> {
    let most = match name {
        // At most half of the list goes to each call.
        _ if name.starts_with("yan_rt::num::tree::<") => 29,
        // A count of twice the logarithm of the length goes down with each call of a quicksort,
        // and at its end another sort runs, which starts none.
        _ if name.contains("core::slice::sort::") && name.contains("::quicksort::quicksort") => 57,
        _ if name.contains("core::slice::sort::stable::drift::sort") => 2,
        // Each takes half of the digits, and there are no more than 2^25. What a division of few
        // digits starts is a long one.
        _ if name.starts_with("num_bigint::biguint::division::") => 32,
        _ if name.starts_with("num_bigint::biguint::convert::to_radix_digits_le") => 32,
        // Each makes the product of the two lengths half as long, down to 32 digits.
        "num_bigint::biguint::multiplication::mac3" => 64,
        // Each layer of `jiff` that hands an error on adds its own words in front, and it has fewer.
        _ if name.contains("<jiff::error::ErrorInner>>::drop_slow") => 16,
        // Each takes half of the bytes, down to a few chunks of 1,024.
        _ if name.starts_with("blake3::compress_subtree_wide::<") => 20,
        // It takes an eighth of the list each time.
        _ if name.contains("core::slice::sort::shared::pivot::median3_rec") => 10,
        _ => return None,
    };
    Some(most)
}

/// The letters of the types that `name` writes as a part of a key, if that is all it does.
pub fn of_parts(name: &str) -> Option<&'static [char]> {
    match name {
        "yan_rt::map::big_text" => Some(&['g']),
        "yan_rt::civil::key_iso" => Some(&['D', 'T', 'X']),
        _ => None,
    }
}

/// Whether `name` goes through the parts of a key of a dict, and calls itself for each.
pub fn of_keys(name: &str) -> bool {
    name.contains("yan_rt::map::Key") || name == "yan_rt::map::parse"
}

/// Whether `name` formats a value.
pub fn formats(name: &str) -> bool {
    name.ends_with(">::fmt") && name.contains(" as core::fmt::")
        || name.starts_with("core::fmt::num::") && name.ends_with("::fmt")
}

/// Whether the values of what `name` formats are those of whoever made it. Any other names them
/// in its own code.
pub fn carries(name: &str) -> bool {
    name.contains("core::fmt::Arguments") || name.contains("dyn ")
}

/// Whether `name` is what of `core::fmt` calls the functions that format the values of a text.
pub fn writes_values(name: &str) -> bool {
    name == "core::fmt::write" || name.starts_with("<core::fmt::builders::")
}

/// The handler of the runtime's own bugs, which writes no text that has values.
pub const PANICS: &str = "__rustc::rust_begin_unwind";
