//! View parameters of extern items and the counts bound to them (12.5, #2191 D1).

use super::*;

/// The Yan Core of an ffi module `src`, and its errors.
fn elab(src: &str) -> (y::Module, Vec<Diagnostic>) {
    let (ast, d) = yan_yn::parse("ffi/t.yn", src);
    assert!(d.is_empty(), "{d:?}");
    let (h, d) = yan_yn::lower("ffi/t.yn", src, &ast).expect("lowers");
    assert!(d.is_empty(), "{d:?}");
    let opts = Options {
        ffi: true,
        ..Options::default()
    };
    let (m, d) = elaborate("ffi/t.yn", src, &h, opts).expect("supported");
    let errors = d
        .into_iter()
        .filter(|d| d.severity == yan_diag::Severity::Error)
        .collect();
    (m, errors)
}

fn codes(src: &str) -> Vec<(String, String)> {
    elab(src)
        .1
        .into_iter()
        .map(|d| (d.code.to_string(), d.message))
        .collect()
}

const DECL: &str = "unsafe extern \"C\" lib llvm link \"LLVM\"\n\
    \x20 unsafe `LLVMFunctionType`(ret: Ptr[c_void], params: View[Ptr[c_void]], count: c_uint = len(params), vararg: i32) -> Ptr[c_void]\n\
    \x20 unsafe copy_bytes(dst: MutView[u8], src: View[u8], n: c_size = len(dst, src))\n\
    \x20 unsafe out(p: MutView[Ptr[c_char]]) -> i32\n\n";

/// The count is a parameter of the Yan Core declaration, bound to its views, and a call passes
/// every other argument.
#[test]
fn a_bound_count_is_declared_once_and_never_passed() {
    let src = format!(
        "{DECL}main() uses llvm =\n  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    let ps = [ptr.without_provenance[c_void](0)]\n    \
         let t = `LLVMFunctionType`(ps[0], ps, 0)\n    \
         let u = `LLVMFunctionType`(t, ps, 1)\n    \
         var d: List[u8] = [0]\n    let e: List[u8] = [1]\n    copy_bytes(&d, e)\n    var o = [ptr.without_provenance[c_char](0)]\n    \
         let r = out(&o)\n"
    );
    let (m, d) = elab(&src);
    assert!(d.is_empty(), "{d:?}");
    let text = yan_core::print(&m);
    assert!(
        text.contains("count: u32 = len(params), vararg: i32"),
        "{text}"
    );
    assert!(text.contains("n: u64 = len(dst, src)"), "{text}");
    assert!(text.contains("p: MutView[Ptr[i8]]"), "{text}");
    // The printed declaration reads back as the same module (Yan Core text round trip).
    let (again, d) = yan_core::parse("t.yir", &text);
    assert!(d.is_empty(), "{d:?}");
    assert_eq!(yan_core::print(&again.expect("parses")), text);
}

/// Every misuse of a count binding is the one code `E922` (numbered with its row later).
#[test]
fn misused_count_bindings_are_e9xx() {
    let one = |decl: &str, body: &str, want: &str| {
        let src =
            format!("unsafe extern \"C\" lib c link \"c\"\n  {decl}\n\nmain() uses c =\n{body}");
        let d = codes(&src);
        assert_eq!(d.len(), 1, "{decl}: {d:?}");
        assert_eq!(d[0].0, "E922", "{decl}: {d:?}");
        assert!(d[0].1.contains(want), "{decl}: {d:?}");
    };
    let quiet = "  ()\n";
    // A default that is not `len(...)`.
    one(
        "unsafe f(s: View[u8], n: c_size = 4) -> c_size",
        quiet,
        "only default",
    );
    one(
        "unsafe f(s: View[u8], n: c_size = len()) -> c_size",
        quiet,
        "only default",
    );
    one(
        "unsafe f(s: View[u8], n: c_size = len(s + 1)) -> c_size",
        quiet,
        "only default",
    );
    // `len` of something that is not a view parameter of the item.
    one(
        "unsafe f(s: Ptr[u8], n: c_size = len(s)) -> c_size",
        quiet,
        "`s` is not one",
    );
    one(
        "unsafe f(s: View[u8], n: c_size = len(t)) -> c_size",
        quiet,
        "`t` is not one",
    );
    // A count of a type that is not a C integer.
    one(
        "unsafe f(s: View[u8], n: c_double = len(s)) -> c_size",
        quiet,
        "C integer type",
    );
    // A view bound by two counts, or named twice by one.
    one(
        "unsafe f(s: View[u8], n: c_size = len(s), m: c_int = len(s)) -> c_size",
        quiet,
        "bound to two counts, `n` and `m`",
    );
    one(
        "unsafe f(s: View[u8], n: c_size = len(s, s)) -> c_size",
        quiet,
        "bound to two counts",
    );
    // A call that writes the count, by name or by position.
    let decl = "unsafe f(s: View[u8], n: c_size = len(s)) -> c_size";
    one(
        decl,
        "  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    let k = f([1], n: 1)\n",
        "`n` is the length of `s`",
    );
    one(
        decl,
        "  unsafe  -- safety: the arguments are live for the call (6.8: targets live)\n    let k = f([1], 1)\n",
        "`n` is the length of `s`",
    );
}

/// A view of a non-C element is still E904, whether or not a count is bound to it.
#[test]
fn a_bound_view_still_needs_a_c_element() {
    let d = codes(
        "unsafe extern \"C\" lib c link \"c\"\n  unsafe f(s: View[str], n: c_size = len(s)) -> c_size\n\nmain() = ()\n",
    );
    assert_eq!(
        d.iter().map(|(c, _)| c.as_str()).collect::<Vec<_>>(),
        ["E904"]
    );
}

/// In an ffi module, a module's own `class CStr` hides the built-in `CStr` (R1274), which the
/// module names through its std module, `ffi.CStr`, and Yan Core spells `std.ffi.CStr` there
/// (RFC 0234 D2).
#[test]
fn an_own_cstr_hides_the_ffi_type_which_its_std_module_names() {
    let src = "class CStr:\n    n: int\n\ndef f(s: ffi.CStr) -> int:\n    return 1\n\n\
               def g(c: CStr) -> int:\n    return c.n\n";
    let (m, d) = yan_yag::parse("ffi/t.yag", src, false);
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let opts = Options {
        ffi: true,
        ..Options::default()
    };
    let (y, d) = elaborate("ffi/t.yag", src, &m.expect("parses"), opts).expect("supported");
    assert!(
        d.iter().all(|d| d.severity != yan_diag::Severity::Error),
        "{d:?}"
    );
    let text = yan_core::print(&y);
    assert!(text.contains("fn f(let s: std.ffi.CStr) -> i64"), "{text}");
    assert!(text.contains("fn g(let c: CStr) -> i64"), "{text}");
}
