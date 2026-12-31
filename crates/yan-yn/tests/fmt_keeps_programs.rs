//! `yan fmt` prints what reads back as the same program (15.4), for a line it wraps and for a name
//! in backticks (#4736).

fn formatted(src: &str) -> String {
    let (text, d) = yan_yn::format("t.yn", src);
    assert!(d.is_empty(), "{src}\n{d:?}");
    let text = text.expect("formats");
    let (again, d) = yan_yn::format("t.yn", &text);
    assert!(d.is_empty(), "{text}\n{d:?}");
    assert_eq!(again.as_deref(), Some(text.as_str()));
    text
}

#[test]
fn a_wrapped_line_keeps_the_text_in_its_interpolations() {
    let long = "a".repeat(80);
    let src = format!("f(xs: List[str]) -> str = g(\"{long}\", \"\\(\", \".join(xs)) b\")\n");
    let text = formatted(&src);
    assert!(
        text.contains("\n    \"\\(\", \".join(xs)) b\",\n"),
        "{text}"
    );
}

#[test]
fn a_foreign_name_stays_in_backticks() {
    for src in [
        "unsafe extern \"C\" lib llvm link \"LLVM\"\n  \
         safe `LLVMCreate`() -> Owned[c_void, `Dispose`]\n  \
         unsafe `Dispose`(c: Ptr[c_void])\n",
        "f(p: Ptr[c_void]) =\n  unsafe  -- safety: p is live (6.8: targets live)\n    \
         `Dispose`(p)\n    m.`Dispose`(p)\n",
    ] {
        assert_eq!(formatted(src), src);
    }
}
