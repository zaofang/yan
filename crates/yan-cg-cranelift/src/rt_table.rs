//! The table of runtime functions that the LLVM generator, written in Yan, holds as data (RFC
//! 0242): `selfhost/llvm/src/rt.yn` says what `rt_fn` says, and which of its words are addresses.

use std::path::Path;

use cranelift_codegen::ir::types;
use yan_mir::RtFn;

use crate::{compile_time_operands, rt_fn};

/// Every source file of yan-rt, one after another.
fn runtime_source(dir: &Path, out: &mut String) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .expect("yan-rt lies beside this crate")
        .map(|e| e.expect("readable").path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            runtime_source(&p, out);
        } else {
            out.push_str(&std::fs::read_to_string(&p).expect("readable"));
        }
    }
}

/// The parameters and the result of `symbol`, as its declaration in `src` writes them. A symbol
/// that a macro declares has the types of the macro's `$name`.
fn declared<'a>(src: &'a str, symbol: &str) -> (Vec<&'a str>, &'a str) {
    let at = src.find(&format!("fn {symbol}(")).unwrap_or_else(|| {
        let call = src.find(&format!("!({symbol},")).expect("declared");
        let name = src[..call].rsplit(|c: char| !c.is_alphanumeric() && c != '_');
        let name = name.into_iter().next().expect("a macro has a name");
        let rules = src.find(&format!("macro_rules! {name}")).expect("a macro");
        rules + src[rules..].find("fn $name(").expect("declares it")
    });
    let open = at + src[at..].find('(').expect("has parameters");
    let mut depth = 0;
    let close = src[open..]
        .find(|c| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth == 0
        })
        .expect("ends");
    let params = src[open + 1..open + close]
        .split(',')
        .filter_map(|p| p.split_once(':').map(|(_, t)| t.trim()))
        .collect();
    let rest = &src[open + close + 1..];
    let result = &rest[..rest.find('{').expect("has a body")];
    (params, result.trim().trim_start_matches("->").trim())
}

/// `p` an address, `i` another word, `f` a float, `b` a byte. An operand that no call passes is `c`.
fn letter(t: types::Type, written: &str) -> char {
    match t {
        types::F64 => 'f',
        types::I8 => 'b',
        _ if written.starts_with('*') => 'p',
        _ => 'i',
    }
}

#[test]
fn the_llvm_generator_holds_the_table_of_runtime_functions() {
    let mut src = String::new();
    let rt = concat!(env!("CARGO_MANIFEST_DIR"), "/../yan-rt/src");
    runtime_source(Path::new(rt), &mut src);
    let row = |&(name, f): &(&str, RtFn)| {
        let (symbol, _, params, ret) = rt_fn(f);
        let (written, result) = declared(&src, symbol);
        assert_eq!(params.len(), written.len(), "{symbol}");
        let takes: String = (params.iter().zip(written))
            .map(|(t, w)| letter(*t, w))
            .chain(std::iter::repeat_n('c', compile_time_operands(f)))
            .collect();
        let gives = ret.map(|t| letter(t, result).to_string());
        let symbol = symbol.strip_prefix("yan_rt_").expect("one prefix");
        format!("{name}/{symbol}/{takes}/{}", gives.unwrap_or_default())
    };
    let rows: Vec<String> = RtFn::MNEMONICS.iter().map(row).collect();
    let table = format!("\"{}\"", rows.join(" "));
    let text = include_str!("../../../selfhost/llvm/src/rt.yn");
    assert!(text.contains(&table), "the table is now {table}");
}
