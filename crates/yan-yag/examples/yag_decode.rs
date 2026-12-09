//! The Yan Agent decoder as a line server, for samplers outside Rust (bench/r567/constrain.py).
//! One JSON request per line on stdin, one reply per line on stdout:
//! Bytes travel as hex: a byte-level tokenizer's entries and samples may end inside a character.
//!   {"op":"vocab","bytes":[hex..]} the tokenizer's entries, indexed by token id
//!   {"op":"start","strict":bool}   a new fenced reply
//!   {"op":"feed","bytes":hex}      -> {"taken":bytes,"done":bool}; the longest viable part is kept
//!   {"op":"viable","bytes":hex}    -> {"viable":bool}
//!   {"op":"mask"}                  -> {"allowed":[ids],"done":bool}
//!   {"op":"chars"}                 -> {"chars":"..","done":bool}; viable printable ASCII and newline

use serde_json::{Value, json};
use std::io::{BufRead, Write};
use yan_yag::decode::{Decoder, Fenced, Vocab};

fn main() {
    let (strict, loose) = (Decoder::new(true), Decoder::new(false));
    let ascii = Vocab::of_text((' '..='~').chain(['\n']).map(String::from).collect())
        .expect("ASCII vocabulary");
    let mut vocab = Vocab::new(Vec::new()).expect("empty vocabulary");
    let mut reply = Fenced::new(strict.start());
    let mut out = std::io::stdout().lock();
    for line in std::io::stdin().lock().lines() {
        let req: Value = serde_json::from_str(&line.expect("stdin")).expect("a JSON request");
        let ids =
            |mask: Vec<bool>| -> Vec<usize> { (0..mask.len()).filter(|i| mask[*i]).collect() };
        let mut res = match req["op"].as_str() {
            Some("vocab") => {
                let entries = req["bytes"].as_array().expect("bytes");
                match Vocab::new(entries.iter().map(hex).collect()) {
                    Ok(next) => {
                        vocab = next;
                        json!({"size": vocab.entries().len()})
                    }
                    Err(e) => json!({"error": e.to_string()}),
                }
            }
            Some("start") => {
                let d = if req["strict"] == false {
                    &loose
                } else {
                    &strict
                };
                reply = Fenced::new(d.start());
                json!({})
            }
            Some("feed") => {
                let taken = reply.feed(&hex(&req["bytes"]));
                json!({"taken": taken, "done": reply.done()})
            }
            Some("viable") => json!({"viable": reply.viable(&hex(&req["bytes"]))}),
            Some("mask") => json!({"allowed": ids(reply.mask(&vocab)), "done": reply.done()}),
            Some("chars") => {
                let chars: String = ids(reply.mask(&ascii))
                    .iter()
                    .map(|i| std::str::from_utf8(&ascii.entries()[*i]).expect("ASCII"))
                    .collect();
                json!({"chars": chars, "done": reply.done()})
            }
            _ => json!({"error": "unknown op"}),
        };
        if let Some(limit) = reply.limit() {
            res["error"] = json!(format!("decoder resource limit: {limit:?}"));
        }
        writeln!(out, "{res}").expect("stdout");
        out.flush().expect("stdout");
    }
}

fn hex(v: &Value) -> Vec<u8> {
    let s = v.as_str().expect("hex bytes");
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).expect("hex bytes"))
        .collect()
}
