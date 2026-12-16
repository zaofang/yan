//! std.log: logfmt events, spans as child handlers, and the three handlers (RFC 0019 D8 to D10).

use std::io::Write as _;

use yan_rt::record_text::{log_value, push_log_field};
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, unsupported};

const STDERR: i128 = 0;
const STDOUT: i128 = 1;
const DISCARD: i128 = 2;

fn rank(level: &Value) -> i128 {
    match level {
        Value::Data { name, .. } => match name.as_str() {
            "DebugLevel" => 0,
            "InfoLevel" => 1,
            "WarnLevel" => 2,
            _ => 3,
        },
        _ => 3,
    }
}

/// A log handler; a span keeps its parent as `inner` (RFC 0176 D3).
fn handler(sink: i128, min: i128, span: &str, fields: Vec<Value>, inner: Option<Value>) -> Value {
    let mut fs = vec![
        ("sink".into(), Value::Int(sink)),
        ("min".into(), Value::Int(min)),
        ("span".into(), Value::Str(span.into())),
        ("fields".into(), Value::List(fields)),
    ];
    fs.extend(inner.map(|p| ("inner".into(), p)));
    crate::record::host("LogHandler", fs)
}

/// The handler a `log` capability value stands for: the default for its mode, or itself.
fn resolve(it: &Interp, h: &Value) -> (i128, i128, String, Vec<Value>) {
    match h {
        Value::Data { name, fields } if name == "LogHandler" => match &fields[..] {
            [
                (_, Value::Int(s)),
                (_, Value::Int(m)),
                (_, Value::Str(sp)),
                (_, Value::List(fs)),
                ..,
            ] => (*s, *m, sp.to_string(), fs.clone()),
            _ => unreachable!("a log handler"),
        },
        // `yan test` writes every event into the test's output; `yan run` writes info and
        // above to stderr.
        _ if it.test => (STDOUT, 0, String::new(), Vec::new()),
        _ => (STDERR, 1, String::new(), Vec::new()),
    }
}

fn pairs(fields: &[Value], line: &mut String) {
    for f in fields {
        if let Value::Tuple(kv) = f
            && let [Value::Str(k), Value::Str(v)] = &kv[..]
        {
            push_log_field(line, k, v);
        }
    }
}

fn event(it: &mut Interp, a: &[Value]) -> R<Value> {
    let [h, level, Value::Str(msg), Value::List(fields)] = a else {
        return bad_args(STD_LOG_EVENT);
    };
    let (sink, min, span, inherited) = resolve(it, h);
    let r = rank(level);
    if sink == DISCARD || r < min {
        return Ok(Value::Unit);
    }
    let line = event_line(sink == STDERR, r, msg, &span, &inherited, fields);
    let done = if sink == STDOUT {
        writeln!(it.out, "{line}")
    } else {
        writeln!(std::io::stderr(), "{line}")
    };
    match done {
        Ok(()) => Ok(Value::Unit),
        Err(e) => unsupported(format!("log output: {e}")),
    }
}

fn event_line(
    timestamp: bool,
    rank: i128,
    msg: &str,
    span: &str,
    inherited: &[Value],
    fields: &[Value],
) -> String {
    let name = ["debug", "info", "warn", "error"][rank as usize];
    let mut line = String::new();
    if timestamp {
        line = format!("ts={:.6} ", jiff::Timestamp::now());
    }
    line += &format!("level={name} msg={}", log_value(msg));
    if !span.is_empty() {
        line += &format!(" span={}", log_value(span));
    }
    pairs(inherited, &mut line);
    pairs(fields, &mut line);
    line
}

fn span(it: &mut Interp, a: &[Value]) -> R<Value> {
    let [h, Value::Str(name), Value::List(fields)] = a else {
        return bad_args(STD_LOG_SPAN);
    };
    let (sink, min, parent, mut inherited) = resolve(it, h);
    let path = if parent.is_empty() {
        name.to_string()
    } else {
        format!("{parent}/{name}")
    };
    inherited.extend(fields.iter().cloned());
    Ok(handler(sink, min, &path, inherited, Some(h.clone())))
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (STD_LOG_EVENT, Bind::Cap(|it, a| event(it, a))),
    (STD_LOG_SPAN, Bind::Cap(|it, a| span(it, a))),
    (
        STD_TEST_LOG_STDERR,
        Bind::Plain(|a| Ok(handler(STDERR, rank(&a[0]), "", Vec::new(), None))),
    ),
    (
        STD_TEST_LOG_STDOUT,
        Bind::Plain(|a| Ok(handler(STDOUT, rank(&a[0]), "", Vec::new(), None))),
    ),
    (
        STD_TEST_DISCARD_LOG,
        Bind::Plain(|_| Ok(handler(DISCARD, 0, "", Vec::new(), None))),
    ),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_direct_and_inherited_keys_as_single_tokens() {
        let field =
            |name: &str| Value::Tuple(vec![Value::Str(name.into()), Value::Str("v".into())]);
        assert_eq!(
            event_line(
                false,
                1,
                "item",
                "parent/child",
                &[field("request.id"), field("line\nname")],
                &[
                    field("attribute=name"),
                    field("attribute%3Dname"),
                    field("")
                ],
            ),
            "level=info msg=item span=parent/child request.id=v line%0Aname=v attribute%3Dname=v attribute%253Dname=v %=v"
        );
    }
}
