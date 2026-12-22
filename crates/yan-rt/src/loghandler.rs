//! `log` handlers for native code: logfmt events and spans as child handlers (RFC 0019 D8 to
//! D10). Handler 0 is the default: info and above on stderr, with a timestamp.

use crate::abi::{List, yan_rt_print};
use crate::record_text::{log_value, push_log_field};
use crate::time::{NS, show_instant};
use std::cell::RefCell;
use std::io::Write as _;

const STDERR: i64 = 0;
const STDOUT: i64 = 1;
const DISCARD: i64 = 2;

#[derive(Clone)]
struct Handler {
    sink: i64,
    min: i64,
    span: String,
    fields: Vec<(String, String)>,
    /// The handler a span was made from (RFC 0176 D3).
    parent: Option<u64>,
}

thread_local! {
    static HANDLERS: RefCell<Vec<Handler>> = RefCell::new(vec![Handler {
        sink: STDERR,
        min: 1,
        span: String::new(),
        fields: Vec::new(),
        parent: None,
    }]);
}

/// The `(key, value)` pairs of a `list[tuple[str, str]]` block.
///
/// # Safety
/// `l` is such a list.
pub(crate) unsafe fn pairs(l: *const List) -> Vec<(String, String)> {
    // SAFETY: the caller's contract; each element is two `Str` blocks.
    unsafe { &*l }
        .data
        .chunks(2)
        .map(|e| unsafe {
            (
                (*(e[0] as *const String)).clone(),
                (*(e[1] as *const String)).clone(),
            )
        })
        .collect()
}

fn push_pairs(fields: &[(String, String)], line: &mut String) {
    for (k, v) in fields {
        push_log_field(line, k, v);
    }
}

/// A handler writing to `sink` (stderr 0, stdout 1, discard 2) from level `min` up.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_log_new(sink: i64, min: i64) -> u64 {
    HANDLERS.with(|h| {
        let mut h = h.borrow_mut();
        h.push(Handler {
            sink,
            min,
            span: String::new(),
            fields: Vec::new(),
            parent: None,
        });
        h.len() as u64 - 1
    })
}

/// A child of `h` named `name` with more `fields`.
pub fn span(h: u64, name: String, fields: Vec<(String, String)>) -> u64 {
    HANDLERS.with(|hs| {
        let mut hs = hs.borrow_mut();
        let mut child = hs[h as usize].clone();
        child.span = if child.span.is_empty() {
            name
        } else {
            format!("{}/{name}", child.span)
        };
        child.fields.extend(fields);
        child.parent = Some(h);
        hs.push(child);
        hs.len() as u64 - 1
    })
}

/// # Safety
/// `name` is a `Str` block and `fields` a `list[tuple[str, str]]` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_log_span(h: u64, name: *const String, fields: *const List) -> u64 {
    // SAFETY: the caller's contract.
    let (name, fields) = unsafe { ((*name).clone(), pairs(fields)) };
    span(h, name, fields)
}

/// The handler span `h` was made from, if it was.
pub fn parent(h: u64) -> Option<u64> {
    HANDLERS.with(|hs| hs.borrow().get(h as usize)?.parent)
}

/// The line an event of level `rank` writes to standard output through handler `h`, or `None`
/// when `h` writes it elsewhere or not at all: a run that captures its standard output (a test
/// under `yan test --ub`) keeps the line with what it printed, as the interpreter does.
pub fn stdout_line(h: u64, rank: i64, msg: &str, fields: &[(String, String)]) -> Option<String> {
    let handler = HANDLERS.with(|hs| hs.borrow()[h as usize].clone());
    (handler.sink == STDOUT && rank >= handler.min).then(|| event_line(&handler, rank, msg, fields))
}

/// An event of level `rank` (debug 0 to error 3).
pub fn event(h: u64, rank: i64, msg: &str, fields: &[(String, String)]) {
    let handler = HANDLERS.with(|hs| hs.borrow()[h as usize].clone());
    if handler.sink == DISCARD || rank < handler.min {
        return;
    }
    let line = event_line(&handler, rank, msg, fields);
    if handler.sink == STDOUT {
        // SAFETY: a line of UTF-8.
        unsafe { yan_rt_print(line.as_ptr(), line.len()) };
    } else {
        let _ = writeln!(std::io::stderr(), "{line}");
    }
}

fn event_line(handler: &Handler, rank: i64, msg: &str, fields: &[(String, String)]) -> String {
    let mut line = String::new();
    if handler.sink == STDERR {
        let now = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos() as i128);
        let secs = show_instant(now - now % NS);
        line = format!("ts={}.{:06}Z ", secs.trim_end_matches('Z'), now % NS / 1000);
    }
    line += &format!(
        "level={} msg={}",
        ["debug", "info", "warn", "error"][rank.clamp(0, 3) as usize],
        log_value(msg)
    );
    if !handler.span.is_empty() {
        line += &format!(" span={}", log_value(&handler.span));
    }
    push_pairs(&handler.fields, &mut line);
    push_pairs(fields, &mut line);
    line
}

/// # Safety
/// `msg` is a `Str` block and `fields` a `list[tuple[str, str]]` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_log_event(
    h: u64,
    rank: i64,
    msg: *const String,
    fields: *const List,
) {
    // SAFETY: the caller's contract.
    let (msg, fields) = unsafe { (&*msg, pairs(fields)) };
    event(h, rank, msg, &fields);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_span_and_event_keys_as_single_tokens() {
        let root = yan_rt_log_new(STDOUT, 0);
        let child = span(
            root,
            "parent".into(),
            vec![("span\r\nkey".into(), "1".into())],
        );
        let child = span(child, "child".into(), vec![("trace.id".into(), "2".into())]);
        let handler = HANDLERS.with(|hs| hs.borrow()[child as usize].clone());
        let line = event_line(&handler, 1, "item", &[("key =\"\t".into(), "3".into())]);
        assert_eq!(
            line,
            "level=info msg=item span=parent/child span%0D%0Akey=1 trace.id=2 key%20%3D%22%09=3"
        );
    }
}
