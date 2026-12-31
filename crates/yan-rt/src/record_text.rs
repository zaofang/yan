//! Text records shared by the interpreter, machine and native handlers.

#[allow(unused_imports)]
use crate::os::prelude::*;
use core::fmt::Write as _;

/// Writes a nonempty record token for a log key or metric name. Preserve ASCII letters,
/// digits, and `_.:-`; encode every other UTF-8 byte as `%HH` (uppercase). A lone `%`
/// represents the empty name, and a literal percent is encoded as `%25`.
fn push_name(out: &mut String, name: &str) {
    if name.is_empty() {
        out.push('%');
    }
    for b in name.bytes() {
        if b.is_ascii_alphanumeric() || b"_.:-".contains(&b) {
            out.push(char::from(b));
        } else {
            write!(out, "%{b:02X}").expect("writing to a String cannot fail");
        }
    }
}

/// Appends a log field after the existing fields.
pub fn push_log_field(line: &mut String, key: &str, value: &str) {
    line.push(' ');
    push_name(line, key);
    line.push('=');
    line.push_str(&log_value(value));
}

/// A logfmt value (R690).
pub fn log_value(v: &str) -> String {
    if !v.is_empty()
        && !v
            .chars()
            .any(|c| c == ' ' || c == '=' || c == '"' || c.is_control())
    {
        return v.to_owned();
    }
    let mut out = String::from("\"");
    for c in v.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            c => out.push(c),
        }
    }
    out + "\""
}

/// Renders one metric sample with a fixed kind and an already formatted numeric value.
pub fn metric_line(kind: &str, name: &str, value: &str) -> String {
    let mut line = format!("metric={kind} name=");
    push_name(&mut line, name);
    line += " value=";
    line += value;
    line
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_metric_names_as_single_tokens() {
        for (name, expected) in [
            ("work.rate:in-flight_total", "work.rate:in-flight_total"),
            ("name\r\n\t =", "name%0D%0A%09%20%3D"),
            ("µ\u{2028}", "%C2%B5%E2%80%A8"),
            ("", "%"),
            ("%", "%25"),
        ] {
            assert_eq!(
                metric_line("counter", name, "3"),
                format!("metric=counter name={expected} value=3")
            );
        }
    }
}
