//! std.metrics: counters, gauges and histograms as `metric=` lines, and the three handlers.

use std::io::Write as _;

use yan_rt::record_text::metric_line;
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::{Interp, R, Value, unsupported};

const STDERR: i128 = 0;
const STDOUT: i128 = 1;
const DISCARD: i128 = 2;

fn handler(sink: i128) -> Value {
    Value::Data {
        name: "MetricsHandler".into(),
        fields: vec![("sink".into(), Value::Int(sink))],
    }
}

/// The sink a `metrics` capability value stands for: the default for its mode, or itself.
fn sink(it: &Interp, h: &Value) -> i128 {
    match h {
        Value::Data { name, fields } if name == "MetricsHandler" => match &fields[..] {
            [(_, Value::Int(s))] => *s,
            _ => unreachable!("a metrics handler"),
        },
        _ if it.test => STDOUT,
        _ => STDERR,
    }
}

fn record(it: &mut Interp, h: &Value, kind: &str, name: &str, value: String) -> R<Value> {
    let sink = sink(it, h);
    if sink == DISCARD {
        return Ok(Value::Unit);
    }
    let line = metric_line(kind, name, &value);
    let done = if sink == STDOUT {
        writeln!(it.out, "{line}")
    } else {
        writeln!(std::io::stderr(), "{line}")
    };
    match done {
        Ok(()) => Ok(Value::Unit),
        Err(e) => unsupported(format!("metrics output: {e}")),
    }
}

fn counter(it: &mut Interp, a: &[Value]) -> R<Value> {
    let [h, Value::Str(name), Value::Int(delta)] = a else {
        return bad_args(STD_METRICS_COUNTER);
    };
    record(it, h, "counter", name, delta.to_string())
}

fn float(it: &mut Interp, a: &[Value], kind: &str, id: Id) -> R<Value> {
    let [h, Value::Str(name), Value::Float(v)] = a else {
        return bad_args(id);
    };
    record(it, h, kind, name, format!("{v:?}"))
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (STD_METRICS_COUNTER, Bind::Cap(|it, a| counter(it, a))),
    (
        STD_METRICS_GAUGE,
        Bind::Cap(|it, a| float(it, a, "gauge", STD_METRICS_GAUGE)),
    ),
    (
        STD_METRICS_HISTOGRAM,
        Bind::Cap(|it, a| float(it, a, "histogram", STD_METRICS_HISTOGRAM)),
    ),
    (
        STD_TEST_METRICS_STDERR,
        Bind::Plain(|_| Ok(handler(STDERR))),
    ),
    (
        STD_TEST_METRICS_STDOUT,
        Bind::Plain(|_| Ok(handler(STDOUT))),
    ),
    (
        STD_TEST_DISCARD_METRICS,
        Bind::Plain(|_| Ok(handler(DISCARD))),
    ),
];
