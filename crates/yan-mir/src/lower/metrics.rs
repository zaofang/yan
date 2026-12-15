//! `std.metrics`: records through the handler indices of `yan_rt::metricshandler`.

use super::*;

impl<'a, 'm> Fn<'a, 'm> {
    /// Lowers the `std.metrics` calls and the metrics handlers of `std.test`; false for any other
    /// call.
    pub(super) fn metrics_call(
        &mut self,
        id: registry::Id,
        c: &y::Call,
        dst: Option<Var>,
    ) -> R<bool> {
        let args = Self::value_args(c)?;
        // An unbound handler is the ambient default (0).
        let handler = |me: &Self| match c.args.iter().find_map(|a| match a {
            y::Arg::Cap(n, _) => me.names.get(n),
            y::Arg::Value(..) | y::Arg::Place(..) => None,
        }) {
            Some(v) => Self::ops(v)[0].clone(),
            None => Operand::Int(0),
        };
        match (id, args.as_slice()) {
            (id::STD_METRICS_COUNTER, [(_, name), (_, delta)]) => {
                let h = handler(self);
                let (name, delta) = (self.scalar1(name)?, self.scalar1(delta)?);
                let status = self.rt(RtFn::MetricsCounter, I64, vec![h, name, delta]);
                self.replay_check(status)?;
            }
            (id::STD_METRICS_GAUGE | id::STD_METRICS_HISTOGRAM, [(_, name), (_, value)]) => {
                let h = handler(self);
                let kind = i128::from(id == id::STD_METRICS_HISTOGRAM) + 1;
                let (name, value) = (self.scalar1(name)?, self.scalar1(value)?);
                let status = self.rt(
                    RtFn::MetricsFloat,
                    I64,
                    vec![h, Operand::Int(kind), name, value],
                );
                self.replay_check(status)?;
            }
            (
                id::STD_TEST_METRICS_STDERR
                | id::STD_TEST_METRICS_STDOUT
                | id::STD_TEST_DISCARD_METRICS,
                [],
            ) => {
                let sink = match id {
                    id::STD_TEST_METRICS_STDERR => 0,
                    id::STD_TEST_METRICS_STDOUT => 1,
                    _ => 2,
                } | yan_rt::metricshandler::MADE;
                if let Some(d) = &dst {
                    self.copy_to(&d.locals.clone(), vec![Operand::Int(sink.into())]);
                }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }
}
