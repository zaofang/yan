//! The faults of a `sim` cluster (RFC 0063 D3, D5): drops, delays and partitions drawn per ordered
//! node pair from the seed, plus the listed cuts.

use super::{Interp, Key, R, Value};
use crate::time::mono_now;
use yan_rt::fault::{Fired, MessageFault};

/// A call through `Remote` that crossed from `from` to `to`, until its reply arrives.
pub(crate) struct Pending {
    pub(crate) from: usize,
    pub(crate) to: usize,
    /// How the request failed; the handler never ran.
    pub(crate) failed: Option<Value>,
    /// The reply could not be encoded.
    pub(crate) mismatch: bool,
}

pub(crate) struct Faults {
    seed: i128,
    epoch: i128,
    nodes: usize,
    drop: f64,
    delay: i128,
    partition: i128,
    heal: i128,
    cuts: Vec<Value>,
}

fn field(v: &Value, k: usize) -> &Value {
    match v {
        Value::Data { fields, .. } => &fields[k].1,
        _ => unreachable!("a record"),
    }
}

fn int(v: &Value) -> i128 {
    match v {
        Value::Int(n) | Value::Duration(n) => *n,
        _ => unreachable!("an int or a duration"),
    }
}

/// Whether the durations of the faults `f` are valid, charging a step for each cut as it is
/// checked, so a long cut list stops at the step limit or deadline during validation.
pub(crate) fn validate(it: &mut Interp, f: &Value) -> R<Result<(), &'static str>> {
    let Value::List(cuts) = field(f, 4) else {
        unreachable!("a list")
    };
    let mut stop = None;
    let checked = yan_rt::cluster::validate_fault_durations(
        int(field(f, 1)),
        int(field(f, 2)),
        int(field(f, 3)),
        cuts.iter().map_while(|c| match it.budget_step() {
            Ok(()) => Some((int(field(c, 0)), int(field(c, 1)))),
            Err(e) => {
                stop = Some(e);
                None
            }
        }),
    );
    match stop {
        Some(e) => Err(e),
        None => Ok(checked),
    }
}

impl Faults {
    pub(crate) fn of(sim: &Value, it: &mut Interp) -> R<Self> {
        let f = field(sim, 1);
        let Value::Float(drop) = field(f, 0) else {
            unreachable!("a float")
        };
        let Value::List(cuts) = field(f, 4) else {
            unreachable!("a list")
        };
        let Value::List(ns) = field(sim, 0) else {
            unreachable!("the nodes")
        };
        let mut faults = Faults {
            seed: int(field(sim, 2)),
            epoch: int(field(sim, 3)),
            nodes: ns.len(),
            drop: *drop,
            delay: int(field(f, 1)),
            partition: int(field(f, 2)),
            heal: int(field(f, 3)),
            cuts: Vec::new(),
        };
        // `validate` checked the durations, and charged a step per cut, when the sim was built.
        let mut left = it.remaining_heap();
        crate::value_storage::slice(cuts, &mut left)?;
        faults.cuts = cuts.clone();
        Ok(faults)
    }

    /// A uniform draw in [0, 1) from the stream named by `tag` and the indices `ix`.
    fn draw(&self, tag: &[u8], ix: [u64; 3]) -> f64 {
        let mut h = blake3::Hasher::new();
        h.update(b"yan.sim.fault");
        h.update(tag);
        h.update(&self.seed.to_le_bytes());
        ix.iter().for_each(|i| {
            h.update(&i.to_le_bytes());
        });
        let b: [u8; 8] = h.finalize().as_bytes()[..8].try_into().expect("8 bytes");
        (u64::from_le_bytes(b) >> 11) as f64 / (1u64 << 53) as f64
    }

    /// Whether a seeded or listed partition separates `a` and `b` at `t` since the binding.
    fn cut(&self, a: usize, b: usize, t: i128, meter: &mut impl FnMut() -> R<()>) -> R<bool> {
        let apart = |side: &dyn Fn(usize) -> bool| side(a) != side(b);
        for c in &self.cuts {
            meter()?;
            let at = int(field(c, 0));
            let heal = int(field(c, 1));
            let Value::Set(side) = field(c, 2) else {
                unreachable!("a set")
            };
            if at <= t
                && t < at.saturating_add(heal)
                && apart(&|n| side.contains(&Key(Value::Int(n as i128))))
            {
                return Ok(true);
            }
        }
        if self.partition <= 0 || self.heal == 0 || self.nodes < 2 {
            return Ok(false);
        }
        let mut end = 0i128;
        for k in 0u64.. {
            meter()?;
            let gap = (self.draw(b"gap", [k, 0, 0]) * 2.0 * self.partition as f64) as i128;
            let (start, stop) = yan_rt::cluster::partition_interval(end, gap, self.heal);
            if start > t {
                return Ok(false);
            }
            if t < stop {
                let mut side_a = false;
                let mut side_b = false;
                let mut ones = 0;
                for n in 0..self.nodes {
                    meter()?;
                    let side = self.draw(b"side", [k, n as u64, 0]) < 0.5;
                    ones += usize::from(side);
                    if n == a {
                        side_a = side;
                    }
                    if n == b {
                        side_b = side;
                    }
                }
                // Both sides are non-empty.
                if ones == 0 || ones == self.nodes {
                    let flip = (k as usize) % self.nodes;
                    side_a ^= a == flip;
                    side_b ^= b == flip;
                }
                return Ok(side_a != side_b);
            }
            if stop <= end {
                return Ok(false); // The clock is saturated; there is no later interval.
            }
            end = stop;
        }
        unreachable!("the schedule passes `t`")
    }
}

/// Message `seq` from `from` to `to`: its delay in nanoseconds and how it is lost, if it is.
fn message(
    f: &Faults,
    from: usize,
    to: usize,
    seq: u64,
    t: i128,
    meter: &mut impl FnMut() -> R<()>,
) -> R<(i128, Option<MessageFault>)> {
    let ix = [from as u64, to as u64, seq];
    let delay = (f.draw(b"delay", ix) * f.delay as f64) as i128;
    let lost = if f.cut(from, to, t.saturating_add(delay), meter)? {
        Some(MessageFault::Partitioned)
    } else {
        (f.draw(b"drop", ix) < f.drop).then_some(MessageFault::Dropped)
    };
    Ok((delay, lost))
}

/// Sends one message over the pair; the failure a caller sees, if any (D5).
fn send(it: &mut Interp, from: usize, to: usize) -> R<Option<Value>> {
    let Some(f) = it.sim.clone() else {
        return Ok(None);
    };
    let seq = it.seq.entry((from, to)).or_insert(0);
    let k = *seq;
    *seq += 1;
    let now = mono_now(it);
    let (delay, lost) = message(&f, from, to, k, now - f.epoch, &mut || it.budget_step())?;
    // The faults the network put on the message, in the order they act: the plan names them by
    // pair and message number, which the seed's draws are indexed by (#4128).
    let delayed = (delay > 0).then_some(MessageFault::Delayed(delay));
    for fault in delayed.into_iter().chain(lost) {
        crate::fault::record(|_| Fired::Message {
            from: from as u64,
            to: to as u64,
            seq: k,
            fault,
        });
    }
    if delay > 0 {
        let due = now.saturating_add(delay);
        if it.clocks.is_empty() {
            crate::time::advance_to(it, due)?;
        } else {
            let until = crate::time::cut(it).map_or(due, |d| d.min(due));
            if until < due {
                return crate::time::wait_until(it, until).map(Some);
            }
            *it.clocks.last_mut().expect("virtual clock") = due;
        }
        if crate::time::cut(it).is_some_and(|cut| cut < due) {
            return Ok(Some(crate::time::timeout(it)));
        }
    }
    Ok(lost.map(|_| crate::sync::std_failure("cluster", "Unreachable")))
}

/// Tells each monitor whose watcher a partition now separates from the actor's node that the
/// actor's node is down (RFC 0063 D7). It runs wherever the virtual clock is read or advanced,
/// so delivery is a function of the seed and the clock.
pub(crate) fn sweep(it: &mut Interp) -> R<()> {
    if it.monitors.is_empty() {
        return Ok(());
    }
    let Some(f) = it.sim.clone() else {
        return Ok(());
    };
    let t = mono_now(it) - f.epoch;
    let mut down = Vec::new();
    for (id, c, owner) in std::mem::take(&mut it.monitors) {
        it.budget_step()?;
        let home = it.actors[id].home;
        if owner != home && f.cut(owner, home, t, &mut || it.budget_step())? {
            down.push((id, c, owner));
        } else {
            it.monitors.push((id, c, owner));
        }
    }
    for (id, c, owner) in down {
        let (from, to) = (owner as u64, it.actors[id].home as u64);
        crate::fault::record(|f| Fired::Down {
            from,
            to,
            occurrence: f
                .iter()
                .filter(
                    |d| matches!(d, Fired::Down { from: a, to: b, .. } if (*a, *b) == (from, to)),
                )
                .count() as u64
                + 1,
        });
        let reason = crate::sync::failure("NodeDown");
        it.chans[c].q.push_back(Value::Data {
            name: crate::std_origin::name("error", "Stopped"),
            fields: vec![("reason".into(), reason)],
        });
        it.progress += 1;
    }
    Ok(())
}

/// A call through `Remote` leaves its caller's node for the actor's: the request message.
pub(crate) fn request(it: &mut Interp, path: &[usize], from: usize, to: usize) -> R<()> {
    let failed = if from == to {
        None
    } else {
        send(it, from, to)?
    };
    it.remote.push((
        path.to_vec(),
        Pending {
            from,
            to,
            failed,
            mismatch: false,
        },
    ));
    Ok(())
}

/// A send through `Remote` leaves its node for the actor's; `taken` then fails it when lost.
pub(crate) fn request_send(it: &mut Interp, path: &[usize], from: usize, to: usize) -> R<()> {
    it.sending = if from == to {
        None
    } else {
        send(it, from, to)?
    }
    .map(|e| (path.to_vec(), e));
    Ok(())
}

/// The failure of the send of `path` that `request_send` faulted.
pub(crate) fn lost_send(it: &mut Interp, path: &[usize]) -> Option<Value> {
    match it.sending.take() {
        Some((p, e)) if p == path => Some(e),
        _ => None,
    }
}

/// The request's failure when the call never reached the handler; it ends the call.
pub(crate) fn refused(it: &mut Interp, path: &[usize]) -> Option<Value> {
    let k = it.remote.iter().rposition(|(p, _)| p == path)?;
    it.remote[k].1.failed.as_ref()?;
    it.remote.remove(k).1.failed
}

/// The call ended without a reply to make; forget it.
pub(crate) fn forget(it: &mut Interp, path: &[usize]) {
    if let Some(k) = it.remote.iter().rposition(|(p, _)| p == path) {
        it.remote.remove(k);
    }
}

/// The reply message of the call `outcome` answers: its failure when the reply is lost or late.
pub(crate) fn reply(it: &mut Interp, path: &[usize], outcome: Value) -> R<Value> {
    it.replied = true;
    let Some(k) = it.remote.iter().rposition(|(p, _)| p == path) else {
        return Ok(outcome);
    };
    let p = it.remote.remove(k).1;
    let err = if p.mismatch {
        Some(crate::sync::std_failure("cluster", "SchemaMismatch"))
    } else if p.from == p.to {
        None
    } else {
        send(it, p.to, p.from)?
    };
    it.replied = err.is_none();
    Ok(match err {
        Some(e) => Value::Data {
            name: "Err".into(),
            fields: vec![("error".into(), e)],
        },
        None => outcome,
    })
}

/// The reply of the innermost call of `path` through `Remote` cannot be encoded.
pub(crate) fn mismatch(it: &mut Interp, path: &[usize]) {
    if let Some(k) = it.remote.iter().rposition(|(p, _)| p == path) {
        it.remote[k].1.mismatch = true;
    }
}

/// The call's failure when an argument could not be encoded; it ends the call.
pub(crate) fn admit(it: &mut Interp, path: &[usize]) -> Option<Value> {
    let k = it.remote.iter().rposition(|(p, _)| p == path)?;
    if !it.remote[k].1.mismatch {
        return None;
    }
    it.remote.remove(k);
    Some(crate::sync::std_failure("cluster", "SchemaMismatch"))
}

#[cfg(test)]
#[test]
fn seeded_partition_schedule_charges_each_window() {
    let mut f = Faults {
        seed: 7,
        epoch: 0,
        nodes: 2,
        drop: 0.0,
        delay: 0,
        partition: 10,
        heal: 0,
        cuts: vec![],
    };
    assert!(
        !f.cut(0, 1, 100, &mut || panic!(
            "empty partitions need no schedule"
        ))
        .unwrap()
    );
    f.heal = 1;
    let stop = &mut || Err(crate::Stop::Limit("steps"));
    assert!(matches!(
        f.cut(0, 1, 100, stop),
        Err(crate::Stop::Limit("steps"))
    ));
}

#[cfg(test)]
#[test]
fn a_monitor_visit_is_charged_before_looking_up_its_actor() {
    let mut out = std::io::sink();
    let mut it = Interp::new(&mut out);
    it.sim = Some(std::rc::Rc::new(Faults {
        seed: 0,
        epoch: 0,
        nodes: 1,
        drop: 0.0,
        delay: 0,
        partition: 0,
        heal: 0,
        cuts: vec![],
    }));
    it.monitors.push((0, 0, 0));
    it.limits = Some((
        crate::Limits {
            steps: 0,
            ..crate::Limits::default()
        },
        0,
        0,
        yan_rt::heap::live(),
    ));
    assert!(matches!(sweep(&mut it), Err(crate::Stop::Limit("steps"))));
}

#[cfg(test)]
#[test]
fn cut_validation_is_charged_as_it_runs() {
    let cut = |at: i128| Value::Data {
        name: "Cut".into(),
        fields: vec![
            ("at".into(), Value::Duration(at)),
            ("heal".into(), Value::Duration(1)),
        ],
    };
    let faults = |cuts: Vec<Value>| Value::Data {
        name: "Faults".into(),
        fields: vec![
            ("drop".into(), Value::Float(0.0)),
            ("delay".into(), Value::Duration(0)),
            ("partition".into(), Value::Duration(0)),
            ("heal".into(), Value::Duration(0)),
            ("cuts".into(), Value::List(cuts)),
        ],
    };
    let limited = |steps: u64| {
        let mut it = Interp::new(Box::leak(Box::new(std::io::sink())));
        it.limits = Some((
            crate::Limits {
                steps,
                ..crate::Limits::default()
            },
            0,
            0,
            yan_rt::heap::live(),
        ));
        it
    };
    // The invalid cut is past the step allowance: validation stops at the limit first.
    let late = faults(vec![cut(0), cut(0), cut(-1)]);
    let mut it = limited(2);
    assert!(matches!(
        validate(&mut it, &late),
        Err(crate::Stop::Limit("steps"))
    ));
    // Each cut checked is charged once, the invalid one included.
    let mut it = limited(3);
    assert!(matches!(validate(&mut it, &late), Ok(Err(_))));
    assert!(matches!(it.budget_step(), Err(crate::Stop::Limit("steps"))));
    let mut it = limited(3);
    assert!(matches!(
        validate(&mut it, &faults(vec![cut(0), cut(0)])),
        Ok(Ok(()))
    ));
}

#[cfg(test)]
#[test]
fn a_lost_message_is_a_fired_fault() {
    let mut out = std::io::sink();
    let mut it = Interp::new(&mut out);
    it.sim = Some(std::rc::Rc::new(Faults {
        seed: 0,
        epoch: 0,
        nodes: 2,
        drop: 1.0,
        delay: 0,
        partition: 0,
        heal: 0,
        cuts: vec![],
    }));
    let lost = |from, to, seq| Fired::Message {
        from,
        to,
        seq,
        fault: MessageFault::Dropped,
    };
    // Outside a test run nothing is recorded.
    assert!(send(&mut it, 0, 1).unwrap().is_some());
    assert_eq!(crate::fault::take_fired(), vec![]);
    crate::fault::begin(None);
    assert!(send(&mut it, 0, 1).unwrap().is_some());
    assert!(send(&mut it, 1, 0).unwrap().is_some());
    assert!(send(&mut it, 0, 1).unwrap().is_some());
    assert_eq!(
        crate::fault::take_fired(),
        vec![lost(0, 1, 1), lost(1, 0, 0), lost(0, 1, 2)]
    );
}

#[cfg(test)]
#[test]
fn a_delay_and_a_partition_are_fired_faults_in_the_order_they_act() {
    let mut out = std::io::sink();
    let mut it = Interp::new(&mut out);
    it.clocks.push(0);
    let cut = Value::Data {
        name: "Cut".into(),
        fields: vec![
            ("at".into(), Value::Duration(0)),
            ("heal".into(), Value::Duration(i128::from(i64::MAX))),
            (
                "side".into(),
                Value::Set([Key(Value::Int(0))].into_iter().collect()),
            ),
        ],
    };
    it.sim = Some(std::rc::Rc::new(Faults {
        seed: 3,
        epoch: 0,
        nodes: 2,
        drop: 0.0,
        delay: 1_000,
        partition: 0,
        heal: 0,
        cuts: vec![cut],
    }));
    crate::fault::begin(None);
    assert!(send(&mut it, 1, 0).unwrap().is_some());
    let plan = crate::fault::take_fired();
    let [
        Fired::Message {
            from: 1,
            to: 0,
            seq: 0,
            fault: MessageFault::Delayed(ns),
        },
        Fired::Message {
            from: 1,
            to: 0,
            seq: 0,
            fault: MessageFault::Partitioned,
        },
    ] = plan.as_slice()
    else {
        panic!("{plan:?}")
    };
    assert!((1..1_000).contains(ns), "{ns}");
}
