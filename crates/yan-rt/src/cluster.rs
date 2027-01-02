//! `std.sim` and `std.cluster` for native code (RFC 0063), a port of the interpreter's
//! `cluster.rs`: every node runs in this process, each with its own root supervisor, and the
//! node a task runs on is kept with the actors in [`crate::actor`]. Native code has no `std.time`
//! handler, so a fault plan's times are read from the monotonic clock since `sim` was built and a
//! delay sleeps, as the interpreter does without a virtual clock.

use crate::abi::{List, str_block};
use crate::actor::{SCHEMA_MISMATCH, Sup, UNREACHABLE, current, home, leave, unsupported, with};
use crate::os::HashMap;
#[allow(unused_imports)]
use crate::os::prelude::*;
use crate::sched;

/// Node `i`'s id: the first 128 bits of BLAKE3 over `"yan.sim.node" || seed || i` (D6), with
/// both as 128-bit integers, as the interpreter hashes them.
fn node_id(seed: i64, i: i64) -> String {
    let mut h = blake3::Hasher::new();
    h.update(b"yan.sim.node");
    h.update(&i128::from(seed).to_le_bytes());
    h.update(&i128::from(i).to_le_bytes());
    h.finalize().as_bytes()[..16]
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

/// A listed partition (D3): from `at` for `heal` ns since the binding, `side` against the rest.
struct Cut {
    at: i64,
    heal: i64,
    side: Vec<usize>,
}

/// A program without an operating system has no `std.cluster`, so what only a simulated one runs is
/// left out of it.
const SIMULATES: bool = cfg!(feature = "hosted");

/// The faults of the last `sim` built (RFC 0063 D3, D5), drawn per ordered node pair from its
/// seed, and the calls and sends through `Remote` they fault, by task path.
#[derive(Default)]
pub struct Faults {
    /// Whether the last reply arrived; set by every `arrive`.
    replied: bool,
    seed: i128,
    nodes: usize,
    epoch: i128,
    drop: f64,
    delay: i64,
    partition: i64,
    heal: i64,
    cuts: Vec<Cut>,
    /// The next message number of each ordered node pair.
    seq: HashMap<(usize, usize), u64>,
    /// Each call through `Remote` that crossed nodes, innermost last: its pair and whether its
    /// request was lost.
    calls: Vec<(Vec<usize>, (usize, usize), bool)>,
    /// The task whose next send failed in transit and the status it fails with.
    sending: Option<(Vec<usize>, u64)>,
}

impl Faults {
    /// A uniform draw in [0, 1) from the stream named by `tag` and the indices `ix`, as the
    /// interpreter draws it.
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

    /// Nanoseconds on the monotonic clock since the `sim` was built.
    pub(crate) fn since(&self) -> i64 {
        (crate::civil::mono_now() - self.epoch) as i64
    }

    /// Whether a seeded or listed partition separates `a` and `b` at `t` ns since the binding.
    pub(crate) fn cut(&self, a: usize, b: usize, t: i64) -> bool {
        if !SIMULATES {
            return false;
        }
        if self.cuts.iter().any(|c| {
            c.at <= t
                && i128::from(t) < i128::from(c.at) + i128::from(c.heal)
                && c.side.contains(&a) != c.side.contains(&b)
        }) {
            return true;
        }
        if self.partition <= 0 || self.heal == 0 || self.nodes < 2 {
            return false;
        }
        let mut end = 0i128;
        let t = i128::from(t);
        for k in 0u64.. {
            let gap = (self.draw(b"gap", [k, 0, 0]) * 2.0 * self.partition as f64) as i128;
            let (start, stop) = partition_interval(end, gap, i128::from(self.heal));
            if start > t {
                return false;
            }
            if t < stop {
                let mut side: Vec<bool> = (0..self.nodes)
                    .map(|n| self.draw(b"side", [k, n as u64, 0]) < 0.5)
                    .collect();
                // Both sides are non-empty.
                if side.iter().all(|s| *s) || side.iter().all(|s| !*s) {
                    side[(k % self.nodes as u64) as usize] ^= true;
                }
                return side[a] != side[b];
            }
            if stop <= end {
                return false; // The clock is saturated; there is no later interval.
            }
            end = stop;
        }
        unreachable!("the schedule passes `t`")
    }

    /// Sends the next message from `from` to `to`, waiting its delay: whether it is lost.
    fn lost(&mut self, from: usize, to: usize) -> bool {
        if from == to {
            return false;
        }
        let seq = self.seq.entry((from, to)).or_insert(0);
        let k = *seq;
        *seq += 1;
        let ix = [from as u64, to as u64, k];
        let delay = (self.draw(b"delay", ix) * self.delay as f64) as i64;
        let t = self.since();
        if delay > 0 {
            crate::os::sleep(delay as u64);
        }
        self.cut(from, to, t + delay) || self.draw(b"drop", ix) < self.drop
    }

    /// Whether the innermost call of `me` lost its request; that ends the call.
    pub(crate) fn refused(&mut self, me: &[usize]) -> bool {
        match self.calls.iter().rposition(|(p, _, _)| p == me) {
            Some(k) if self.calls[k].2 => {
                self.calls.remove(k);
                true
            }
            _ => false,
        }
    }

    /// The innermost call of `me` ended without a reply.
    pub(crate) fn forget(&mut self, me: &[usize]) {
        if let Some(k) = self.calls.iter().rposition(|(p, _, _)| p == me) {
            self.calls.remove(k);
        }
    }

    /// The status the send of `me` fails with when `yan_rt_cluster_fault_send` lost it or
    /// `yan_rt_cluster_send_mismatch` rejected its arguments.
    pub(crate) fn lost_send(&mut self, me: &[usize]) -> Option<u64> {
        if !SIMULATES {
            return None;
        }
        self.sending.take().filter(|(p, _)| p == me).map(|(_, s)| s)
    }
}

/// The request message of a call through `Remote` to actor `id` (D5); `yan_rt_actor_take`
/// fails the call `Unreachable` when it is lost.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_reach(id: u64) {
    let me = sched::path();
    with(|st| {
        let pair = (current(st, &me), home(st, id as usize));
        let lost = st.faults.lost(pair.0, pair.1);
        st.faults.calls.push((me, pair, lost));
    });
}

/// The message of a send through `Remote` to actor `id`; `yan_rt_actor_send` fails it
/// `Unreachable` when it is lost.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_fault_send(id: u64) {
    let me = sched::path();
    with(|st| {
        let lost = st.faults.lost(current(st, &me), home(st, id as usize));
        st.faults.sending = lost.then_some((me, UNREACHABLE));
    });
}

/// A send through `Remote` whose argument the codec rejected (`status` non-zero) fails
/// `SchemaMismatch` (R408).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_send_mismatch(status: u64) {
    if status != 0 {
        let me = sched::path();
        with(|st| st.faults.sending = Some((me, SCHEMA_MISMATCH)));
    }
}

/// `admit`: a call whose argument the codec rejected (`mismatch` non-zero) ends here.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_admit(mismatch: u64) {
    if mismatch != 0 {
        let me = sched::path();
        with(|st| st.faults.forget(&me));
    }
}

/// `arrive`: the reply message of the innermost call of the calling task; 1 when it is lost.
/// A reply the codec rejected (`mismatch` non-zero) is never sent.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_arrive(mismatch: u64) -> u64 {
    let me = sched::path();
    with(|st| {
        st.faults.replied = true;
        let Some(k) = st.faults.calls.iter().rposition(|(p, _, _)| *p == me) else {
            return 0;
        };
        let (_, (from, to), _) = st.faults.calls.remove(k);
        let lost = mismatch == 0 && st.faults.lost(to, from);
        st.faults.replied = mismatch == 0 && !lost;
        u64::from(lost)
    })
}

/// Whether the last call through `Remote` got its reply, so its `inout` copies replace their
/// places.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_replied() -> u64 {
    with(|st| u64::from(st.faults.replied))
}

/// A `Duration` of words `hi`, `lo` as nanoseconds, saturating at the `i64` range.
fn ns(hi: u64, lo: u64) -> i64 {
    let n = (i128::from(hi as i64) << 64) | i128::from(lo);
    n.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64
}

/// Active fault schedules only accept nonnegative durations, including explicit cut times.
pub fn validate_fault_durations(
    delay: i128,
    partition: i128,
    heal: i128,
    cuts: impl IntoIterator<Item = (i128, i128)>,
) -> Result<(), &'static str> {
    if delay < 0
        || partition < 0
        || (partition > 0 && heal < 0)
        || cuts.into_iter().any(|(at, heal)| at < 0 || heal < 0)
    {
        Err("simulation fault durations must be nonnegative")
    } else {
        Ok(())
    }
}

/// With positive healing, a generated interval advances even when its random gap rounds to zero.
/// Saturation keeps interval arithmetic valid at the end of the clock's range.
pub fn partition_interval(end: i128, gap: i128, heal: i128) -> (i128, i128) {
    debug_assert!(gap >= 0 && heal > 0);
    let start = end.saturating_add(gap);
    (start, start.saturating_add(heal))
}

/// A built `sim` cluster: its nodes' ids and its faults.
pub struct Sim {
    pub ids: Vec<String>,
    pub faults: Faults,
}

/// `sim(nodes, seed, faults)`, shared by native code and the machine. `plan` holds a
/// `FaultPlan`'s `drop`, `delay`, `partition` and `heal` slots (two words each but `drop`, which
/// is one) as laid out in memory, `cuts` each `Cut`'s `at` and `heal` words and its side's
/// node indices.
pub fn sim_new(
    nodes: i64,
    seed: i64,
    plan: &[u64; 7],
    cuts: &[([u64; 4], Vec<u64>)],
    epoch: i128,
) -> Result<Sim, String> {
    if nodes < 1 {
        return Err(crate::panic_text::describe("contract.sim_nodes", &[]).1);
    }
    let (delay, partition, heal) = (
        ns(plan[1], plan[2]),
        ns(plan[3], plan[4]),
        ns(plan[5], plan[6]),
    );
    validate_fault_durations(
        delay.into(),
        partition.into(),
        heal.into(),
        cuts.iter()
            .map(|(t, _)| (ns(t[0], t[1]).into(), ns(t[2], t[3]).into())),
    )?;
    Ok(Sim {
        ids: (0..nodes).map(|i| node_id(seed, i)).collect(),
        faults: Faults {
            seed: seed.into(),
            nodes: nodes as usize,
            epoch,
            drop: f64::from_bits(plan[0]),
            delay,
            partition,
            heal,
            cuts: cuts
                .iter()
                .map(|(t, side)| Cut {
                    at: ns(t[0], t[1]),
                    heal: ns(t[2], t[3]),
                    side: side.iter().map(|n| *n as usize).collect(),
                })
                .collect(),
            ..Faults::default()
        },
    })
}

/// `sim(nodes, seed, faults)`: the cluster's index. `plan` holds a `FaultPlan`'s slots: `drop`,
/// `delay`, `partition`, `heal` (two words each), `cuts`.
/// # Safety
/// `plan` holds those eight slots, `cuts` a `List` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_sim_new(nodes: i64, seed: i64, plan: *const u64) -> u64 {
    // SAFETY: the caller's contract.
    let p = unsafe { core::slice::from_raw_parts(plan, 8) };
    // SAFETY: as above.
    let cuts = unsafe { &*(p[7] as *const List) };
    let cuts: Vec<_> = cuts
        .slots()
        .chunks(5)
        .map(|c| {
            // SAFETY: a `Cut`'s `side` is a `set[int]` block.
            let side = unsafe { &*(c[4] as *const crate::map::Map) }
                .slots()
                .to_vec();
            ([c[0], c[1], c[2], c[3]], side)
        })
        .collect();
    let plan: [u64; 7] = p[..7].try_into().expect("7 slots");
    let sim = sim_new(nodes, seed, &plan, &cuts, crate::civil::mono_now())
        .unwrap_or_else(|message| crate::abi::panic_with("contract", &message));
    register(sim)
}

/// Makes `sim` the running program's cluster: its index for `yan_rt_sim_begin`. The machine
/// shares this state with native code's entry points, one run per thread.
pub fn register(sim: Sim) -> u64 {
    with(|st| {
        st.sim_seeds.push(sim.faults.seed as i64);
        st.faults = sim.faults;
        st.sims.push(sim.ids);
        (st.sims.len() - 1) as u64
    })
}

/// `with cluster = sim`: a scope whose nodes 1 to n-1 each get a root supervisor (D1). Its
/// result is the lower of `low` and the open scope count before it, as `yan_rt_sup_begin`'s.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_sim_begin(low: u64, sim: u64) -> u64 {
    with(|st| {
        let depth = st.open.len() as u64;
        // `with cluster = replay(t)`: a scope with no nodes; its operations replay from the trace.
        if sim >= crate::replay::REPLAY_BASE as u64 {
            st.sups.push(Sup::root());
            st.open.push(st.sups.len() - 1);
            return low.min(depth);
        }
        let n = st.sims[sim as usize].len();
        let first = st.sups.len();
        st.sups.extend((1..n).map(|_| Sup::root()));
        let mut scope = Sup::root();
        scope.nodes = Some((sim as usize, (first..first + n - 1).collect()));
        st.sups.push(scope);
        st.open.push(st.sups.len() - 1);
        low.min(depth)
    })
}

/// The seed of the `sim` handler `h`, if it is one.
pub fn sim_seed(h: i64) -> Option<i64> {
    with(|st| {
        usize::try_from(h)
            .ok()
            .and_then(|i| st.sim_seeds.get(i).copied())
    })
}

/// The node ids of the innermost bound cluster.
fn bound(st: &crate::actor::State) -> &[String] {
    st.open
        .iter()
        .rev()
        .find_map(|s| st.sups[*s].nodes.as_ref())
        .map_or(&[], |n| &st.sims[n.0])
}

/// The bound cluster's node names in view order.
pub fn node_names() -> Vec<String> {
    with(|st| bound(st).to_vec())
}

/// The name of the node the calling task runs on, if a cluster is bound.
pub fn self_node_name() -> Option<String> {
    let me = sched::path();
    with(|st| bound(st).get(current(st, &me)).cloned())
}

/// `cluster.nodes()`: a `List[Node]` in view order.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_nodes() -> *mut List {
    let ids: Vec<u64> = node_names().iter().map(|n| str_block(n) as u64).collect();
    crate::abi::leak_list(List::images(1, ids))
}

/// `cluster.self_node()`: the node the calling task runs on (D1).
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_self_node() -> *mut String {
    match self_node_name() {
        Some(n) => str_block(&n),
        None => unsupported("`cluster.self_node()` outside `with cluster`"),
    }
}

/// The calling task runs on node `node` until [`yan_rt_cluster_leave`]; a start there is
/// adopted by that node's root supervisor (D2).
///
/// # Safety
/// `node` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_cluster_place(node: *const String) {
    // SAFETY: the caller's contract.
    if !place(unsafe { &*node }) {
        crate::actor::panic_at("contract.cluster_node")
    }
}

/// `place` for the node named `node`; false when the bound cluster has no such node.
pub fn place(node: &str) -> bool {
    let me = sched::path();
    with(|st| {
        let Some(k) = bound(st).iter().position(|n| n == node) else {
            return false;
        };
        if current(st, &me) != k {
            st.placed = Some(k);
        }
        st.nodes.push((me, k));
        true
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_leave() {
    let me = sched::path();
    with(|st| {
        leave(st, &me);
        st.placed = None;
    });
}

/// `cluster.monitor`: channel `ch`, made with one slot per word of a `Stopped`, gets one
/// `Stopped` when actor `id` stops, or `NodeDown` when a partition cuts the watcher from it.
/// The monitor keeps the sender end of `ch`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_cluster_monitor(id: u64, ch: u64, layout: u64) {
    crate::chan::checked(crate::chan::check(
        ch,
        Some(true),
        Some(crate::chan::Layout {
            id: layout,
            words: 2,
        }),
    ));
    let me = sched::path();
    with(|st| {
        let owner = current(st, &me);
        st.monitors.push((id as usize, ch as usize, owner));
        crate::actor::settle(st);
    });
}

/// `cluster.group[A]`: the handle of the group `name` names, which the first use creates with
/// element type `ty`, the identity of `A` (R414, RFC 0176 D2). Another `ty` panics, `contract`.
///
/// # Safety
/// `name` and `ty` are `Str` blocks.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_cluster_group(name: *const String, ty: *const String) -> u64 {
    // SAFETY: the caller's contract.
    let (name, ty) = unsafe { (&*name, &*ty) };
    group(name, ty).unwrap_or_else(|msg| crate::actor::panic_with("contract", &msg))
}

/// The handle of the group `name` names, which the first use creates with element type `ty`;
/// `Err` is the message of the `contract` panic when the group holds another type.
pub fn group(name: &str, ty: &str) -> Result<u64, String> {
    with(|st| {
        let k = match st.groups.iter().position(|g| g.0 == name) {
            Some(k) => k,
            None => {
                st.groups
                    .push((name.to_string(), ty.to_string(), Vec::new()));
                st.groups.len() - 1
            }
        };
        let fixed = &st.groups[k].1;
        if fixed != ty {
            return Err(group_type_mismatch(name, fixed, ty));
        }
        Ok(k as u64)
    })
}

/// The message of the `contract` panic when `cluster.group[A](name)` names a group whose
/// element type `fixed` is not `A` (`got`), on every backend.
pub fn group_type_mismatch(name: &str, fixed: &str, got: &str) -> String {
    format!("group `{name}` holds `{fixed}`, so it cannot be opened as a group of `{got}`")
}

/// `group.join(member)`: a member already present stays where it is.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_group_join(g: u64, member: u64) {
    with(|st| {
        let ms = &mut st.groups[g as usize].2;
        if !ms.contains(&member) {
            ms.push(member);
        }
    });
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_group_leave(g: u64, member: u64) {
    with(|st| st.groups[g as usize].2.retain(|m| *m != member));
}

/// The members of group `g` in join order.
pub fn group_members(g: u64) -> Vec<u64> {
    with(|st| st.groups[g as usize].2.clone())
}

/// `group.members()`: a `list` of the members in join order.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_group_members(g: u64) -> *mut List {
    crate::abi::leak_list(List::images(1, group_members(g)))
}

/// Delivers the `NodeDown` of each monitor a partition now cuts: it runs wherever a handler
/// clock is read or advanced, so delivery follows the seed and the clock.
pub fn sweep() {
    with(|st| {
        if !st.monitors.is_empty() {
            crate::actor::settle(st);
        }
    });
}

/// A machine of `check_trace`: its actor, initial state and edges (event, from, to) as
/// `(from state, event, to state)`.
pub type TraceMachine<'a> = (&'a str, &'a str, Vec<[&'a str; 3]>);

/// The verdict of `trace`, `(actor, event)` steps, against `machines`, as a `TraceVerdict`'s
/// slots: the tag (0 `Accepted`, 1 `Rejected`), then `index`, `actor`, `event` and `state`, the
/// last three as text.
pub fn check_trace<'a>(
    trace: &[[&'a str; 2]],
    machines: &[TraceMachine<'a>],
) -> (u64, u64, [&'a str; 3]) {
    let mut states: HashMap<&str, &str> = HashMap::new();
    let mut edges: HashMap<(&str, &str, &str), &str> = HashMap::new();
    for (actor, state, es) in machines {
        states.insert(actor, state);
        for [from, event, to] in es {
            edges.insert((actor, from, event), to);
        }
    }
    for (i, [actor, event]) in trace.iter().enumerate() {
        let state = states.get(actor).copied();
        match state.and_then(|s| edges.get(&(*actor, s, *event))) {
            Some(next) => {
                states.insert(actor, next);
            }
            None => return (1, i as u64, [actor, event, state.unwrap_or("")]),
        }
    }
    (0, 0, ["", "", ""])
}

/// `std.sim.check_trace`: the verdict of `trace`, a `list[Step]`, against `machines`, a
/// `list[Machine]`, into `out` as a `TraceVerdict`'s slots.
///
/// # Safety
/// The lists have those element types and `out` has five slots.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_sim_check(
    out: *mut u64,
    trace: *const List,
    machines: *const List,
) {
    fn text<'a>(w: u64) -> &'a str {
        // SAFETY: a `Str` slot of a list element.
        unsafe { &*(w as *const String) }
    }
    // SAFETY: the caller's contract.
    let (trace, machines) = unsafe { (&*trace, &*machines) };
    let trace: Vec<[&str; 2]> = trace
        .slots()
        .chunks(2)
        .map(|s| [text(s[0]), text(s[1])])
        .collect();
    let machines: Vec<TraceMachine> = machines
        .slots()
        .chunks(3)
        .map(|m| {
            // SAFETY: a `Machine`'s `edges` is a `list[Edge]` block.
            let es = unsafe { &*(m[2] as *const List) };
            let es = es
                .slots()
                .chunks(3)
                .map(|e| [text(e[0]), text(e[1]), text(e[2])])
                .collect();
            (text(m[0]), text(m[1]), es)
        })
        .collect();
    let (tag, at, [actor, event, state]) = check_trace(&trace, &machines);
    let verdict = if tag == 0 {
        [0; 5]
    } else {
        [
            1,
            at,
            str_block(actor) as u64,
            str_block(event) as u64,
            str_block(state) as u64,
        ]
    };
    // SAFETY: the caller's contract.
    unsafe { core::slice::from_raw_parts_mut(out, 5) }.copy_from_slice(&verdict);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn disabled_seeded_partitions_do_not_validate_the_unused_heal() {
        assert!(validate_fault_durations(0, 0, -1, []).is_ok());
        assert!(validate_fault_durations(0, 1, -1, []).is_err());
        assert!(validate_fault_durations(0, 0, -1, [(0, -1)]).is_err());
    }

    #[test]
    fn fault_durations_cannot_reverse_the_schedule() {
        let plan = [0, 0, 0, 0, 1, u64::MAX, u64::MAX];
        assert!(sim_new(2, 0, &plan, &[], 0).is_err());
        assert_eq!(partition_interval(12, 0, 1), (12, 13));
        let mut faults = Faults {
            nodes: 2,
            partition: 1,
            ..Faults::default()
        };
        assert!(!faults.cut(0, 1, i64::MAX)); // Zero healing produces no partitions.
        faults.cuts.push(Cut {
            at: 0,
            heal: 1,
            side: vec![0],
        });
        assert!(faults.cut(0, 1, 0));
    }
}
