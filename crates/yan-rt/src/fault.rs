//! `std.fault` (7.1, 7.3): `maybe(name)` under the `never` and `sim(seed)` handlers of std.test,
//! shared by both backends. A handler value is its index plus one in [`HANDLERS`]; 0 is the
//! ambient handler, which never fires.

#[allow(unused_imports)]
use crate::os::prelude::*;
/// The `never` (`None`) and `sim(seed)` handlers made so far.
static HANDLERS: crate::os::Mutex<Vec<Option<u64>>> = crate::os::Mutex::new(Vec::new());

/// Whether point `name` fires under `sim(seed)`: one bit of a hash of the seed and the name.
pub fn fires(seed: u64, name: &str) -> bool {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325 ^ seed;
    for b in name.bytes() {
        h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    }
    h ^= h >> 30;
    h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    h ^= h >> 27;
    h & 1 == 1
}

/// A new handler: `sim(seed)` with a seed, `never()` without.
pub fn handler(seed: Option<u64>) -> i64 {
    let mut hs = HANDLERS.lock().expect("the fault handlers");
    hs.push(seed);
    hs.len() as i64
}

/// Whether `h` is a handler `never()` or `sim(seed)` made: not the ambient one (0) and not a
/// `replay` handler.
pub fn is_made(h: i64) -> bool {
    h > 0 && h < crate::replay::REPLAY_BASE
}

/// The seed of handler `h`: none for `never()`, the ambient handler and a `replay` handler.
pub fn seed_of(h: i64) -> Option<u64> {
    if !is_made(h) {
        return None;
    }
    let hs = HANDLERS.lock().expect("the fault handlers");
    hs.get(h as usize - 1).copied().flatten()
}

/// `fault.maybe(name)` under handler `h`.
pub fn maybe(h: i64, name: &str) -> bool {
    seed_of(h).is_some_and(|s| fires(s, name))
}

/// `sim(seed)`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fault_sim(seed: i64) -> i64 {
    handler(Some(seed as u64))
}

/// `never()`.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_fault_never() -> i64 {
    handler(None)
}

/// `fault.maybe(name)` under handler `h`, 1 when the point fires.
///
/// # Safety
/// `name` is a live `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_fault_maybe(h: i64, name: *const String) -> u8 {
    // SAFETY: the caller's contract.
    u8::from(maybe(h, unsafe { &*name }))
}

/// A fault that fired in a simulated run: one entry of its fault plan (RFC 0070 D2, R1083). A
/// plan is the list of these in the order they fired, and its hash names the run's faults.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fired {
    /// `fault.maybe(name)` returned true, the `occurrence`th time (from 1) a point of that name
    /// fired.
    Point { name: String, occurrence: u64 },
    /// A `sim` cluster faulted message `seq` (from 0) of the ordered pair of node indices `from`
    /// and `to` (RFC 0063 D3, D5).
    Message {
        from: u64,
        to: u64,
        seq: u64,
        fault: MessageFault,
    },
    /// A partition separates a monitor's node `from` from the node `to` of the actor it watches,
    /// so the monitor is told that node is down, the `occurrence`th time (from 1) for the pair
    /// (RFC 0063 D7).
    Down { from: u64, to: u64, occurrence: u64 },
}

/// What a `sim` cluster did to one message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MessageFault {
    /// Held back this many nanoseconds (more than zero).
    Delayed(i128),
    /// Lost to the seeded drop rate.
    Dropped,
    /// Lost because a seeded or listed partition separated the pair when it arrived.
    Partitioned,
}

/// The BLAKE3 prefix of fault plan `plan`, 16 hex digits (R1083). A point is the line
/// `name#occurrence`, with `\` and a line break in the name written `\\` and `\n`, so a plan of
/// points alone hashes as it did before cluster faults were recorded (#4128). A cluster fault is a
/// line led by the byte 0xFF, which no UTF-8 name holds, so no point reads as one:
/// `drop F>T#S`, `partition F>T#S`, `delay F>T#S NS` and `down F>T#K`.
pub fn plan_hash(plan: &[Fired]) -> String {
    let mut h = blake3::Hasher::new();
    for f in plan {
        let line = match f {
            Fired::Point { name, occurrence } => {
                let name = name.replace('\\', "\\\\").replace('\n', "\\n");
                h.update(format!("{name}#{occurrence}\n").as_bytes());
                continue;
            }
            Fired::Message {
                from,
                to,
                seq,
                fault,
            } => match fault {
                MessageFault::Delayed(ns) => format!("delay {from}>{to}#{seq} {ns}\n"),
                MessageFault::Dropped => format!("drop {from}>{to}#{seq}\n"),
                MessageFault::Partitioned => format!("partition {from}>{to}#{seq}\n"),
            },
            Fired::Down {
                from,
                to,
                occurrence,
            } => format!("down {from}>{to}#{occurrence}\n"),
        };
        h.update(&[0xff]);
        h.update(line.as_bytes());
    }
    h.finalize().to_hex()[..16].to_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn point(name: &str, occurrence: u64) -> Fired {
        Fired::Point {
            name: name.into(),
            occurrence,
        }
    }

    fn message(from: u64, to: u64, seq: u64, fault: MessageFault) -> Fired {
        Fired::Message {
            from,
            to,
            seq,
            fault,
        }
    }

    /// An empty plan is BLAKE3 of empty input, and a plan of points hashes as `name#k` lines, as
    /// it did before cluster faults were in the plan.
    #[test]
    fn a_plan_of_points_keeps_its_hash() {
        assert_eq!(plan_hash(&[]), "af1349b9f5f9a1a6");
        let old = blake3::hash(b"disk#1\nnet#1\ndisk#2\n").to_hex()[..16].to_owned();
        assert_eq!(
            plan_hash(&[point("disk", 1), point("net", 1), point("disk", 2)]),
            old
        );
    }

    /// Each cluster fault, its kind, pair, message number and delay, is part of the hash.
    #[test]
    fn every_cluster_fault_changes_the_plan_hash() {
        use MessageFault::*;
        let plans = [
            vec![],
            vec![message(0, 1, 0, Dropped)],
            vec![message(1, 0, 0, Dropped)],
            vec![message(0, 1, 1, Dropped)],
            vec![message(0, 1, 0, Partitioned)],
            vec![message(0, 1, 0, Delayed(5))],
            vec![message(0, 1, 0, Delayed(6))],
            vec![message(0, 1, 0, Delayed(5)), message(0, 1, 0, Dropped)],
            vec![message(0, 1, 0, Dropped), message(0, 1, 0, Delayed(5))],
            vec![Fired::Down {
                from: 0,
                to: 1,
                occurrence: 1,
            }],
            vec![point("drop 0>1#0", 1)],
        ];
        let hashes: Vec<String> = plans.iter().map(|p| plan_hash(p)).collect();
        for (i, a) in hashes.iter().enumerate() {
            for (j, b) in hashes.iter().enumerate().skip(i + 1) {
                assert_ne!(a, b, "plans {:?} and {:?}", plans[i], plans[j]);
            }
        }
    }

    /// A point name that holds a line break or a backslash cannot spell another plan.
    #[test]
    fn a_point_name_cannot_spell_two_points() {
        assert_ne!(
            plan_hash(&[point("a#1\nb", 1)]),
            plan_hash(&[point("a", 1), point("b", 1)])
        );
        assert_ne!(
            plan_hash(&[point("a\\n", 1)]),
            plan_hash(&[point("a\n", 1)])
        );
    }

    /// The points `sim(3)` fires are those the interpreter fires (fixed bits of the hash).
    #[test]
    fn sim_fires_by_seed_and_name() {
        assert!(fires(3, "disk") && fires(3, "net") && !fires(3, "x"));
        let (s, n) = (handler(Some(3)), handler(None));
        assert!(maybe(s, "disk") && !maybe(n, "disk") && !maybe(0, "disk"));
        assert_eq!((seed_of(s), seed_of(n), seed_of(0)), (Some(3), None, None));
    }
}
