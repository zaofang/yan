//! std.net: TCP under `mem_net` and `net.only` (RFC 0032). The interpreter has no `os` handler.

use std::collections::{HashMap, VecDeque};

use yan_rt::waits::Op;
use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::scope::draining;
use super::sync::{cancelled, cut_wait, std_failure};
use super::{Interp, R, Value, unsupported};

use HandleKind::{Listener as LISTENER, Stream as STREAM};

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum HandleKind {
    Network,
    Listener,
    Stream,
}

impl HandleKind {
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Network => "MemNet",
            Self::Listener => "net.TcpListener",
            Self::Stream => "net.TcpStream",
        }
    }
}

const FIRST_PORT: u32 = 49152;

#[derive(Default)]
pub(crate) struct Nets {
    nets: Vec<Network>,
    listeners: Vec<Listener>,
    streams: Vec<Stream>,
}

struct Network {
    bound: HashMap<String, usize>,
    next_port: u32,
}

struct Listener {
    addr: String,
    queued: VecDeque<usize>,
}

struct Stream {
    local: String,
    peer_addr: String,
    peer: usize,
    inbox: VecDeque<u8>,
    closed: bool,
}

fn handle(kind: HandleKind, id: usize) -> Value {
    Value::Net(kind, id)
}

fn index(v: &Value, kind: HandleKind) -> R<usize> {
    match v {
        Value::Net(k, i) if *k == kind => Ok(*i),
        _ => unsupported(format!("{} operation without a live handle", kind.name())),
    }
}

fn text(v: &Value) -> &str {
    match v {
        Value::Str(s) => s,
        _ => unreachable!("a str"),
    }
}

fn error(addr: &str, reason: &str, message: &str) -> Value {
    Value::Data {
        name: crate::std_origin::name("net", "NetError"),
        fields: vec![
            ("addr".into(), Value::Str(addr.into())),
            (
                "reason".into(),
                Value::Data {
                    name: reason.into(),
                    fields: Vec::new(),
                },
            ),
            ("message".into(), Value::Str(message.into())),
        ],
    }
}

pub(super) fn show_error(fields: &[(super::Sym, Value)]) -> String {
    format!("{}: {}", text(&fields[0].1), text(&fields[2].1))
}

fn split(addr: &str) -> Option<(&str, u32)> {
    let (host, port) = addr.rsplit_once(':')?;
    let port = port.parse().ok().filter(|p| *p <= u16::MAX as u32)?;
    Some((host, port))
}

/// Whether a `net.only` pattern, an exact `host:port` or `host:*`, grants `addr`.
fn grants(patterns: &Value, addr: &str) -> bool {
    let Value::List(ps) = patterns else {
        unreachable!("a list of patterns")
    };
    ps.iter().any(|p| {
        let p = text(p);
        p == addr
            || p.strip_suffix(":*")
                .is_some_and(|h| addr.rsplit_once(':').is_some_and(|(a, _)| a == h))
    })
}

/// The `mem_net` network under handler `h`, after every `net.only` layer granted `addr`.
fn network(h: &Value, addr: &str, listen: bool) -> R<Result<usize, Value>> {
    match h {
        Value::Data { name, fields } if name == "OnlyNet" => {
            let k = if listen { 2 } else { 1 };
            if grants(&fields[k].1, addr) {
                network(&fields[0].1, addr, listen)
            } else {
                Ok(Err(error(addr, "NotGranted", "not granted by net.only")))
            }
        }
        Value::Net(HandleKind::Network, id) => Ok(Ok(*id)),
        _ => unsupported("the os `net` handler in the interpreter"),
    }
}

fn listen(it: &mut Interp, h: &Value, addr: &str) -> R<Result<Value, Value>> {
    let n = match network(h, addr, true)? {
        Ok(n) => n,
        Err(e) => return Ok(Err(e)),
    };
    let Some((host, port)) = split(addr) else {
        return Ok(Err(error(addr, "OsError", "not a host:port address")));
    };
    let net = &mut it.net.nets[n];
    let addr = if port == 0 {
        net.next_port += 1;
        format!("{host}:{}", net.next_port - 1)
    } else {
        addr.to_owned()
    };
    if net.bound.contains_key(&addr) {
        return Ok(Err(error(&addr, "AddrInUse", "address in use")));
    }
    let l = it.net.listeners.len();
    net.bound.insert(addr.clone(), l);
    it.net.listeners.push(Listener {
        addr,
        queued: VecDeque::new(),
    });
    Ok(Ok(handle(LISTENER, l)))
}

fn connect(it: &mut Interp, h: &Value, addr: &str) -> R<Result<Value, Value>> {
    let n = match network(h, addr, false)? {
        Ok(n) => n,
        Err(e) => return Ok(Err(e)),
    };
    let net = &mut it.net.nets[n];
    let Some(&l) = net.bound.get(addr) else {
        return Ok(Err(error(addr, "Refused", "connection refused")));
    };
    let local = format!("127.0.0.1:{}", net.next_port);
    net.next_port += 1;
    let (c, s) = (it.net.streams.len(), it.net.streams.len() + 1);
    let stream = |local: &str, peer_addr: &str, peer| Stream {
        local: local.into(),
        peer_addr: peer_addr.into(),
        peer,
        inbox: VecDeque::new(),
        closed: false,
    };
    it.net.streams.push(stream(&local, addr, s));
    it.net.streams.push(stream(addr, &local, c));
    it.net.listeners[l].queued.push_back(s);
    Ok(Ok(handle(STREAM, c)))
}

/// Branches run one after another here, so a wait nothing has ended yet never ends: it fails at
/// the deadline or at the grace end of a drain (9.4), and with neither the run stops.
fn blocked(it: &mut Interp, op: &str) -> R<Result<Value, Value>> {
    match cut_wait(it)? {
        Some(t) => Ok(Err(t)),
        None => unsupported(format!(
            "`{op}` waiting on another task, in the interpreter"
        )),
    }
}

/// An operation that may wait: in a cancelled task it fails `Cancelled` and does nothing (9.4).
fn waits(
    it: &mut Interp,
    f: impl FnOnce(&mut Interp) -> R<Result<Value, Value>>,
) -> R<Result<Value, Value>> {
    match cancelled(it, Op::Point)? {
        Some(e) => Ok(Err(e)),
        None => f(it),
    }
}

/// The next queued connection of listener `l`. A draining scope takes no new one in (R1632).
fn accept(it: &mut Interp, l: usize) -> R<Result<Value, Value>> {
    if draining(it, it.scope)? {
        return Ok(Err(std_failure("error", "Draining")));
    }
    match it.net.listeners[l].queued.pop_front() {
        Some(s) => Ok(Ok(handle(STREAM, s))),
        None => blocked(it, "accept"),
    }
}

fn send(it: &mut Interp, s: usize, b: &[u8]) -> Result<Value, Value> {
    let peer = it.net.streams[s].peer;
    if it.net.streams[s].closed || it.net.streams[peer].closed {
        return Err(error(
            &it.net.streams[s].peer_addr,
            "Closed",
            "connection closed",
        ));
    }
    it.net.streams[peer].inbox.extend(b);
    Ok(Value::Unit)
}

fn recv(it: &mut Interp, s: usize, max: i128) -> R<Result<Value, Value>> {
    let peer = it.net.streams[s].peer;
    let peer_closed = it.net.streams[peer].closed;
    let st = &mut it.net.streams[s];
    if st.closed {
        return Ok(Err(error(&st.peer_addr, "Closed", "connection closed")));
    }
    if st.inbox.is_empty() {
        return if peer_closed {
            Ok(Ok(Value::Bytes(Vec::new().into())))
        } else {
            blocked(it, "recv")
        };
    }
    let n = st.inbox.len().min(max.max(0) as usize);
    let b: Vec<u8> = st.inbox.drain(..n).collect();
    Ok(Ok(Value::Bytes(b.into())))
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_MEM_NET,
        Bind::Cap(|it, _| {
            it.net.nets.push(Network {
                bound: HashMap::new(),
                next_port: FIRST_PORT,
            });
            Ok(handle(HandleKind::Network, it.net.nets.len() - 1))
        }),
    ),
    (
        STD_NET_ONLY,
        Bind::Plain(|a| match a {
            [h, connect, listen] => Ok(crate::record::host(
                "OnlyNet",
                vec![
                    ("inner".into(), h.clone()),
                    ("connect".into(), connect.clone()),
                    ("listen".into(), listen.clone()),
                ],
            )),
            _ => bad_args(STD_NET_ONLY),
        }),
    ),
    (
        STD_NET_TCP_LISTEN,
        Bind::CapFallible(|it, a| match a {
            [h, addr] => listen(it, h, text(addr)),
            _ => bad_args(STD_NET_TCP_LISTEN),
        }),
    ),
    (
        STD_NET_TCP_CONNECT,
        Bind::CapFallible(|it, a| match a {
            [h, addr] => waits(it, |it| connect(it, h, text(addr))),
            _ => bad_args(STD_NET_TCP_CONNECT),
        }),
    ),
    (
        STD_NET_LISTENER_ACCEPT,
        Bind::CapFallible(|it, a| {
            let l = index(&a[0], LISTENER)?;
            waits(it, |it| accept(it, l))
        }),
    ),
    (
        STD_NET_LISTENER_ADDR,
        Bind::Cap(|it, a| {
            Ok(Value::Str(
                it.net.listeners[index(&a[0], LISTENER)?]
                    .addr
                    .as_str()
                    .into(),
            ))
        }),
    ),
    (
        STD_NET_STREAM_SEND,
        Bind::CapFallible(|it, a| match a {
            [s, Value::Bytes(b)] => {
                let s = index(s, STREAM)?;
                waits(it, |it| Ok(send(it, s, b)))
            }
            _ => bad_args(STD_NET_STREAM_SEND),
        }),
    ),
    (
        STD_NET_STREAM_RECV,
        Bind::CapFallible(|it, a| match a {
            [s, Value::Int(max)] => {
                let s = index(s, STREAM)?;
                waits(it, |it| recv(it, s, *max))
            }
            _ => bad_args(STD_NET_STREAM_RECV),
        }),
    ),
    (
        STD_NET_STREAM_CLOSE,
        Bind::Cap(|it, a| {
            it.net.streams[index(&a[0], STREAM)?].closed = true;
            Ok(Value::Unit)
        }),
    ),
    (
        STD_NET_STREAM_LOCAL,
        Bind::Cap(|it, a| {
            Ok(Value::Str(
                it.net.streams[index(&a[0], STREAM)?].local.as_str().into(),
            ))
        }),
    ),
    (
        STD_NET_STREAM_PEER,
        Bind::Cap(|it, a| {
            Ok(Value::Str(
                it.net.streams[index(&a[0], STREAM)?]
                    .peer_addr
                    .as_str()
                    .into(),
            ))
        }),
    ),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recorded_identity_cannot_select_a_live_stream() {
        let v = handle(STREAM, 0);
        assert_eq!(index(&v, STREAM).unwrap(), 0);
        assert!(index(&v, LISTENER).is_err());
        assert!(index(&crate::data(STREAM.name(), "id", Value::Int(0)), STREAM).is_err());
    }
}
