//! `env` handlers and zones for native code: handler 0 is the host environment; `fake_env` and
//! `env.only` register entries and return their index (RFC 0019 D6). A `TimeZone` is its interned
//! ID, so equal zones are equal words (R600).

use crate::abi::{List, str_block};
use crate::map::{Map, yan_rt_map_push};
use crate::os::HashMap;
use crate::os::Mutex;
#[allow(unused_imports)]
use crate::os::prelude::*;

enum Env {
    Host,
    Fake {
        args: Vec<String>,
        vars: Vec<(String, String)>,
        zone: i64,
    },
    Only {
        inner: u64,
        vars: Vec<String>,
    },
}

/// The arguments a host that runs a program in-process hands it; a standalone binary has none set
/// and reads its own.
static PROGRAM_ARGS: crate::os::OnceLock<Vec<String>> = crate::os::OnceLock::new();

/// Sets the arguments `env.args()` returns on the host handler.
pub fn set_program_args(args: Vec<String>) {
    let _ = PROGRAM_ARGS.set(args);
}

static ENVS: Mutex<Vec<Env>> = Mutex::new(Vec::new());
static ZONES: Mutex<Option<HashMap<String, i64>>> = Mutex::new(None);

/// Set in the word of a handler that is no entry of the table but the address of one that its maker owns.
const OWNED: u64 = 1 << 63;

/// An `env.only(vars)` over the host's `env` that lives as long as this does: what a `yan_world` grants
/// (`crate::world`).
pub struct Granted(Box<Env>);

impl Granted {
    pub fn new(vars: Vec<String>) -> Granted {
        Granted(Box::new(Env::Only { inner: 0, vars }))
    }

    /// The handler, for as long as `self` is not dropped.
    pub fn handler(&self) -> u64 {
        core::ptr::from_ref(&*self.0).expose_provenance() as u64 | OWNED
    }
}

/// Handler `h` of the table `e`, or the one that its word is the address of.
fn at(e: &[Env], h: u64) -> Option<&Env> {
    if h & OWNED != 0 {
        // SAFETY: the word is of a `Granted`, which C frees only when no call uses it.
        return Some(unsafe { &*core::ptr::with_exposed_provenance::<Env>((h & !OWNED) as usize) });
    }
    e.get(h as usize)
}

fn with_envs<T>(f: impl FnOnce(&mut Vec<Env>) -> T) -> T {
    let mut e = ENVS.lock().expect("env table");
    if e.is_empty() {
        e.push(Env::Host);
    }
    f(&mut e)
}

fn offset_text(mins: i64) -> String {
    format!(
        "{}{:02}:{:02}",
        if mins < 0 { '-' } else { '+' },
        mins.abs() / 60,
        mins.abs() % 60
    )
}

/// `+HH:MM`, in minutes.
fn offset(id: &str) -> Option<i64> {
    let b = id.as_bytes();
    let digits = |s: &[u8]| {
        (s.len() == 2 && s.iter().all(u8::is_ascii_digit))
            .then(|| i64::from((s[0] - b'0') * 10 + (s[1] - b'0')))
    };
    if b.len() != 6 || b[3] != b':' {
        return None;
    }
    let (h, m) = (digits(&b[1..3])?, digits(&b[4..6])?);
    if h > 23 || m > 59 {
        return None;
    }
    Some(if b[0] == b'-' { -1 } else { 1 } * (h * 60 + m))
}

/// `id` names an IANA zone of the bundled tzdb: the compile-time check of a literal zone ID
/// (E540, R600) and the run-time lookup read the same database.
pub fn iana_zone(id: &str) -> bool {
    jiff::tz::TimeZone::get(id).is_ok()
}

/// The canonical ID of `id` (`UTC`, a fixed `+HH:MM` or an IANA zone of the bundled tzdb).
fn canonical(id: &str) -> Option<String> {
    if id == "UTC" {
        return Some(id.to_owned());
    }
    if id.starts_with(['+', '-']) {
        return offset(id).map(offset_text);
    }
    let tz = jiff::tz::TimeZone::get(id).ok()?;
    Some(tz.iana_name().unwrap_or(id).to_owned())
}

/// The interned zone word of `id`, or `None` when it names no zone.
pub fn intern(id: &str) -> Option<i64> {
    let id = canonical(id)?;
    let mut z = ZONES.lock().expect("zone table");
    let z = z.get_or_insert_with(HashMap::new);
    Some(
        *z.entry(id.clone())
            .or_insert_with(|| Box::into_raw(Box::new(id)) as i64),
    )
}

/// The interned zone of `id`, or 0 when there is none.
///
/// # Safety
/// `id` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_zone_lookup(id: *const String) -> i64 {
    // SAFETY: the caller's contract.
    intern(unsafe { &*id }).unwrap_or(0)
}

/// The ID text of an interned zone.
pub fn zone_id(z: i64) -> String {
    // SAFETY: zones are leaked `String`s made by `intern`.
    unsafe { &*(z as *const String) }.clone()
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_zone_id(z: i64) -> *mut String {
    str_block(&zone_id(z))
}

fn strings(l: *const List) -> Vec<String> {
    // SAFETY: the caller's contract; each element is a `Str` block.
    unsafe { &*l }
        .slots()
        .iter()
        .map(|&w| unsafe { (*(w as *const String)).clone() })
        .collect()
}

/// A `fake_env` handler with `vars` sorted by name.
pub fn fake(args: Vec<String>, mut vars: Vec<(String, String)>, zone: i64) -> u64 {
    vars.sort();
    with_envs(|e| {
        e.push(Env::Fake { args, vars, zone });
        e.len() as u64 - 1
    })
}

/// `fake_env(args, vars, zone)`, whose arguments the caller still owns.
///
/// # Safety
/// `args` is a `list[str]` block and `vars` a `dict[str, str]` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_env_fake(args: *const List, vars: *const Map, zone: i64) -> u64 {
    // SAFETY: the caller's contract; entries are two `Str` blocks.
    let vars = unsafe { &*vars }
        .slots()
        .chunks(2)
        .map(|e| unsafe {
            (
                (*(e[0] as *const String)).clone(),
                (*(e[1] as *const String)).clone(),
            )
        })
        .collect();
    fake(strings(args), vars, zone)
}

/// `env.only(vars)` over handler `h`.
pub fn only(h: u64, vars: Vec<String>) -> u64 {
    with_envs(|e| {
        e.push(Env::Only { inner: h, vars });
        e.len() as u64 - 1
    })
}

/// `env.only(vars)` over handler `h`.
///
/// # Safety
/// `vars` is a `list[str]` block the caller still owns.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_env_only(h: u64, vars: *const List) -> u64 {
    only(h, strings(vars))
}

/// The handler `env.only` derived handler `h` from, if it was.
pub fn parent(h: u64) -> Option<u64> {
    with_envs(|e| match at(e, h)? {
        Env::Only { inner, .. } => Some(*inner),
        _ => None,
    })
}

fn granted(e: &[Env], h: u64, name: &str) -> bool {
    match at(e, h).expect("a handler") {
        Env::Only { inner, vars } => vars.iter().any(|v| v == name) && granted(e, *inner, name),
        _ => true,
    }
}

fn base(e: &[Env], h: u64) -> &Env {
    match at(e, h).expect("a handler") {
        Env::Only { inner, .. } => base(e, *inner),
        b => b,
    }
}

fn str_list(xs: impl Iterator<Item = String>) -> *mut List {
    let blocks = xs.map(|s| str_block(&s) as u64).collect();
    crate::abi::leak_list(List::images(1, blocks))
}

/// The arguments of handler `h`.
pub fn args(h: u64) -> Vec<String> {
    with_envs(|e| match base(e, h) {
        Env::Fake { args, .. } => args.clone(),
        _ => PROGRAM_ARGS.get().cloned().unwrap_or_else(crate::os::args),
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_env_args(h: u64) -> *mut List {
    str_list(args(h).into_iter())
}

/// The variable `name`, or `None` when it is unset or not granted.
pub fn var(h: u64, name: &str) -> Option<String> {
    with_envs(|e| {
        if !granted(e, h, name) {
            return None;
        }
        match base(e, h) {
            Env::Fake { vars, .. } => vars.iter().find(|(k, _)| k == name).map(|(_, v)| v.clone()),
            _ => crate::os::var(name),
        }
    })
}

/// The variable `name`, or null when it is unset or not granted.
///
/// # Safety
/// `name` is a `Str` block.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn yan_rt_env_var(h: u64, name: *const String) -> *mut String {
    // SAFETY: the caller's contract.
    var(h, unsafe { &*name }).map_or(core::ptr::null_mut(), |v| str_block(&v))
}

/// The granted variables of handler `h`, sorted by name.
pub fn vars(h: u64) -> Vec<(String, String)> {
    with_envs(|e| {
        let mut vs: Vec<(String, String)> = match base(e, h) {
            Env::Fake { vars, .. } => vars.clone(),
            _ => {
                let mut vs = crate::os::vars();
                vs.sort();
                vs
            }
        };
        vs.retain(|(k, _)| granted(e, h, k));
        vs
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_env_vars(h: u64) -> *mut Map {
    let m = Map::new("s", 1, 1);
    for (k, v) in vars(h) {
        let key = [str_block(&k) as u64];
        // SAFETY: `m` is fresh and keys are distinct; the value slot is valid until the next push.
        unsafe { *yan_rt_map_push(m, key.as_ptr()) = str_block(&v) as u64 };
    }
    m
}

/// `TZ`, then the zone `/etc/localtime` links to, then UTC (R603).
fn host_zone() -> i64 {
    let tz = crate::os::var("TZ");
    let link = crate::os::zone();
    tz.as_deref()
        .map(|t| t.trim_start_matches(':'))
        .into_iter()
        .chain(link.as_deref())
        .find_map(intern)
        .or_else(|| intern("UTC"))
        .expect("UTC")
}

/// The local zone of handler `h`.
pub fn zone(h: u64) -> i64 {
    match with_envs(|e| match base(e, h) {
        Env::Fake { zone, .. } => Some(*zone),
        _ => None,
    }) {
        Some(z) => z,
        None => host_zone(),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_env_zone(h: u64) -> i64 {
    zone(h)
}

/// `proc.run` with no `fake_proc` handler would spawn on the host, which native code does not
/// do: the interpreter confines the child by the entry ceiling.
#[unsafe(no_mangle)]
pub extern "C" fn yan_rt_proc_ambient() {
    crate::actor::unsupported("`proc.run` on the host");
}
