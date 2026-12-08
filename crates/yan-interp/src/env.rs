//! std.env: the host environment, the `fake_env` test handler and `Secret` (RFC 0019 D6, D7).

use std::rc::Rc;

use yan_std::registry::{Id, id::*};

use super::bind::{Bind, bad_args};
use super::native::opt;
use super::{Key, R, Value, civil, unsupported};

pub(crate) const HOST: &str = "#host.env";
const FAKE: &str = "#FakeEnv";
const ONLY: &str = "#OnlyEnv";

/// The handler `fake_env(args, vars, zone)`; the default `env` handler under `yan test`.
pub(crate) fn fake(args: Value, vars: Value, zone: Value) -> Value {
    Value::Data {
        name: FAKE.into(),
        fields: vec![
            ("args".into(), args),
            ("vars".into(), vars),
            ("zone".into(), zone),
        ],
    }
}

pub(crate) fn test_default() -> Value {
    fake(
        Value::List(Vec::new()),
        Value::Dict(Default::default()),
        civil::utc(),
    )
}

enum Base<'a> {
    Host,
    Fake(&'a Value, &'a Value, &'a Value),
}

/// Resolve only handlers made by the runtime or supplied by the platform.
fn base(h: &Value) -> R<Base<'_>> {
    match h {
        Value::Cap(n) if n == HOST => Ok(Base::Host),
        Value::Data { name, fields } if name == ONLY => {
            if let [(_, inner), (_, Value::List(_))] = &fields[..] {
                return base(inner);
            }
            unsupported("invalid `env` handler")
        }
        Value::Data { name, fields } if name == FAKE => {
            if let [(_, args), (_, vars), (_, zone)] = &fields[..] {
                return Ok(Base::Fake(args, vars, zone));
            }
            unsupported("invalid `env` handler")
        }
        _ => unsupported("invalid `env` handler"),
    }
}

/// Every `env.only` wrapper of the validated handler grants variable `name`.
fn granted(h: &Value, name: &str) -> bool {
    match h {
        Value::Data { name: n, fields } if n == ONLY => {
            matches!(&fields[1].1, Value::List(vs) if vs.iter().any(|v| matches!(v, Value::Str(s) if &**s == name)))
                && granted(&fields[0].1, name)
        }
        _ => true,
    }
}

fn str_list(xs: impl Iterator<Item = String>) -> Value {
    Value::List(xs.map(|s| Value::Str(s.into())).collect())
}

fn var(h: &Value, name: &str) -> R<Option<Value>> {
    let base = base(h)?;
    if !granted(h, name) {
        return Ok(None);
    }
    Ok(match base {
        Base::Fake(_, Value::Dict(d), _) => d.get(&Key(Value::Str(name.into()))).cloned(),
        Base::Fake(..) => return unsupported("invalid `env` handler"),
        Base::Host => std::env::var(name).ok().map(|s| Value::Str(s.into())),
    })
}

/// `TZ`, then the zone `/etc/localtime` links to, then UTC (R603).
fn host_zone() -> Value {
    let tz = std::env::var("TZ").ok();
    let link = std::fs::read_link("/etc/localtime").ok().and_then(|p| {
        let s = p.to_str()?.to_owned();
        Some(s.split_once("zoneinfo/")?.1.to_owned())
    });
    tz.as_deref()
        .map(|t| t.trim_start_matches(':'))
        .into_iter()
        .chain(link.as_deref())
        .find_map(civil::lookup)
        .unwrap_or_else(civil::utc)
}

pub(super) static BINDS: &[(Id, Bind)] = &[
    (
        STD_TEST_FAKE_ENV,
        Bind::Plain(|a| match a {
            [args, vars, zone] => Ok(fake(args.clone(), vars.clone(), zone.clone())),
            _ => bad_args(STD_TEST_FAKE_ENV),
        }),
    ),
    (
        STD_ENV_ARGS,
        Bind::Cap(|it, a| {
            Ok(match base(&a[0])? {
                Base::Fake(args, ..) => args.clone(),
                Base::Host => str_list(it.args.iter().cloned()),
            })
        }),
    ),
    (
        STD_ENV_VAR,
        Bind::Cap(|_, a| match a {
            [h, Value::Str(n)] => Ok(opt(var(h, n)?)),
            _ => bad_args(STD_ENV_VAR),
        }),
    ),
    (
        STD_ENV_SECRET,
        Bind::Cap(|_, a| match a {
            [h, Value::Str(n)] => Ok(opt(var(h, n)?.map(|v| Value::Secret(Rc::new(v))))),
            _ => bad_args(STD_ENV_SECRET),
        }),
    ),
    (
        STD_ENV_VARS,
        Bind::Cap(|_, a| {
            let h = &a[0];
            let mut all = match base(h)? {
                Base::Fake(_, Value::Dict(d), _) => {
                    let mut d = d.clone();
                    d.sort_by(|k1, _, k2, _| match (&k1.0, &k2.0) {
                        (Value::Str(x), Value::Str(y)) => x.cmp(y),
                        _ => std::cmp::Ordering::Equal,
                    });
                    Value::Dict(d)
                }
                Base::Fake(..) => return unsupported("invalid `env` handler"),
                Base::Host => {
                    let mut vs: Vec<(String, String)> = std::env::vars_os()
                        .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
                        .collect();
                    vs.sort();
                    Value::Dict(
                        vs.into_iter()
                            .map(|(k, v)| (Key(Value::Str(k.into())), Value::Str(v.into())))
                            .collect(),
                    )
                }
            };
            if let Value::Dict(d) = &mut all {
                d.retain(|k, _| matches!(&k.0, Value::Str(s) if granted(h, s)));
            }
            Ok(all)
        }),
    ),
    (
        STD_ENV_ONLY,
        Bind::Plain(|a| match a {
            [h, vars] => Ok(Value::Data {
                name: ONLY.into(),
                fields: vec![("inner".into(), h.clone()), ("vars".into(), vars.clone())],
            }),
            _ => bad_args(STD_ENV_ONLY),
        }),
    ),
    (
        STD_ENV_LOCAL_ZONE,
        Bind::Cap(|_, a| {
            Ok(match base(&a[0])? {
                Base::Fake(_, _, zone) => zone.clone(),
                Base::Host => host_zone(),
            })
        }),
    ),
    (
        STD_PRELUDE_SECRET,
        Bind::Plain(|a| match a {
            [v] => Ok(Value::Secret(Rc::new(std::mem::take(v)))),
            _ => bad_args(STD_PRELUDE_SECRET),
        }),
    ),
    (
        STD_ENV_EXPOSE,
        Bind::Plain(|a| match a {
            // A secret replayed from a trace holds only the hash of its content (7.6, 17.4).
            [Value::Secret(v)] => match &**v {
                Value::Str(s) if yan_rt::tracewire::is_redacted(s) => {
                    crate::panic_with("diverged", yan_rt::tracewire::REDACTED_EXPOSE)
                }
                v => Ok(v.clone()),
            },
            _ => bad_args(STD_ENV_EXPOSE),
        }),
    ),
];
