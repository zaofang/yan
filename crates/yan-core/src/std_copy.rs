//! The path of a std type copied into a module that declares a type of the same name (17.2,
//! R1274, #4110). A std item's signature and fields resolve their type names in std, so where a
//! module declares its own `EncodingError` and calls `chr`, elaboration copies std's in as
//! `std.encoding.EncodingError`, a path no module item can take, and the bare name stays the
//! module's. A std type the module does not shadow keeps its bare name.
//!
//! A built-in std type ([`BUILT_IN`]) has no declaration to copy, but a std item that names one
//! beside a module's own type of its name names it the same way: Yan Core spells
//! a std `ZonedDateTime`'s `zone` as `std.time.TimeZone` where the module declares its own
//! `TimeZone` (R1498, #4189), and the native backends lay that path out as the built-in.

/// The built-in std types a module may declare a type of the name of, by Yan Core name, each
/// with the std module that declares it: those the native backends lay out with no declaration
/// of the program, which a std item's signature or field, a literal or elaboration may name
/// (17.2, R1498). The time types, `Command` and `Secret` are laid out as records; `Str`, `CStr`
/// and `Unit` are Yan Core's own type words (3.5), the types of the string and unit literals,
/// named through the std module that documents them (RFC 0234 D1).
pub const BUILT_IN: [(&str, &str); 13] = [
    ("Duration", "time"),
    ("Instant", "time"),
    ("MonoInstant", "time"),
    ("PlainDate", "time"),
    ("PlainTime", "time"),
    ("PlainDateTime", "time"),
    ("Period", "time"),
    ("TimeZone", "time"),
    ("Command", "proc"),
    ("Secret", "env"),
    ("Str", "text"),
    ("CStr", "ffi"),
    ("Unit", "prelude"),
];

/// The std module of built-in std type `name` ([`BUILT_IN`]), by its Yan Core name.
pub fn built_in_module(name: &str) -> Option<&'static str> {
    BUILT_IN.iter().find(|(n, _)| *n == name).map(|(_, m)| *m)
}

/// The built-in std type ([`BUILT_IN`]) that `path` spells by its full path beside a module's
/// own type of its name, `std.time.TimeZone`: its Yan Core name. `None` for any other path.
pub fn built_in(path: &str) -> Option<&'static str> {
    let (module, name) = path.strip_prefix("std.")?.rsplit_once('.')?;
    (BUILT_IN.iter())
        .find(|(n, m)| *n == name && *m == module)
        .map(|(n, _)| *n)
}

/// The Yan Core spelling of built-in std type `name` ([`BUILT_IN`]) in a module where `own` says
/// which bare type names the module declares a record, sum or newtype of: its full path,
/// `std.text.Str`, where the module declares a type of its name, which then hides the bare name
/// (R1274), and `name` everywhere else (R1498, RFC 0234 D1). Any other name is itself.
pub fn spelled(name: &str, own: &dyn Fn(&str) -> bool) -> String {
    match built_in_module(name).filter(|_| own(name)) {
        Some(module) => path(module, name),
        None => name.to_owned(),
    }
}

/// The path of the copy of std type `name` of std module `module`.
pub fn path(module: &str, name: &str) -> String {
    format!("std.{module}.{name}")
}

/// The std type that `path`, the copy of a std type, stands for: its last segment. Any other
/// path is itself. A value of the copy carries the std type's name, as one of the bare std type
/// does.
pub fn bare(path: &str) -> &str {
    match path.strip_prefix("std.").and_then(|r| r.rsplit_once('.')) {
        Some((_, name)) => name,
        None => path,
    }
}

/// Type `t` of a std declaration, which is written in std (R1498), as a module that declares a
/// type of a built-in's name holds it: each bare built-in std type ([`BUILT_IN`]) that `own`
/// says the module declares a record or sum of the name of is spelled by its full path,
/// `std.time.TimeZone` (#4189), as elaboration spells it there.
pub fn in_module(t: &mut crate::ast::Type, own: &dyn Fn(&str) -> bool) {
    use crate::ast::{TArg, Type};
    match t {
        Type::Named(n) => {
            if let [p] = n.path.as_mut_slice() {
                *p = spelled(p, own);
            }
            for a in &mut n.args {
                if let TArg::Type(t) = a {
                    in_module(t, own);
                }
            }
        }
        Type::Tuple(ts) | Type::Union(ts) => ts.iter_mut().for_each(|t| in_module(t, own)),
        Type::Refined { ty, .. } => in_module(ty, own),
        Type::Fn(f) => {
            f.params.iter_mut().for_each(|(_, t)| in_module(t, own));
            in_module(&mut f.ret, own);
            if let Some(e) = &mut f.fail {
                in_module(e, own);
            }
        }
        Type::Dyn(_) => {}
    }
}

/// The type path a Yan Agent or Yan module writes for Core type path `path`: a std copy, one
/// segment ([`read`]), is named through its std module, `encoding.EncodingError` (R1274), and
/// any other path is itself.
pub fn written(path: &[String]) -> Vec<String> {
    match path {
        [one] => match one.strip_prefix("std.").filter(|r| r.contains('.')) {
            Some(rest) => rest.split('.').map(str::to_owned).collect(),
            None => path.to_vec(),
        },
        _ => path.to_vec(),
    }
}

/// Path `path` as the Yan Core parser reads it where a record, sum or newtype name stands (a
/// type, a declaration, a constructor, a pattern or a constant): a std type named by its full
/// path is one segment, `std.encoding.EncodingError`, as elaboration writes it ([`path`]), and
/// a variant after it a second, `std.math.Round` then `Up` (R1498, R1500, #4200). A module's
/// segments are value names and a type's name is a type name (13.1), so the copy's path runs to
/// the first segment after `std.<module>` that begins with a capital. Any other path is itself,
/// as is a call's path, which names a std function through its module (`std.io.print`,
/// `std.arena.Arena`).
pub fn read(mut path: Vec<String>) -> Vec<String> {
    if path.first().is_some_and(|s| s == "std")
        && let Some(end) = (path.iter().enumerate().skip(2))
            .find(|(_, s)| s.starts_with(|c: char| c.is_ascii_uppercase()))
            .map(|(i, _)| i)
    {
        let copy = path.drain(..=end).collect::<Vec<_>>().join(".");
        path.insert(0, copy);
    }
    path
}

/// The constructor path a Yan Agent or Yan module writes for Core constructor path `path`: a
/// variant of a std copy is named through its std module, `math.NearestEven` (R1274, #4125),
/// and any other path is itself.
pub fn variant_written(path: &[String]) -> Vec<String> {
    match path {
        [sum, v] => match sum.strip_prefix("std.").and_then(|r| r.split_once('.')) {
            Some((module, _)) => vec![module.to_owned(), v.clone()],
            None => path.to_vec(),
        },
        _ => path.to_vec(),
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_copy_names_its_std_type() {
        let p = super::path("encoding", "EncodingError");
        assert_eq!(p, "std.encoding.EncodingError");
        assert_eq!(super::bare(&p), "EncodingError");
        assert_eq!(super::bare("EncodingError"), "EncodingError");
        assert_eq!(super::bare("util.EncodingError"), "util.EncodingError");
        let agent = ["encoding".to_owned(), "EncodingError".to_owned()];
        assert_eq!(super::written(std::slice::from_ref(&p)), agent);
        let parsed: Vec<String> = p.split('.').map(str::to_owned).collect();
        assert_eq!(super::read(parsed.clone()), std::slice::from_ref(&p));
        assert_eq!(super::written(&super::read(parsed)), agent);
        assert_eq!(super::written(&["Foo".to_owned()]), ["Foo"]);
        let ctor = [super::path("math", "Round"), "Up".to_owned()];
        assert_eq!(super::variant_written(&ctor), ["math", "Up"]);
        let own = ["Round".to_owned(), "Up".to_owned()];
        assert_eq!(super::variant_written(&own), own);
    }

    #[test]
    fn the_parser_reads_a_copy_s_path_as_one_segment() {
        let segs = |s: &str| s.split('.').map(str::to_owned).collect::<Vec<_>>();
        let read = |s: &str| super::read(segs(s));
        assert_eq!(
            read("std.encoding.EncodingError"),
            ["std.encoding.EncodingError"]
        );
        assert_eq!(read("std.math.Round.Up"), ["std.math.Round", "Up"]);
        // A std module may have several segments: `std.sync.atomic`'s `Ordering`.
        assert_eq!(
            read("std.sync.atomic.Ordering"),
            ["std.sync.atomic.Ordering"]
        );
        assert_eq!(
            read("std.sync.atomic.Ordering.Relaxed"),
            ["std.sync.atomic.Ordering", "Relaxed"]
        );
        for own in [
            "EncodingError",
            "Round.Up",
            "std.io.print",
            "std",
            "std.Foo",
        ] {
            assert_eq!(read(own), segs(own), "{own}");
        }
        let copy = super::path("encoding", "EncodingError");
        assert_eq!(super::bare(&read(&copy)[0]), "EncodingError");
        assert_eq!(super::written(&segs(&copy)), segs(&copy));
    }

    #[test]
    fn a_built_in_beside_a_module_type_is_named_by_its_full_path() {
        assert_eq!(super::built_in_module("TimeZone"), Some("time"));
        assert_eq!(super::built_in_module("EncodingError"), None);
        let p = super::path("time", "TimeZone");
        assert_eq!(super::built_in(&p), Some("TimeZone"));
        assert_eq!(super::built_in("TimeZone"), None);
        assert_eq!(super::built_in("std.proc.TimeZone"), None);
        assert_eq!(super::built_in("std.time.TimeZoneX"), None);
        assert_eq!(super::built_in("std.env.Secret"), Some("Secret"));
        assert_eq!(super::bare(&p), "TimeZone");
        assert_eq!(
            super::written(std::slice::from_ref(&p)),
            ["time", "TimeZone"]
        );
    }

    #[test]
    fn the_type_words_are_spelled_by_their_full_paths_beside_a_module_s_own_type() {
        let own = |n: &str| matches!(n, "Str" | "CStr" | "Unit" | "Point");
        let none = |_: &str| false;
        for (word, path) in [
            ("Str", "std.text.Str"),
            ("CStr", "std.ffi.CStr"),
            ("Unit", "std.prelude.Unit"),
            ("TimeZone", "TimeZone"),
        ] {
            assert_eq!(super::spelled(word, &own), path);
            assert_eq!(super::spelled(word, &none), word);
            assert_eq!(super::built_in(path), (path != word).then_some(word));
        }
        assert_eq!(super::spelled("Point", &own), "Point");
        let segs = |s: &str| s.split('.').map(str::to_owned).collect::<Vec<_>>();
        assert_eq!(super::read(segs("std.prelude.Unit")), ["std.prelude.Unit"]);
        let mut t = crate::parse_type("Map[Str, List[Unit]]").unwrap();
        super::in_module(&mut t, &own);
        assert_eq!(
            crate::type_text(&t).to_string(),
            "Map[std.text.Str, List[std.prelude.Unit]]"
        );
    }
}
