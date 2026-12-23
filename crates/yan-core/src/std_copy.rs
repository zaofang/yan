//! The path of a std type copied into a module that declares a type of the same name (17.2,
//! R1274, #4110). A std item's signature and fields resolve their type names in std, so where a
//! module declares its own `EncodingError` and calls `chr`, elaboration copies std's in as
//! `std.encoding.EncodingError`, a path no module item can take, and the bare name stays the
//! module's. A std type the module does not shadow keeps its bare name.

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

/// The type path a Yan Agent or Yan module writes for Core type path `path`: a std copy is named
/// through its std module, `encoding.EncodingError` (R1274), and any other path is itself.
pub fn written(path: &[String]) -> Vec<String> {
    let joined = path.join(".");
    match joined.strip_prefix("std.").filter(|r| r.contains('.')) {
        Some(rest) => rest.split('.').map(str::to_owned).collect(),
        None => path.to_vec(),
    }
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
        assert_eq!(super::written(&parsed), agent);
        assert_eq!(super::written(&["Foo".to_owned()]), ["Foo"]);
        let ctor = [super::path("math", "Round"), "Up".to_owned()];
        assert_eq!(super::variant_written(&ctor), ["math", "Up"]);
        let own = ["Round".to_owned(), "Up".to_owned()];
        assert_eq!(super::variant_written(&own), own);
    }
}
