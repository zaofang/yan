use std::{env, fmt::Write, fs, path::Path};

fn main() {
    println!("cargo:rerun-if-changed=messages.toml");
    let text = fs::read_to_string("messages.toml").unwrap();
    let table: toml::Table = text.parse().unwrap();
    let mut out =
        String::from("pub fn template(key: &str) -> Option<&'static str> {\n    match key {\n");
    for (key, value) in &table {
        let value = value
            .as_str()
            .unwrap_or_else(|| panic!("{key}: template must be a string"));
        check_braces(key, value);
        writeln!(out, "        {key:?} => Some({value:?}),").unwrap();
    }
    out.push_str("        _ => None,\n    }\n}\n");
    let keys: Vec<&String> = table.keys().collect();
    writeln!(out, "#[cfg(test)]\npub const KEYS: &[&str] = &{keys:?};").unwrap();
    fs::write(
        Path::new(&env::var("OUT_DIR").unwrap()).join("messages.rs"),
        out,
    )
    .unwrap();
}

/// Every `{` opens a `{name}` placeholder or is doubled; every `}` closes one or is doubled.
fn check_braces(key: &str, template: &str) {
    let mut rest = template;
    while let Some(i) = rest.find(['{', '}']) {
        let tail = &rest[i..];
        if tail.starts_with("{{") || tail.starts_with("}}") {
            rest = &tail[2..];
            continue;
        }
        let close = tail
            .find('}')
            .filter(|_| tail.starts_with('{'))
            .unwrap_or_else(|| panic!("{key}: unbalanced brace"));
        let name = &tail[1..close];
        assert!(
            name.starts_with(|c: char| c.is_ascii_lowercase())
                && name
                    .chars()
                    .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_'),
            "{key}: placeholder `{{{name}}}` is not a lowercase name"
        );
        rest = &tail[close + 1..];
    }
}
