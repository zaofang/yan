use std::{env, fmt::Write, fs, path::Path};

fn main() {
    println!("cargo:rerun-if-changed=names.toml");
    let table: toml::Table = fs::read_to_string("names.toml").unwrap().parse().unwrap();
    let mut out = String::from("pub const TYPES: &[TypeName] = &[\n");
    for row in table["types"].as_array().expect("types is an array") {
        let field = |k: &str| {
            row[k]
                .as_str()
                .unwrap_or_else(|| panic!("{row}: {k} must be a string"))
        };
        let arity = row["arity"].as_integer().expect("arity is an integer");
        writeln!(
            out,
            "    TypeName {{ yir: {:?}, yag: {:?}, yn: {:?}, arity: {arity} }},",
            field("yir"),
            field("yag"),
            field("yn")
        )
        .unwrap();
    }
    out.push_str("];\npub const YN_ALIASES: &[(&str, &str)] = &[\n");
    for (alias, to) in table["yn_aliases"]
        .as_table()
        .expect("yn_aliases is a table")
    {
        writeln!(
            out,
            "    ({alias:?}, {:?}),",
            to.as_str().expect("alias target is a string")
        )
        .unwrap();
    }
    out.push_str("];\n");
    fs::write(
        Path::new(&env::var("OUT_DIR").unwrap()).join("names.rs"),
        out,
    )
    .unwrap();
}
