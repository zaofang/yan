//! Names across surfaces (16.1 to 16.3). The projection table gives each built-in type name its
//! spelling in Yan Core, Yan Agent and Yan; surfaces and the elaborator translate through it rather than
//! keeping tables of their own.

pub mod shape;
pub use shape::{
    STD_SPELLED, has_consecutive_capitals, is_type_name, is_value_name, n07_renames,
    normalized_type_name,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Surface {
    Yir,
    Yag,
    Yn,
}

/// One row of the 16.3 table for a type name, with the number of type arguments it takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeName {
    pub yir: &'static str,
    pub yag: &'static str,
    pub yn: &'static str,
    pub arity: usize,
}

impl TypeName {
    pub fn get(&self, s: Surface) -> &'static str {
        match s {
            Surface::Yir => self.yir,
            Surface::Yag => self.yag,
            Surface::Yn => self.yn,
        }
    }
}

const fn row(yir: &'static str, yag: &'static str, yn: &'static str, arity: usize) -> TypeName {
    TypeName {
        yir,
        yag,
        yn,
        arity,
    }
}

/// Built-in type names that differ between surfaces (16.3), generated from `names.toml`.
pub const TYPES: &[TypeName] = generated::TYPES;

mod generated {
    use super::TypeName;
    include!(concat!(env!("OUT_DIR"), "/names.rs"));
}

/// The table row a surface spells `name`, if `name` is one of its built-in type names. Yan's
/// `i64` and `f64` are rows too: Yan reads both its spellings.
pub fn type_row(name: &str, s: Surface) -> Option<&'static TypeName> {
    TYPES
        .iter()
        .find(|r| r.get(s) == name)
        .or_else(|| match s {
            Surface::Yn => generated::YN_ALIASES
                .iter()
                .find(|(alias, _)| *alias == name)
                .and_then(|(_, to)| type_row(to, s)),
            _ => None,
        })
        .or_else(|| wide_row(name, s))
}

/// The widest arbitrary-width integer the backends carry in one machine word.
pub const MAX_WIDE: u8 = 63;

/// The row of an arbitrary-width integer (`u3`, `i12`; Yan Agent `uint3`, `int12`), 1 to
/// [`MAX_WIDE`] bits. The table's own widths (8, 16, 32) are rows there, not here.
fn wide_row(name: &str, s: Surface) -> Option<&'static TypeName> {
    static ROWS: std::sync::Mutex<Vec<&'static TypeName>> = std::sync::Mutex::new(Vec::new());
    let (signed, bits) = match s {
        Surface::Yag => match name.strip_prefix("uint") {
            Some(b) => (false, b),
            None => (true, name.strip_prefix("int")?),
        },
        _ => {
            let (sign, b) = name.split_at_checked(1)?;
            (
                match sign {
                    "u" => false,
                    "i" => true,
                    _ => return None,
                },
                b,
            )
        }
    };
    if bits.starts_with('0') {
        return None;
    }
    let n: u8 = bits
        .parse()
        .ok()
        .filter(|n| (1..=MAX_WIDE).contains(n) && !matches!(n, 8 | 16 | 32))?;
    let mut rows = ROWS.lock().expect("no panic while held");
    let yir = format!("{}{n}", if signed { 'i' } else { 'u' });
    if let Some(r) = rows.iter().find(|r| r.yir == yir) {
        return Some(r);
    }
    let leak = |s: String| -> &'static str { Box::leak(s.into_boxed_str()) };
    let yag = leak(format!("{}int{n}", if signed { "" } else { "u" }));
    let yir = leak(yir);
    let row: &'static TypeName = Box::leak(Box::new(row(yir, yag, yir, 0)));
    rows.push(row);
    Some(row)
}

/// `name`, a built-in type name of surface `from`, as surface `to` spells it.
pub fn type_name(name: &str, from: Surface, to: Surface) -> Option<&'static str> {
    type_row(name, from).map(|r| r.get(to))
}

#[cfg(test)]
mod selftest {
    use super::*;

    #[test]
    fn spellings_are_unique_per_surface() {
        for s in [Surface::Yir, Surface::Yag, Surface::Yn] {
            for (i, a) in TYPES.iter().enumerate() {
                assert!(
                    TYPES[i + 1..].iter().all(|b| a.get(s) != b.get(s)),
                    "{s:?} spells two rows `{}`",
                    a.get(s)
                );
            }
        }
    }

    #[test]
    fn projections() {
        use Surface::*;
        assert_eq!(type_name("sorted_dict", Yag, Yir), Some("SortedMap"));
        assert_eq!(type_name("i64", Yn, Yag), Some("int"));
        assert_eq!(type_name("f32", Yn, Yag), Some("float32"));
        assert_eq!(type_name("str", Yag, Yir), Some("Str"));
        assert_eq!(type_name("Point", Yn, Yag), None);
    }
}
