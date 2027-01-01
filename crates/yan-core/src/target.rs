//! The target descriptions (RFC 0083 D4): one data file for each target.

use std::collections::BTreeMap;
use std::sync::{LazyLock, OnceLock};

use serde::Deserialize;

use crate::ast::{Named, TArg, Type};

const HOST: &str = include_str!("../target/host.toml");
const WASM32: &str = include_str!("../target/wasm32.toml");
const THUMBV6M: &str = include_str!("../target/thumbv6m.toml");

/// The descriptions, the host's first. One that names a machine without an operating system is
/// there a second time for it, as `<name>-freestanding`.
static TARGETS: LazyLock<Vec<Target>> = LazyLock::new(|| {
    let mut out = Vec::new();
    for src in [HOST, WASM32, THUMBV6M] {
        let mut t = Target::parse(src).expect("a target description");
        let bare = t.freestanding.take().map(|bare| Target {
            name: format!("{}-freestanding", t.name),
            freestanding: Some(bare),
            ..t.clone()
        });
        out.push(t);
        out.extend(bare);
    }
    out
});

/// What [`Target::select`] chose.
static SELECTED: OnceLock<&'static Target> = OnceLock::new();

/// A machine without an operating system.
#[derive(Debug, Clone, Deserialize)]
pub struct Bare {
    /// LLVM's name for it.
    pub llvm: String,
    /// Whether a program can ask it for more memory, which `Global` then gives (5.5).
    pub memory_grows: bool,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Target {
    pub name: String,
    pub endian: String,
    pub pointer_size: u32,
    pub pointer_align: u32,
    pub addr_bits: u32,
    /// The widest value the CPU loads and stores whole, in bytes (6.2).
    pub atomic_access: u32,
    /// The widest value it reads, changes and writes in one step, in bytes: 0 without
    /// compare-and-swap (R325).
    pub atomic_update: u32,
    /// For a machine without an operating system, what programs for platform `freestanding` (17.1)
    /// find there.
    #[serde(default)]
    pub freestanding: Option<Bare>,
    /// C type name to the Yan scalar it stands for.
    pub c: BTreeMap<String, String>,
}

impl Target {
    /// Parses a description and rejects a target Yan 0.1.0 does not support.
    pub fn parse(src: &str) -> Result<Target, String> {
        let t: Target = toml::from_str(src).map_err(|e| format!("target description: {e}"))?;
        if t.endian != "little" {
            return Err(yan_diag::message(
                "target.not_little_endian",
                &[
                    ("name", &t.name.to_string()),
                    ("endian", &t.endian.to_string()),
                ],
            ));
        }
        Ok(t)
    }

    /// The host entry.
    pub fn host() -> &'static Target {
        &TARGETS[0]
    }

    /// The entry `name`.
    pub fn named(name: &str) -> Option<&'static Target> {
        TARGETS.iter().find(|t| t.name == name)
    }

    pub fn names() -> impl Iterator<Item = &'static str> {
        TARGETS.iter().map(|t| t.name.as_str())
    }

    /// Makes `self` the target of everything this process compiles. The driver calls it before it
    /// compiles anything, and once: what is compiled is not kept for another target.
    pub fn select(&'static self) {
        let chosen = SELECTED.get_or_init(|| self);
        assert!(std::ptr::eq(*chosen, self), "one process, one target");
    }

    /// The target this process compiles for: the host, unless the driver selected another.
    pub fn current() -> &'static Target {
        SELECTED.get().copied().unwrap_or_else(Target::host)
    }

    pub fn is_host(&self) -> bool {
        std::ptr::eq(self, Target::host())
    }

    /// The Yan scalar a C type of `core.ffi` stands for.
    pub fn c_scalar(&self, name: &str) -> Option<&str> {
        self.c.get(name).map(String::as_str)
    }

    /// The fixed-width unsigned integer `Addr` is here, the target's address width (3.2): `u64`
    /// on the 64-bit targets. The elaborator spells `Addr` so in Yan Core (#4585).
    pub fn addr_word(&self) -> &'static str {
        match self.addr_bits {
            16 => "u16",
            32 => "u32",
            64 => "u64",
            b => panic!("target `{}`: no fixed-width integer is {b} bits", self.name),
        }
    }

    /// `t` with every `Addr` in it read as [`Self::addr_word`], as the elaborator spells it.
    pub fn addr_as_word(&self, t: &mut Type) {
        let word = Type::Named(Named {
            path: vec![self.addr_word().to_owned()],
            args: Vec::new(),
        });
        let env = crate::subst::Env::from([("Addr".to_owned(), TArg::Type(word))]);
        crate::subst::ty(t, &env, &mut |_| {});
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn host_entry_parses() {
        let t = Target::host();
        assert_eq!((t.pointer_size, t.addr_bits), (8, 64));
        assert_eq!(t.c_scalar("c_long"), Some("int"));
        assert_eq!(t.c_scalar("nope"), None);
    }

    /// Armv6-M has `ldr` and `str` of a word and no `ldrex` (R1623).
    #[test]
    fn thumbv6m_has_no_compare_and_swap() {
        let t = Target::named("thumbv6m").unwrap();
        assert_eq!((t.atomic_access, t.atomic_update), (4, 0));
        assert_eq!(Target::host().atomic_update, 16);
        assert!(t.c.keys().eq(Target::host().c.keys()));
    }

    #[test]
    fn wasm32_has_32_bit_addresses() {
        let t = Target::named("wasm32").unwrap();
        assert_eq!(
            (t.pointer_size, t.pointer_align, t.addr_word()),
            (4, 4, "u32")
        );
        assert_eq!(t.c_scalar("c_long"), Some("i32"));
        assert!(t.c.keys().eq(Target::host().c.keys()));
        assert!(!t.is_host() && Target::current().is_host());
        assert!(t.freestanding.is_none());
    }

    #[test]
    fn wasm32_freestanding_lies_as_wasm32() {
        let t = Target::named("wasm32-freestanding").unwrap();
        assert_eq!((t.pointer_size, t.addr_bits), (4, 32));
        assert!(t.freestanding.as_ref().is_some_and(|b| b.memory_grows));
        assert!(Target::named("host-freestanding").is_none());
    }

    #[test]
    fn big_endian_is_refused() {
        let src = HOST.replace("endian = \"little\"", "endian = \"big\"");
        assert!(Target::parse(&src).unwrap_err().contains("little-endian"));
    }
}
