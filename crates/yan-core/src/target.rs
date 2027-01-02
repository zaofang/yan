//! The target descriptions (RFC 0083 D4): one data file for each target.

use std::collections::BTreeMap;
use std::sync::{LazyLock, OnceLock};

use serde::Deserialize;

use crate::ast::{Named, TArg, Type};

const SOURCES: [&str; 8] = [
    include_str!("../target/x86_64-linux.toml"),
    include_str!("../target/aarch64-linux.toml"),
    include_str!("../target/aarch64-macos.toml"),
    include_str!("../target/x86_64-macos.toml"),
    include_str!("../target/x86_64-windows.toml"),
    include_str!("../target/x86_64-windows-gnu.toml"),
    include_str!("../target/wasm32.toml"),
    include_str!("../target/thumbv6m.toml"),
];

/// The descriptions. One that names a machine without an operating system is there a second time
/// for it, as `<name>-freestanding`.
static TARGETS: LazyLock<Vec<Target>> = LazyLock::new(|| {
    let mut out = Vec::new();
    for src in SOURCES {
        let mut t = Target::parse(src).expect("a target description");
        let bare = t.freestanding.take().map(|bare| Target {
            name: format!("{}-freestanding", t.name),
            tier: 3,
            os: Os::Bare,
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

/// The operating system, a variant of `std.meta.Os`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Os {
    Linux,
    Macos,
    Windows,
    Wasi,
    /// None.
    Bare,
}

/// The processor's architecture, a variant of `std.meta.Arch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Arch {
    Amd64,
    Arm64,
    Wasm32,
    Thumb,
    Riscv32,
}

/// How compiled code calls and links, a variant of `std.meta.Abi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
pub enum Abi {
    Gnu,
    Musl,
    Msvc,
    Eabi,
    Eabihf,
    /// The only one of the operating system.
    Native,
}

#[derive(Debug, Clone, Deserialize)]
pub struct Target {
    /// Its canonical triple, or the name of its family for one that no toolchain runs on.
    pub name: String,
    /// What a toolchain release promises for it (17.1, RFC 0132 D1).
    pub tier: u8,
    pub os: Os,
    pub arch: Arch,
    pub abi: Abi,
    /// What the processors that a release is for all have (11.1), by LLVM's names, in order.
    pub features: Vec<String>,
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

impl Os {
    /// The word of a file that is for this system only, `ffi/libc.linux.yn` (12.1).
    pub fn suffix(self) -> &'static str {
        match self {
            Os::Linux => "linux",
            Os::Macos => "macos",
            Os::Windows => "windows",
            Os::Wasi => "wasi",
            Os::Bare => "bare",
        }
    }

    pub fn of_suffix(s: &str) -> Option<Os> {
        [Os::Linux, Os::Macos, Os::Windows, Os::Wasi, Os::Bare]
            .into_iter()
            .find(|o| o.suffix() == s)
    }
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

    /// The entry of the machine this toolchain runs on.
    pub fn host() -> &'static Target {
        static AT: LazyLock<&'static Target> = LazyLock::new(|| {
            let os = match std::env::consts::OS {
                "macos" => Os::Macos,
                "windows" => Os::Windows,
                _ => Os::Linux,
            };
            let arch = match std::env::consts::ARCH {
                "aarch64" => Arch::Arm64,
                _ => Arch::Amd64,
            };
            (TARGETS.iter())
                .find(|t| t.os == os && t.arch == arch)
                .unwrap_or(&TARGETS[0])
        });
        &AT
    }

    /// The entry `name`; `host` is another name for the host's.
    pub fn named(name: &str) -> Option<&'static Target> {
        if name == "host" {
            return Some(Target::host());
        }
        TARGETS.iter().find(|t| t.name == name)
    }

    pub fn names() -> impl Iterator<Item = &'static str> {
        std::iter::once("host").chain(TARGETS.iter().map(|t| t.name.as_str()))
    }

    /// The supported targets (17.1, RFC 0132 D1): those of tier 1 and tier 2.
    pub fn supported() -> impl Iterator<Item = &'static Target> {
        TARGETS.iter().filter(|t| t.tier <= 2)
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

    /// `std.meta.target` and `std.meta.target_has` in Yan, whose results this description is.
    pub fn in_yan(&self) -> String {
        let mut known: Vec<&String> = TARGETS.iter().flat_map(|t| &t.features).collect();
        known.sort();
        known.dedup();
        let arms = |yes: &dyn Fn(&String) -> bool| -> String {
            (known.iter())
                .map(|f| {
                    let r = if yes(f) { "True" } else { "False" };
                    format!("    {f:?} -> {r}\n")
                })
                .collect()
        };
        // `parse` takes no other order.
        assert_eq!(self.endian, "little");
        format!(
            "--- The machine that the program is built for.\n\
             @since(\"1.0\")\npub target() -> Target =\n  \
             Target(triple: {:?}, os: {:?}(), arch: {:?}(), abi: {:?}(), pointer_bits: {}, \
             endian: Little())\n\n\
             --- Whether some target of Yan has `feature`.\n\
             target_knows(feature: str) -> bool =\n  match feature\n{}    _ -> False\n\n\
             --- Whether every processor at the target's floor has `feature`, by LLVM's name.\n\
             @since(\"1.0\")\npub target_has(feature: str) -> bool =\n  pre meta.target_knows(feature)\n  \
             match feature\n{}    _ -> False\n",
            self.name,
            self.os,
            self.arch,
            self.abi,
            self.pointer_size * 8,
            arms(&|_| true),
            arms(&|f| self.features.contains(f)),
        )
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
    fn host_entry_is_this_machine() {
        let t = Target::host();
        assert_eq!((t.pointer_size, t.addr_bits), (8, 64));
        assert_eq!(t.pointer_size as usize, size_of::<usize>());
        assert_eq!(
            t.c_scalar("c_char") == Some("i8"),
            std::ffi::c_char::MIN < 0
        );
        assert_eq!(
            t.c_scalar("c_long") == Some("int"),
            size_of::<std::ffi::c_long>() == 8
        );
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
        assert_eq!(t.os, Os::Bare);
        assert!(Target::named("thumbv6m-freestanding").is_none());
    }

    #[test]
    fn big_endian_is_refused() {
        let src = SOURCES[0].replace("endian = \"little\"", "endian = \"big\"");
        assert!(Target::parse(&src).unwrap_err().contains("little-endian"));
    }
}
