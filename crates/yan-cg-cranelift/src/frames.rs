//! The unwind tables of compiled functions: those of a JIT stay registered for as long as their code
//! is callable, and those of an object are its `.eh_frame` section.

use crate::debug::Section;
use cranelift_codegen::Context;
use cranelift_codegen::isa::{TargetIsa, unwind};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Module};
use cranelift_object::ObjectProduct;
use gimli::write::{Address, EhFrame, EndianVec, FrameTable, RelocationTarget, Writer};
use gimli::{RunTimeEndian, constants};
use object::write::{Relocation, StandardSection, SymbolSection};
use object::{RelocationEncoding, RelocationFlags, RelocationKind};

#[derive(Default)]
pub(crate) struct Frames {
    enabled: bool,
    pending: Vec<(FuncId, unwind::systemv::UnwindInfo)>,
    registered: Vec<Registration>,
}

impl Frames {
    pub(crate) fn new(enabled: bool) -> Self {
        Self {
            enabled,
            ..Self::default()
        }
    }

    pub(crate) fn define(
        &mut self,
        ctx: &Context,
        isa: &dyn TargetIsa,
        id: FuncId,
    ) -> super::R<()> {
        if self.enabled
            && let Some(code) = ctx.compiled_code()
        {
            match code.create_unwind_info(isa).map_err(super::err)? {
                Some(unwind::UnwindInfo::SystemV(info)) => self.pending.push((id, info)),
                _ => return Err(super::err("missing unwind information")),
            }
        }
        Ok(())
    }

    /// Run after finalizing the code and before exposing its addresses to callers.
    pub(crate) fn register(&mut self, module: &JITModule) -> super::R<()> {
        if self.pending.is_empty() {
            return Ok(());
        }
        let mut frames = FrameTable::default();
        let cie = frames.add_cie(module.isa().create_systemv_cie().expect("System V CIE"));
        for (id, info) in self.pending.drain(..) {
            let code = module.get_finalized_function(id);
            frames.add_fde(cie, info.to_fde(Address::Constant(code as u64)));
        }
        let mut section = EhFrame::from(EndianVec::new(gimli::NativeEndian));
        frames.write_eh_frame(&mut section).map_err(super::err)?;
        section.write_u32(0).map_err(super::err)?;
        self.registered
            .push(Registration::new(section.0.into_vec()));
        Ok(())
    }

    /// Write the tables into `product`, each with the distance to its function. `cranelift-object`
    /// writes the function's address instead, which the loader of a position-independent program
    /// or library has to write into a read-only page.
    pub(crate) fn write(self, product: &mut ObjectProduct, isa: &dyn TargetIsa) -> super::R<()> {
        if self.pending.is_empty() {
            return Ok(());
        }
        let mut frames = FrameTable::default();
        let mut cie = isa.create_systemv_cie().expect("System V CIE");
        cie.fde_address_encoding =
            constants::DwEhPe(constants::DW_EH_PE_pcrel.0 | constants::DW_EH_PE_sdata4.0);
        let cie = frames.add_cie(cie);
        let mut at = Vec::new();
        for (symbol, (id, info)) in self.pending.into_iter().enumerate() {
            at.push(product.function_symbol(id));
            frames.add_fde(cie, info.to_fde(Address::Symbol { symbol, addend: 0 }));
        }
        let mut section = EhFrame::from(Section {
            data: EndianVec::new(RunTimeEndian::Little),
            relocs: Vec::new(),
        });
        frames.write_eh_frame(&mut section).map_err(super::err)?;
        let obj = &mut product.object;
        let id = obj.section_id(StandardSection::EhFrame);
        obj.append_section_data(id, section.data.slice(), 8);
        for r in &section.relocs {
            let RelocationTarget::Symbol(i) = r.target else {
                return Err(super::err("an unwind table names a section"));
            };
            // A linker takes no distance to a name that another library may define.
            let symbol = obj.symbol(at[i]);
            let SymbolSection::Section(code) = symbol.section else {
                return Err(super::err("a compiled function is in no section"));
            };
            let addend = symbol.value as i64 + r.addend;
            let relocation = Relocation {
                offset: r.offset as u64,
                symbol: obj.section_symbol(code),
                addend,
                flags: RelocationFlags::Generic {
                    kind: RelocationKind::Relative,
                    encoding: RelocationEncoding::Generic,
                    size: r.size * 8,
                },
            };
            obj.add_relocation(id, relocation).map_err(super::err)?;
        }
        Ok(())
    }
}

struct Registration {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    section: Vec<u8>,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    offsets: Vec<usize>,
}

#[cfg(any(target_os = "linux", target_os = "macos"))]
#[allow(unsafe_code)]
unsafe extern "C" {
    fn __register_frame(frame: *const u8);
    fn __deregister_frame(frame: *const u8);
}

impl Registration {
    fn new(section: Vec<u8>) -> Self {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        {
            // libgcc takes a whole table. Darwin's libunwind takes individual FDEs.
            #[cfg(target_os = "linux")]
            let offsets = vec![0];
            #[cfg(target_os = "macos")]
            let offsets = {
                let len = |at: usize| {
                    u32::from_ne_bytes(section[at..at + 4].try_into().expect("DWARF32 length"))
                        as usize
                };
                let mut offsets = Vec::new();
                let mut at = 4 + len(0); // Skip the single CIE.
                while len(at) != 0 {
                    offsets.push(at);
                    at += 4 + len(at);
                }
                offsets
            };
            for &at in &offsets {
                // SAFETY: this is a gimli unwind table for finalized code. The allocation
                // and code remain live through deregistration.
                #[allow(unsafe_code)]
                unsafe {
                    __register_frame(section.as_ptr().add(at));
                }
            }
            Self { section, offsets }
        }
        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            let _ = section;
            unreachable!("JIT unwinding is disabled on this platform")
        }
    }
}

impl Drop for Registration {
    fn drop(&mut self) {
        #[cfg(any(target_os = "linux", target_os = "macos"))]
        for &at in &self.offsets {
            // SAFETY: each pointer was registered from this same allocation in new.
            #[allow(unsafe_code)]
            unsafe {
                __deregister_frame(self.section.as_ptr().add(at));
            }
        }
    }
}
