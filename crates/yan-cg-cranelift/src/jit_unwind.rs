//! Keep unwind tables for JIT functions registered for as long as their code is callable.

use cranelift_codegen::Context;
use cranelift_codegen::isa::{TargetIsa, unwind};
use cranelift_jit::JITModule;
use cranelift_module::{FuncId, Module};
use gimli::write::{Address, EhFrame, EndianVec, FrameTable, Writer};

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
                _ => return Err(super::err("missing JIT unwind information")),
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
