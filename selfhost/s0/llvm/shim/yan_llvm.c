/* C shim for the LLVM-C binding spike (#1508), compiled by the pinned clang against the pinned
 * LLVM (llvm.toml). `ffi/spike.yn` binds every other LLVM-C function by its own name, written in
 * backticks (16.2), the array argument of `LLVMFunctionType` and the out-parameters of
 * `LLVMGetTargetFromTriple` and `LLVMTargetMachineEmitToFile` included (12.5, #2191). What is
 * left is what has no symbol: the header-only inline functions `LLVMInitializeNativeTarget` and
 * `LLVMInitializeNativeAsmPrinter`.
 *
 * LLVM-C 18 is declared here, not included: the headers are not part of the pinned runtime. */

#if defined(__x86_64__)
#define NATIVE(x) LLVMInitializeX86##x
#elif defined(__aarch64__)
#define NATIVE(x) LLVMInitializeAArch64##x
#else
#error "the spike targets x86-64 and AArch64"
#endif
void NATIVE(TargetInfo)(void);
void NATIVE(Target)(void);
void NATIVE(TargetMC)(void);
void NATIVE(AsmPrinter)(void);

/* `LLVMInitializeNativeTarget` and `LLVMInitializeNativeAsmPrinter` are inline in the headers. */
void yl_init_native(void) {
  NATIVE(TargetInfo)();
  NATIVE(Target)();
  NATIVE(TargetMC)();
  NATIVE(AsmPrinter)();
}
