/* C shim for the LLVM-C binding spike (#1508), compiled by the pinned clang against the pinned
 * LLVM (llvm.toml). `ffi/spike.yn` binds every other LLVM-C function by its own name, written in
 * backticks (16.2). These are the calls Yan's FFI cannot express yet: an array argument
 * (`LLVMFunctionType`), out-parameters (`LLVMGetTargetFromTriple`, `LLVMTargetMachineEmitToFile`)
 * and header-only inline functions (`LLVMInitializeNativeTarget`, `LLVMInitializeNativeAsmPrinter`).
 *
 * LLVM-C 18 is declared here, not included: the headers are not part of the pinned runtime. */
#include <stdint.h>
#include <stdio.h>

typedef void *Ref;
typedef int LLVMBool;

Ref LLVMFunctionType(Ref, Ref *, unsigned, LLVMBool);
void LLVMDisposeMessage(char *);
LLVMBool LLVMGetTargetFromTriple(const char *, Ref *, char **);
LLVMBool LLVMTargetMachineEmitToFile(Ref, Ref, const char *, int, char **);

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

/* Calls the FFI cannot express. */

/* `LLVMInitializeNativeTarget` and `LLVMInitializeNativeAsmPrinter` are inline in the headers. */
void yl_init_native(void) {
  NATIVE(TargetInfo)();
  NATIVE(Target)();
  NATIVE(TargetMC)();
  NATIVE(AsmPrinter)();
}

/* Array argument: the parameter types of a function of two parameters. */
Ref yl_function_type2(Ref ret, Ref p0, Ref p1) {
  Ref ps[2] = {p0, p1};
  return LLVMFunctionType(ret, ps, 2, 0);
}

/* Out-parameters: the target, or null with the error on stderr. */
Ref yl_target_from_triple(const char *triple) {
  Ref t = NULL;
  char *err = NULL;
  if (LLVMGetTargetFromTriple(triple, &t, &err)) {
    fprintf(stderr, "yan_llvm: %s\n", err);
    LLVMDisposeMessage(err);
    return NULL;
  }
  return t;
}

/* Out-parameter: 0, or 1 with the error on stderr. LLVMObjectFile is 1. */
int64_t yl_emit_object(Ref tm, Ref m, const char *path) {
  char *err = NULL;
  if (LLVMTargetMachineEmitToFile(tm, m, path, 1, &err)) {
    fprintf(stderr, "yan_llvm: %s\n", err);
    LLVMDisposeMessage(err);
    return 1;
  }
  return 0;
}
