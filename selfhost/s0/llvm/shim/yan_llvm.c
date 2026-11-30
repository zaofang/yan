/* C shim for the LLVM-C binding spike (#1508), compiled by the pinned clang against the pinned
 * LLVM (llvm.toml). Two kinds of entry:
 *
 * 1. Aliases. A Yan extern item binds the symbol of its own name, and LLVM-C names
 *    (`LLVMContextCreate`) are not Yan value names (E112). Each alias forwards unchanged.
 * 2. Calls Yan's FFI cannot express yet: an array argument (`LLVMFunctionType`), out-parameters
 *    (`LLVMGetTargetFromTriple`, `LLVMTargetMachineEmitToFile`) and a header-only inline function
 *    (`LLVMInitializeNativeTarget`).
 *
 * LLVM-C 18 is declared here, not included: the headers are not part of the pinned runtime. */
#include <stdint.h>
#include <stdio.h>

typedef void *Ref;
typedef int LLVMBool;

Ref LLVMContextCreate(void);
void LLVMContextDispose(Ref);
Ref LLVMModuleCreateWithNameInContext(const char *, Ref);
void LLVMDisposeModule(Ref);
void LLVMSetTarget(Ref, const char *);
void LLVMSetModuleDataLayout(Ref, Ref);
Ref LLVMInt64TypeInContext(Ref);
Ref LLVMFunctionType(Ref, Ref *, unsigned, LLVMBool);
Ref LLVMAddFunction(Ref, const char *, Ref);
Ref LLVMGetParam(Ref, unsigned);
Ref LLVMAppendBasicBlockInContext(Ref, Ref, const char *);
Ref LLVMCreateBuilderInContext(Ref);
void LLVMPositionBuilderAtEnd(Ref, Ref);
Ref LLVMBuildAdd(Ref, Ref, Ref, const char *);
Ref LLVMBuildRet(Ref, Ref);
void LLVMDisposeBuilder(Ref);
LLVMBool LLVMVerifyModule(Ref, int, char **);
char *LLVMGetDefaultTargetTriple(void);
void LLVMDisposeMessage(char *);
LLVMBool LLVMGetTargetFromTriple(const char *, Ref *, char **);
Ref LLVMCreateTargetMachine(Ref, const char *, const char *, const char *, int, int, int);
void LLVMDisposeTargetMachine(Ref);
Ref LLVMCreateTargetDataLayout(Ref);
void LLVMDisposeTargetData(Ref);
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

/* 1. Aliases. */
Ref yl_context_create(void) { return LLVMContextCreate(); }
void yl_context_dispose(Ref c) { LLVMContextDispose(c); }
Ref yl_module_create(const char *n, Ref c) { return LLVMModuleCreateWithNameInContext(n, c); }
void yl_module_dispose(Ref m) { LLVMDisposeModule(m); }
void yl_set_target(Ref m, const char *t) { LLVMSetTarget(m, t); }
void yl_set_data_layout(Ref m, Ref d) { LLVMSetModuleDataLayout(m, d); }
Ref yl_int64_type(Ref c) { return LLVMInt64TypeInContext(c); }
Ref yl_add_function(Ref m, const char *n, Ref t) { return LLVMAddFunction(m, n, t); }
Ref yl_get_param(Ref f, int64_t i) { return LLVMGetParam(f, (unsigned)i); }
Ref yl_append_block(Ref c, Ref f, const char *n) { return LLVMAppendBasicBlockInContext(c, f, n); }
Ref yl_builder_create(Ref c) { return LLVMCreateBuilderInContext(c); }
void yl_position_at_end(Ref b, Ref bb) { LLVMPositionBuilderAtEnd(b, bb); }
Ref yl_build_add(Ref b, Ref l, Ref r, const char *n) { return LLVMBuildAdd(b, l, r, n); }
Ref yl_build_ret(Ref b, Ref v) { return LLVMBuildRet(b, v); }
void yl_builder_dispose(Ref b) { LLVMDisposeBuilder(b); }
/* LLVMReturnStatusAction; a null message pointer is allowed by LLVM-C. */
int64_t yl_verify_module(Ref m) { return LLVMVerifyModule(m, 2, NULL); }
char *yl_default_triple(void) { return LLVMGetDefaultTargetTriple(); }
void yl_dispose_message(char *s) { LLVMDisposeMessage(s); }
Ref yl_target_machine_create(Ref t, const char *triple, const char *cpu, const char *features,
                             int64_t level, int64_t reloc, int64_t model) {
  return LLVMCreateTargetMachine(t, triple, cpu, features, (int)level, (int)reloc, (int)model);
}
void yl_target_machine_dispose(Ref tm) { LLVMDisposeTargetMachine(tm); }
Ref yl_target_data_create(Ref tm) { return LLVMCreateTargetDataLayout(tm); }
void yl_target_data_dispose(Ref d) { LLVMDisposeTargetData(d); }

/* 2. Calls the FFI cannot express. */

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
