# S0.4: LLVM-C binding spike (#1508)

`ffi/spike.yn` builds `add(i64, i64) -> i64` through LLVM's C API and writes it as an object;
`c/main.c` links it and calls it. The package ceiling lists `llvm`, the root's `allow_ffi` names the
package (both checked: dropping either is E314 or E023), and `unsafe` appears only under `ffi/`. LLVM
is pinned in `llvm.toml` (18.1.3, source archive hash).

```sh
selfhost/s0/llvm/check.sh
```

The check runs the spike on the interpreter and natively, at 1 and 4 threads, twice each: every run
prints the same three lines, native reports `live: 0`, and all eight objects are byte-identical.

## Result: go

Measured on main `032e748` plus this change, 2026-11-30 (Linux x86-64, LLVM 18.1.3):

| Measure | Value |
| --- | --- |
| LLVM-C functions the spike calls | 29 |
| expressible in Yan's FFI before this change (integer and `f64` only) | 0 |
| expressible after it (`Ptr[T]`, `CStr`, eight integer arguments) | 26 |
| needing shim logic (array or out-parameter) | 3 |
| header-only helpers the shim replaces (`LLVMInitializeNative*`) | 2 |
| distinct objects over 8 runs (2 backends, 2 thread counts, 2 runs) | 1 |
| `add(40, 2)` from the linked object | 42 |

The binding approach of RFC 0082 D7 works from Yan: handles cross as `Ptr[c_void]`, names as
`CStr`, and the object is identical on both backends. The 26 expressible calls still go
through one-line aliases in `shim/yan_llvm.c`, because an extern item binds the symbol of its own
name and `LLVMContextCreate` is not a Yan value name (E112).

## What the shim supplies

| LLVM-C call | Why Yan cannot call it directly yet | Gap item |
| --- | --- | --- |
| every call | the symbol is not a Yan value name; extern items have no symbol-name clause | 1 |
| `LLVMFunctionType` | array argument (`LLVMTypeRef *`, count): needs `View[T]` marshalling (12.5) | 2 |
| `LLVMGetTargetFromTriple` | out-parameters (`LLVMTargetRef *`, `char **`): needs `MutView[T]` or `Ptr[T]` writes | 2 |
| `LLVMTargetMachineEmitToFile` | out-parameter `char **` for the error | 2 |
| `LLVMInitializeNativeTarget`, `LLVMInitializeNativeAsmPrinter` | inline in the headers, no symbol | none: stays in the shim |

The binding lives in one module under `ffi/`, and the program's `main` is there too: a module under
`src/` cannot yet call an `ffi` module's functions (gap item 3). The S3.2 generator (#1514) needs
items 1 to 3; it also waits on canonical MIR text (#1513) and the S0 gate (#852).
