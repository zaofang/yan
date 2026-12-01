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

Measured on main `032e748` plus the spike, 2026-11-30 (Linux x86-64, LLVM 18.1.3); the view rows
on main `2362f9ab` plus #2191, 2026-11-30:

| Measure | Value |
| --- | --- |
| LLVM-C functions the spike calls | 29 |
| expressible in Yan's FFI before the spike (integer and `f64` only) | 0 |
| expressible after it (`Ptr[T]`, `CStr`, eight integer arguments) | 26 |
| expressible with `View[T]` and `MutView[T]` crossing (#2191) | 29 |
| bound by their own LLVM-C name (backtick names, 16.2) | 25 |
| needing shim logic (array or out-parameter) | 0 |
| header-only helpers the shim replaces (`LLVMInitializeNative*`) | 2 |
| distinct objects over 8 runs (2 backends, 2 thread counts, 2 runs) | 1 |
| `add(40, 2)` from the linked object | 42 |

The binding approach of RFC 0082 D7 works from Yan: handles cross as `Ptr[c_void]`, names as
`CStr`, and the object is identical on both backends. An LLVM-C name is not a Yan value name
(E112), so the extern block writes it in backticks, as a foreign name (16.2):
`` `LLVMContextCreate`() -> Ptr[c_void] ``. The four target initializers that
`LLVMInitializeNativeTarget` stands for are called from the shim, since their names depend on the
host.

## What the shim supplies

| LLVM-C call | How the spike calls it | Gap item |
| --- | --- | --- |
| `LLVMFunctionType` | directly: `params: View[Ptr[c_void]], count: c_uint = len(params)`; the call passes the list, never the count | 2, closed |
| `LLVMGetTargetFromTriple` | directly: `t: MutView[Ptr[c_void]]` and `err: MutView[Ptr[c_char]]`, each a list of length 1 | 2, closed |
| `LLVMTargetMachineEmitToFile` | directly: `err: MutView[Ptr[c_char]]` of length 1 | 2, closed |
| `LLVMInitializeNativeTarget`, `LLVMInitializeNativeAsmPrinter` | from the shim: inline in the headers, no symbol | none: stays in the shim |

Gap item 2 closed with #2191: a view crosses as one C argument, its data pointer, and its length
only through a parameter of the same item bound with `= len(v, ...)`, which the call never writes.
An out-parameter is a `MutView` of length 1, copied in and back. Until views have a byte layout
the elements are packed into a C array for each call, by one function in `yan_rt::ffi::views`
that both backends call (#1524 item 2). An error message LLVM returns through `err` is disposed
of but not printed: Yan cannot read a `char *` as `Str` yet.

The binding lives in one module under `ffi/`, and the program's `main` is there too; since gap item 3
closed, a module under `src/` can call the binding's functions as `ffi.spike.f`. The S3.2 generator
(#1514) no longer waits on item 2; it waits on canonical MIR text (#1513) and the S0 gate (#852).
