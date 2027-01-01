# The LLVM code generator

Release code goes through LLVM (RFC 0082 D7 and D8, RFC 0242). The generator is this package, written once, in Yan, over
the MIR text that `yan build --emit mir` prints. `yan build --release` runs it as `yan-cg-llvm`, which it looks for beside
`yan`; without one it uses Cranelift. #372 lists what is left.

| File | What it does |
| --- | --- |
| `src/mir.yn` | the MIR of one program, in index pools |
| `src/rt.yn` | the runtime functions and their types, a table that a test of `yan-cg-cranelift` keeps equal to the Rust one |
| `src/read.yn`, `src/print.yn`, `src/check.yn` | the reader, the printer and the validator of MIR text |
| `src/llc.yn` | `yan-cg-llvm`: reads a program, makes its module and writes an object |
| `src/gen.yn` | the module, its functions, instructions and terminators |
| `src/code.yn` | what those share: types, values, stack slots and checks |
| `src/scalar.yn`, `src/memory.yn`, `src/call.yn` | numbers; loads, stores and atomics; results and the runtime |
| `src/listat.yn`, `src/convention.yn`, `src/nan.yn`, `src/turns.yn` | elements of lists; the calling convention of each function; NaNs that need no choice; what the turns of a loop have in common |
| `src/main.yn` | reads files of MIR text and prints them again, with what the validator finds |
| `ffi/llvm.yn` | LLVM modules, built through the C API: the only file with foreign calls |
| `src/probe.yn`, `probe.c` | a module that uses each builder, and a C program that calls its functions |

## Checks

```sh
uv run python -m tools.mir_parity     # the MIR reader against `crates/yan-mir`
uv run python -m tools.llvm_probe     # the LLVM package, on both backends
uv run python -m tools.llvm_debug     # what a debugger finds in a release build, by LLVM and by Cranelift
uv run python -m tools.llvm_gen       # builds the generator and puts it beside target/release/yan
uv run python -m tools.difftest --llvm-only
```

`mir_parity` takes the MIR of every program of `tools.mirsweep`, and texts made from it by small changes, through both
readers. They must print the same bytes. On 2026-12-31, on a branch from main 050b91b2, that was 969 programs and 4,845
texts, with 1,326 violations of the validator's rules in the changed ones.

`llvm_probe` needs no LLVM installed on Linux: it uses the shared library of the Rust toolchain. Elsewhere `YAN_LLVM` names
one of the version in `llvm.toml` (RFC 0242 D2). It checks that version and every function the package declares. The module
and its object must be the same, byte for byte, under `yan run` and as native code, with 1 and 4 threads.

## How the package holds LLVM

Types, values, functions and blocks are indices into the module that made them, so nothing outside `ffi/llvm.yn` holds an
address. LLVM's release build checks almost nothing: adding an `i64` to a `ptr` crashes it, or worse, does not. So each
builder checks the types it is given and that a block ends once, and panics at the caller's mistake.
