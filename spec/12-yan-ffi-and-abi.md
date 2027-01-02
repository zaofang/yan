## 12. Yan: FFI and ABI

Foreign code is reached through C. A module is an `ffi` module when its file lives under the package's `ffi/` directory; only `ffi` modules (and std) may contain `unsafe` (E901) or extern blocks (E902). The root package's `allow_ffi` list is its consent that a package contains `ffi` modules, with or without extern blocks (R1017). Every package that contains an `ffi` module or an extern block, the root included, MUST be named in it by package name, never by version; a package that is not named is E023 when the root is compiled and when dependencies are resolved or updated (R1018, R1019).

### 12.1 Extern blocks

`unsafe extern "C" lib name link "x"` declares a foreign library (Yan L6). Writing the block is the unsafe act. The link name is a bare library name, which the platform loader finds as `libx`: ASCII letters, digits, `_`, `-`, `.` and `+`, not starting with `.`. Any other link name, a path among them, is E919, and no backend hands a path to the loader (R1253). Each item is `safe` (callable from safe code; the declaration asserts that no well-typed argument causes UB) or `unsafe` (a call needs an `unsafe` block, E903). Extern statics are declared the same way.

**Extern statics (R1597).** `safe static optind: c_int` declares a variable of the library. Its name reads it: one plain load of what the static holds then, never kept from an earlier read. In Yan Core the read is a call without value arguments, `optind(cap c)`, and what this section and 12.2 say of a call holds for it: it needs `uses c`, and an `unsafe` static needs an `unsafe` block (E903). Declaring one `safe` claims that a read is defined at any time: the static has that type, holds a valid value of it, and no other thread writes it without the synchronization C asks for. The type is a C scalar, a `Ptr`, an `Option[Ptr[T]]` or a `@layout(c)` record; any other is E904. A static is no assignment target (E403), and its address is not offered. `errno` may be a macro in C and is read by `@errno`, below.

**Error slots (R1306 to R1308).** An extern function item may carry `@errno`. Its generated wrapper makes the call and reads the calling thread's `errno` before any other code runs, Yan or runtime: no allocation, drop, handler, scheduler switch or check sits between the call and the read. The item's type gains `fail SysError`. `@errno(v)`, where `v` is an integer literal of the result type, fails when the call returned `v`; `@errno(null)`, on a result that is a `Ptr`, an `Owned` or an `Option` of either, fails when it returned NULL; bare `@errno` sets `errno` to 0 before the call and fails when it is not 0 after it, the rule of functions such as `strtol` whose every result is valid. A condition that does not fit the result, a marker on an item with no result, or two markers on one item is E923 at the marker. The marker may be combined with `uses none`, `nonblocking`, `safe` and `unsafe`, and a test fake implements the item with its full type (R1306). `@last_error` has the same three forms and reads `GetLastError` instead, the bare form calling `SetLastError(0)` before the call; on a target whose OS is not Windows it is E923 (R1307). `core.ffi.SysError` is a record `{ code: i32 }` with `Eq`, `Hash`, `Show` and `Wire`: the slot's value as the OS gives it, a `GetLastError` value read as the bit pattern of its `DWORD`. It shows as `os error <code>`, never the C library's text, which depends on the locale (R1308).

**Bound counts (R1280, R1281).** A parameter of an extern item whose default is `len(v)` or `len(v, w, ...)`, naming `View` or `MutView` parameters of the same item, is a bound count, as C's `__counted_by` (12.6): `` `LLVMFunctionType`(ret: Ptr[c_void], params: View[Ptr[c_void]], count: c_uint = len(params), vararg: i32) ``. Its type is a C integer type. A call never writes it: the call passes the views' common length. Views bound to one count whose lengths differ panic with `contract`, and a length the count's type cannot hold panics with `conversion`, before the call (R1280). Any other default on an extern parameter, a `len` naming anything but a view parameter of the item, a bound count of another type, a view bound by two counts, and a bound count written at a call are E922 (R1281).

**Thread-affine libraries (R1267).** An extern block may carry `@thread_affine`. The capability of its library (12.2) is then neither Send nor Sync (6.4), so a `par` branch that uses it, directly, through a function that declares it or through a closure made in the branch, is E417, and an actor handler that declares it is E415. Every call through it is made by the root task, the task `main` runs in, which runs on the process's first thread from the start of `main` to its end under every std `sched` handler and on every backend. `@thread_affine` anywhere but on an extern block is E921 at the marker. Under the `main_thread` handler (9.1) the capability is Send and Sync (R1309).

**A file for one system (R1686, RFC 0132 D5).** Under `ffi/`, and only there, the name of a file may end in the system that the file is for: `ffi/libc.linux.yn` is the module `ffi.libc` on Linux, and `macos`, `windows`, `wasi` and `bare` are the other systems. A module is the file for the target's system, else the file that names none, and a module with neither does not exist there. A check of a package checks the files of its target's modules, and those of each target with `--all-targets` (18.1). The files of one module declare the same names with the same types, E024 otherwise, so what uses the module is written once. They may differ in the library that a block links, in the body of a function, in the value of a constant, in what a newtype holds and in what is private.

### 12.2 Libraries are capabilities

`lib zlib` declares trait `Zlib`, capability `zlib` and a native handler that calls the linked symbols. Callers need `uses zlib`, the package ceiling must list it (E314), and tests may bind a fake. An item marked `uses none` is pure: it needs no capability, is deterministic and is cacheable (18.4); this is a trusted claim, listed by `yan audit`. Its library still appears in the package ceiling and needs the root's `allow_ffi` consent, so a `uses none` claim never moves code outside the ceiling (R673). A library MUST NOT be named like a built-in capability (7.1): that is E913 (R1059). The library is also a ceiling entry of every package that has its package in its normal-dependency closure (R1031), spelled with the declaring package's name, `"@a/b:zlib"`, while a package's own libraries stay bare; two packages that both declare `lib zlib` declare two capabilities (R1032). Calls through a library capability are nondeterministic like I/O and blocking unless the item is declared `nonblocking`. Extern libraries that std binds inside its own handlers (aws-lc, io\_uring syscalls) never appear in user signatures.

### 12.3 Layout and C types

Types that cross MUST be `@layout(c)` or C-profile types (E904); layout attributes are section 5.2. C bitfields are reached only through generated accessors.

**C enums (R1646, R1647).** A `@layout(c)` sum none of whose variants has a field is a C enum (RFC 0253). It is an integer in memory and wherever it crosses, `c_int` or the integer type of 8, 16, 32 or 64 bits that `@layout(c(tag: u8))` names, and its variants are 0, 1 and up in declaration order, as C numbers enumerators. `tag` on any other type, a type that is no such integer, and one too small for the variants are E918 (R1646). C may store any value of the integer, so a C enum is open: a value that no variant names is a valid value and is kept as it is, and no bit pattern is free for a niche (5.1). A `match` on a C enum needs a `_` arm, also inside a tuple or a record pattern (E503), and W811 and E502 do not apply to it. Two such values are equal when their integers are, they order after every variant and by their integers, and one shows as `<unnamed>(value=7)` (R1647).

**No wire form (R1649).** `@derive(Wire)` on a C enum is E282: a value that no variant names has no name to write. A program converts it to a sum of its own.

**C enums by value (R1648).** A parameter or a result of an extern item or of a callback whose type is a C enum crosses as its integer, and so does a field of a record that crosses by value and an element of a view.

**Records by value (R1592).** A parameter or a result of an extern item whose type is a `@layout(c)` record crosses by value, as the C compiler of the target passes the struct: its bytes go in the registers and stack words that the target's C calling convention gives them, and a larger result comes back through memory that the caller provides. Field by field, C sees the value Yan passed and Yan the one C returned.

**No capability crosses (R1586).** A capability has no layout, so neither one, nor an address of one or of a value that holds one, is a C type: `Ptr[Io]`, `Owned[Fs, f]`, `View[Net]` and an `Option` of these are E904 in an extern signature, a callback's included, and E916 as a field of a fixed layout. A foreign function's authority is its library's capability, which its caller passes (12.2).

`core.ffi` provides `c_char` to `c_ulonglong`, `c_size`, `c_ssize`, `c_ptrdiff`, `c_float`, `c_double`, `c_void`, `CStr` (a second-class view of a NUL-terminated buffer), `CString` and `c"..."` literals (interior NUL is E140). Calls to C variadics are allowed with the default argument promotions checked (E905); Yan functions are never variadic. An argument past the declared parameters is a C scalar, a `Ptr[T]`, an `Option[Ptr[T]]` or a `CStr`; any other, a record by value among them, is E904. It goes where the target's C compiler passes it, on the stack when the registers are full, and so do declared parameters beyond the registers (R1595).

### 12.4 Niches

`Option[T]` for a non-null raw pointer, a C function pointer, `Owned` has C pointer layout and ABI, with None = NULL. No other `Option` layout is guaranteed. An `Option[Ptr[T]]` parameter of an extern item passes NULL for `None`, and such a result is `None` when C returns NULL (R1581).

### 12.5 Ownership across the boundary

Types say who owns what:

| Type | Meaning | Lowering |
| --- | --- | --- |
| `View[T]`, `MutView[T]` | borrowed for the call, not retained | pointer to the first element; the length only through a bound count (12.1, R1280) |
| `-> View[T] from p` | the result borrows `p` | ptr and len |
| `Owned[T, free_fn]` | C-allocated, dropped by calling `free_fn` once | pointer |
| `sink` parameter (take in Yan Agent and Yan) | ownership passes to C | by value |
| `extern type T drop f` | unsized opaque handle, dropped by `f` | pointer |
| `Ptr[T]` | anything else, unsafe | pointer |

A view's elements are C values (E904). A `MutView` holds what C wrote to it after the call, on every backend. An out-parameter is a `MutView[T]` with no bound count, passed as `&a` of a one-element array (R919); `yan ffi import` wrappers turn out-parameters into return values (R1282).

**Owned pointers (R1584).** An `Owned[T, f]` is the result of an extern item, itself or in an `Option` (12.4). Its drop calls `f` once with the pointer and needs no capability (5.4), so a copy of it is E428 (R1583). `f` is an extern function of the module that takes one `Ptr[T]`, `Ptr[c_char]` for a `CStr`; another name is E200 and another parameter E201. `p.raw()` is the pointer, which `p` still owns; `p.into_raw()` takes `p` and gives the pointer to the caller, who frees it or passes it to a C function that takes it over.

**Callbacks (R1585).** `scoped fn(...)` (or C `__noescape`) accepts any closure, including captured views and capabilities, valid only during the call, with no allocation. `escaping fn(...)` accepts closures with owned captures only (no capabilities or views, E406), passed with a drop thunk; registration returns an `Owned` token whose drop unregisters. A callback is consecutive C parameters (12.7): the function, its context and, for `escaping`, the function that drops the context. The function takes the declared parameters, then the context. The call lends a `scoped` closure and takes an `escaping` one, which C drops through that function. A panic in a callback ends the process and unwinds no C frame. A callback on a thread Yan did not start runs with only `alloc` and the `sequential` scheduler.

**Unwinding.** Every extern call is nounwind. A foreign unwind reaching a Yan frame aborts through a table-only abort pad at the call site. There is no "C-unwind". Items with returns-twice semantics (`setjmp`, `vfork`) cannot be declared (E906); `longjmp` over Yan frames is UB (6.7).

### 12.6 Importing C

`yan ffi import header.h --lib name` reads headers with libclang once and writes `ffi/name.yn`; the compiler never parses C.

**What an import takes (R1691).** The module has the functions, variables, enums, records and object-like macros of the named headers; of what these include it has only the types that they need. A number is its `core.ffi` name or its fixed width, an enum numbered 0 and up a `@layout(c)` sum and any other constants of its integer type, and a struct of numbers, pointers, enums and such structs a `@layout(c)` record. A union, and a struct with a bit field or an array, is reached by a `Ptr[c_void]` through a generated function for each part. Any other pointee is `c_void`, a pointer is an `Option` unless C says that it is never null, and a macro with a value of a number or a string is a constant. Types and constants get names of Yan's shape (E110 to E112), and functions and variables keep their C names. What has no form in Yan (an `inline` function, `long double`, `va_list`, one that returns twice) is left out, and the command names it with the reason.

**What C says of its pointers (R1692).** With `__noescape`, `__counted_by(n)` makes a parameter a `View` or `MutView` whose bound count is `n`, `__sized_by(n)` one of bytes, `__null_terminated` a `CStr` and `__single` a `MutView` of one element. `_Nonnull` and `nonnull` take the `Option` away, `malloc(f)` makes the result an `Owned[T, f]`, and `const` is `uses none`, which `pure` is not. An item is `safe` only when each pointer that it takes is a counted view or a `CStr`, none is inside a record or an element, and it has no variable arguments.

**Out-parameters (R1693).** A parameter that C writes and does not read (`access(write_only, i)` without a size, or the overlay's `Out`) makes the import write `name_out` beside the function, which returns what C returns and then what C wrote.

**The overlay (R1694).** A Yan Agent file `ffi/name.overlay.yag` says what headers leave out that the user does not own: a `def` for a function, whose parameters are `Counted[n]`, `Sized[n]`, `Text`, `One`, `Out`, `NonNull` or `Any`, whose result is `Owned[f]`, `NonNull` or `Any`, and `@pure` for `uses none`. A function or a parameter that the headers do not have, and any other word, ends the import.

**What is pinned (R1695).** An import writes a `[[c_import]]` table for its module to `yan.lock`: `module`, `text`, `headers` and `overlay`, with digests. `yan audit` names a module that was edited since, or whose overlay was. No build reads a header.

**Modules under `ffi/` (R1696).** A module under `ffi/` may `use` the package's modules as one under `src/` does, so a safe layer that needs `unsafe` can name the imported module.

### 12.7 The C profile and exports

Yan has no stable Yan Core-to-Yan ABI. The stable binary boundary is the C ABI under the Yan C profile `yan_abi_v1`, frozen at 0.1.0:

| Yan | C profile |
| --- | --- |
| views | `{ptr, len}` |
| owned `Str`, `List` | `{ptr, len, cap}` with a generated free |
| `Option` | by 12.4, else `{bool, T}` |
| closed sums | `{uint32 tag, union}` in declaration order |
| `fail E` | `int32` status plus out-parameters |
| opaque exported types | pointers with a generated `_free` |
| closures | `{fn, ctx}` or `{fn, ctx, drop}` |

`@export` (optionally `@export(name=...)`) on a `pub` item whose signature uses only profile types is legal in Yan Agent and Yan (E907 otherwise). A `uses none` export is a plain C function. An export that uses capabilities takes a leading `yan_world *`, built by the host from explicit grants (directories, network targets, scheduler) and binding std's hosted handlers; it is the only source of host handlers besides the platform (R672).

**Libraries (R1654).** `yan build --emit staticlib -o OUT F` writes an archive that holds the code of F and the runtime, and `--emit cdylib` a shared library. C has the `main`: a `main` in F is left out. Either has, under its C name, each `@export` function of F and of every module linked with it, in its package or another, called or not; without one the build is a tool failure. A shared library has no other name that another program or library can bind to. An executable has no C name but `main`. Libraries are built for the host only.

**The first call (R1655).** C may call any export first, from any thread, and calls nothing before it: the library gets ready on that call, once. It installs no signal handler. A panic in an export writes its message and ends the process with status 101, as in a program.

**Arguments (R1676).** A number, a boolean, a pointer, a `char` (`uint32_t`) and a sum without fields (`uint32_t`, or the integer of its `@layout(c)`) are C arguments by value. A view is two arguments, the address of its elements, or of the bytes of a `StrView`, and an `int64_t` count; what the function writes to a `MutView` of numbers or pointers is in C's array. Any other type is an argument `const T *`, the address of its form in the table, with a record or a tuple as the C struct of its fields in order, `int64_t` lengths, and a NUL after the bytes of a `str` that C gets, which the length leaves out. C keeps what it passes and may free it after the call; what it passes for a `take` parameter it gives up, memory that an export gave it, and its struct is empty then. What C passes must be a value: text that is not UTF-8, a count below 0, a tag that no variant has and a `char` that is no scalar value are a `conversion` panic. A type that names itself in a field has no C form (E907). Closures, a `MutView` of other elements and a parameter that the function changes in place do not cross in native code yet (E017).

**Results and failures (R1677).** A result that would be an argument by value is the C result. Any other is written at an address, one more argument after the declared ones. An export with `fail E` returns an `int32_t` and always writes its result at such an address: 0 when it worked, else 1 and up by the variant of E in declaration order, or 1 when E is no sum. When E is more than which variant, the error is written at a last address, and its type is of the C profile (E907). C passes `NULL` for what it does not want, and the value is dropped. Only what the status says is written.

**What frees a result (R1678).** An export `f` whose result holds a text or a list has beside it the C function `void f_free(T *)`, and one whose error does `void f_free_err(E *)`. Each frees everything there and leaves the texts and lists empty, so a second call does nothing. Both names belong to `f` whatever its types are: another export or a foreign function of the linked modules with one is E909, and `f` is E907 where the C library has `f_free`.

**Worlds (R1679).** C makes the `yan_world` that an export with capabilities takes, before its other arguments, with functions of the library: `yan_world *yan_world_new(void)` grants nothing; `void yan_world_allow(yan_world *, const char *cap)` grants a capability whole, by the name that `uses` has; `yan_world_allow_read(w, dir)` grants `fs` for reading one more directory, and never for anything else that `fs` has or gets, and `yan_world_allow_var(w, var)` `env` for one more variable, as `fs.only(read=...)` and `env.only` limit them (17.6); `yan_world_free(w)` frees it, with all that the library made for it. A capability granted whole and in part is granted whole. Calls on any threads may share a world, and C changes or frees one when no call uses it. A program that links two shared libraries of Yan may pass the worlds of one to the other where the same `yan` built both, and a call with one of another build is a `contract` panic. A library has these functions when an export of it takes a world, which is when its `uses` names a capability, `nondet`, `shield` and `alloc` too, and no export has a name that starts with `yan_world_` (E907).

**What an export asks of its world (R1680).** Each capability of its `uses` has a grant when C calls it, else the call is a `contract` panic that names the capability, before an argument is read and before the function runs; a null world grants nothing. `nondet` and `shield` have no operation and `alloc` is the library's own memory, so these three need no grant. A foreign library (12.2) is granted by its name. A capability of the program has no grant, so an export that has one in its `uses` is E301 (R1681); it binds a handler in its body.

**C names (R1656).** The C name of an export is its `name`, or without one the function's own. It has ASCII letters, digits and `_`, does not start with a digit or `_`, and is no keyword of C. It is also no name that a C program or the runtime has already, since the linker would put the export in its place: not `main`, no function or object of the C libraries of Linux and macOS (`free`, `write`, `memcpy`), and none that starts with `yan_rt_`, `blake3_` or `cr_`. These names are one list for every target (`crates/yan-core/src/c_names.txt`), so `yan check` gives one answer everywhere. Any other name is E907. An export whose name an extern block of the linked modules has is E909. In Yan Core the function carries `@export("name")` (3.5), with E146 for a name that the surfaces refuse.

**The C header (R1697, R1698).** `yan bind --lang c -o OUT F` writes the header of the library that `yan build` makes of F, for C99, C11 and C++11. It has each export with its doc, which parameter it takes the memory of, what its status means and which function frees what it wrote; each type that these need, with its size, alignment and offsets checked when C compiles it; and the functions of the `yan_world` where an export takes one. A type is called by the name of the package, or of the file where there is none, then its module and its own (`shapes_plane_Box`), so no other type's name changes it. Types of Yan itself have names that the headers of all libraries share (`yan_str`, `yan_list_i64`, `yan_option_f64`), each behind a guard. A type without bytes is left out, since C has none.

**Bindings.** `yan bind --lang rust` or `python` generates from the export set: a Rust `-sys` crate plus a safe crate (slices, lifetimes from `from`, Drop, Result, Send and Sync); a CPython extension.

**Python extensions** are built on the CPython Limited API: abi3 wheels (3.12+) and abi3t wheels (3.15+), the PEP 793 entry point, PEP 697 type data, vectorcall and `.pyi` stubs. Modules whose exports are Sync or `uses none` declare `Py_MOD_GIL_NOT_USED`. Scalar views use the buffer protocol, tables and columns the Arrow PyCapsule interface, arrays DLPack. `fail E` raises a generated exception class; a panic aborts.

**Shipping (R640).** `yan build --wheel` writes the abi3 and abi3t wheels with PEP 740 attestations derived from the version's provenance, for PyPI trusted publishing. The `yan` PyPI wheel (18.8) is also a PEP 517 build backend, so `pip install` of a source distribution fetches the pinned toolchain and builds. The published `yan-build` crate lets a Rust `build.rs` run `yan build` and link the generated `-sys` crate.

### 12.8 Linking

The manifest's `native` table sets static or dynamic linking per target and may list C sources, compiled with the toolchain's pinned clang (section 19.5). Windows imports need no import libraries. Native libraries that first-party packages bind (ICU4X for `@yan/i18n`) ship inside the toolchain, built reproducibly with it under the audits of 19.6; packages carry no Rust sources or prebuilt binaries (R639). Internal symbols are hash-mangled with hidden visibility; duplicate export names are E909 at link time, as is an export with an extern item's name (R1656). `@weak` gives an `Option[fn ...]`.

### 12.9 Inline assembly

Inside `unsafe`, `asm(template, operands..., options...)` with operands `in(reg) e`, `out(reg) name: T`, `inout(reg) place`, `lateout(reg) name: T`, an explicit register such as `in("eax") e`, `clobber_abi("C")`, and the options `pure`, `nomem`, `readonly` and `nostack`. The compiler checks operand types (scalars and `Vec`, E910) and register classes for the target (E911), and lowers to LLVM inline-asm constraints. Assembly that breaks its operands or options is UB (6.7).

### 12.10 Audit and scope

`yan audit` lists every extern block, `safe` item, `uses none` claim, `unsafe impl`, `unsafe fn` with its `pre` lines and each call site's `unsafe` block (R1017), hand edit to an imported module and `@export` with its symbol and types (R1719), and model-authored changes to any of them. Out of scope for 0.1.0: direct C++ interop (use C shims), dylib plugins that pass Yan Core types, and Component Model exports (an M4 candidate). An `@yan/sandbox` package (C compiled through wasm2c, RLBox style) may follow 0.1.0.
