## 5. Yan: memory, layout and allocation

There is no tracing garbage collector and no implicit reference counting. Every value has exactly one owner and is destroyed at a statically known point. Reference counting exists only inside the library types `Rc[T]` and `Arc[T]`, which a program uses explicitly. Under mutable value semantics no reference cycle can be built without `Rc` or `Arc`; `Weak[T]` breaks cycles where a program builds them.

### 5.1 Representation

- A type is *trivially copyable* if it contains no heap-backed component and no `RawCell`. Such values live inline and are copied bitwise.
- Heap-backed values (`Str` above 23 bytes, `Bytes`, `List`, `Map`, `Set`, array buffers, boxed recursive variants, closures with heap captures) are a pointer to a block with no count header. `copy x` allocates and deep-copies; nothing else copies a heap block. Mutation is always in place.
- `Rc[T]` and `Arc[T]` hold an immutable `T` behind a count (`Arc`'s is atomic). `make_mut(&r)` copies the block if the count is above 1; this is the only copy-on-write in Yan and it is visible at the call.
- The variants of a sum share their bytes in memory (R1593). Sums use niche optimization: where one variant alone has fields and these have invalid bit patterns to spare, the tag is in those patterns, so `Option[T]` costs no extra space when `T` has one (`bool`, `char`, refined integers, `Ptr`, Owned, a block). Only the `Option` layouts of section 12.4 are guaranteed.
- `Map` and `Set` iterate in insertion order (section 7.7).

**Copying a closure (R1419, RFC 0173 D4).** A closure's environment block carries a copy thunk beside its drop thunk, both over the captures the environment owns. A copy of a closure (`copy f`, a `let` capture of a closure by another closure, the `old_` snapshot of a closure parameter) has the same code and a new environment that owns copies of those captures, closures among them, to any depth; each copy is dropped once and frees only what it owns. Every backend copies it; native code does not refuse it.

### 5.2 Layout

Default layout is unspecified: the compiler reorders fields to minimize padding. Layout attributes (Yan L4) fix it:

| Attribute | Layout |
| --- | --- |
| `@layout(c)` | the target C compiler's layout, quirks included; required for every type that crosses an FFI boundary |
| `@layout(ordered)` | declaration order with natural alignment, identical on every target |
| `@layout(transparent)` | same layout and ABI as the single non-zero-size field |
| `@layout(packed(n))` | declaration order, alignment capped at n |
| `@layout(align(n))` | alignment raised to n |
| `@layout(bits(uN))` | fields packed LSB first into a `uN`; field widths MUST sum to N (E908) |

C bitfields are reached only through generated accessors (section 12.3).

**Layout classes and queries (R1232, RFC 0083 D1, D3).** A layout is portable, a function of the type alone: a scalar, a newtype of one, and a record or sum whose `@layout` is `ordered`, `packed`, `align`, `transparent` or `bits` over portable fields. It is target, a function of the type and the target's C ABI: `Addr`, `Ptr`, `Owned`, the `Option` of a pointer (12.4) and a `@layout(c)` type. Every other type has default layout: an unmarked record or sum, a tuple, a closure, `str` and the std containers. A capability and `dyn Trait` have no layout. `core.mem` has `size_of(t: Type) -> int`, `align_of(t: Type) -> int` and `offset_of(t: Type, field: str) -> int`, stage-0 functions folded before any backend runs, so every backend gives the target's value. They take a portable or target type; a type of default layout only in an `ffi` module or std (E914 elsewhere); never a capability or `dyn` type (E915). `offset_of` of a name that is not a field of the record, or of a sum, is E203. The three names are the same on every surface.

**Scalars (R1233, D4).** `iN` and `uN` occupy N bits rounded up to a power-of-two byte count, capped at 16, aligned to their size; `int` is 8. `f16` and `bf16` are 2, `f32` 4, `f64` 8, `f128` and `dec128` 16; `bool` is 1, `char` 4 and `Unit` 0 with alignment 1. A pointer-width type takes the target's pointer size and alignment. The target is the host, or the one `--target` names: `wasm32` has 4-byte pointers and the C types of clang's `--target=wasm32`.

**Fixed layouts (R1234, D5).** `ordered` places the fields in declaration order, each at the next multiple of its alignment; the type's alignment is the greatest field alignment and its size is rounded up to it. On a sum, `ordered` is a tag, the smallest of `u8`, `u16` and `u32` that holds the variant count or the `uN` of `ordered(tag: uN)`, then each variant's fields placed in order from one offset, the tag's end rounded up to the greatest variant alignment; `c` is the same with a `u32` tag. `packed(n)` caps the alignment of each field and of the tag at n; `align(n)` raises the type's alignment to n; either alone implies `ordered`. `transparent` has the size and alignment of its one non-zero-size field, every field at offset 0.

**Bit records (R1589).** A `@layout(bits(uN))` record is used as the record of its fields: it is built, read, written and shown by them, and the `uN` they are packed in is not observable. Yan Core has the `uN` alone, `record Flags { pub _bits: u16 }`, so its attribute keeps the fields, lowest first: `@layout(bits(u16, on = u1, len = u15))`.

**Fixed fields (R1235, D5).** A field of an `ordered`, `c`, `packed`, `align` or `transparent` type whose own type has default layout or none (a capability, a closure, a view, `str`, an unmarked record) is E916.

**Generic fixed layouts (R1510, RFC 0209 D3).** A field whose type mentions a type parameter of its record or sum is judged for E916 with each type parameter standing for a portable type: `v: T` is legal, `v: List[T]` is E916. An instance has the greatest class of its instantiated fields: `core.mem` folds the size, alignment and offsets of `Pair[uint32]`, and `Pair[str]` has default layout, so asking for it is E914 and a `Pair[str]` field of a fixed layout is E916.

**Packed fields (R1236, D5).** An inout argument `&x.f`, where `f` is a field of a `packed(n)` type and the field's alignment exceeds n, is E917: an inout place assumes its type's alignment. Copy the field out, update the copy and store it back.

**Packed places (R1508, R1509, RFC 0209 D1, D2).** A place's guaranteed alignment is the least n of every `packed(n)` record on its path from the root local, through fields, tuple components and list elements. An inout borrow of a place whose type's alignment exceeds it is E917 at any depth: an `&` argument (`&x.h.f`, `&xs[i].f`) and the receiver of a method whose `self` is `var` (`x.h.grow()`), called directly or through a trait (R1508). A `let` argument, a `self` receiver that is not `var`, a pattern binder and a `let` binding of such a place read a value and are not E917; a backend whose layout under-aligns the place gives the reader an aligned copy (R1509).

**Layout arguments (R1237, D5).** `@layout` arguments that name two of `ordered`, `c`, `transparent` and `bits`, give `packed` or `align` to `transparent` or `bits`, give both `packed` and `align`, give an n that is not a power of two, put `transparent` on a type without exactly one non-zero-size field, or give a record a tag, are E918.

### 5.3 Ownership passes

`yan-opt` MUST run these after monomorphization and static handler resolution, in order, each from Yan to Yan Core (R773):

1. **Drop elaboration (R770).** Drops are placed at scope exit in reverse declaration order (a `with` guard binding is its own scope, R1036), temporaries at end of statement (R1588); moved-from values are not dropped (SQ14). Afterwards every non-copy local is consumed or dropped exactly once on every path, including the failing edge of `?`, whose drops are written as a drop list on the `?` form (R871); arguments passed by `sink` are consumed by the call and not listed. Where a move is conditional, the pass puts the drop on the branch or join-point edge where the value is still owned, unless that would drop a type with custom `Drop` (R343) or a `@linear` type earlier than 5.4 allows; then it writes a drop flag as an ordinary `var _dN: bool`, cleared at the move, and `if _dN { drop x }` at scope exit. A part that moved out of a local is owned apart from it: every drop of the local lists the parts that have moved (`drop x except (a.b)`, 3.5), and a part that moved on some paths only has a flag of its own, whatever its type (R1590). The post-optimization check accepts exactly these patterns. Where a value is owned, and where a flag is needed because ownership depends on the path, are the maybe-owned and must-owned facts of the same analysis the checker and the elaborator use (R961, R963).
2. **Drop specialization.** `drop x` of a statically known variant becomes drops of its fields.
3. **Reuse analysis.** When a uniquely owned block of size n is dropped and a block of size n is then allocated in the same function, reuse it in place (`reuse x as Ctor`). Unique ownership makes this check static.

**Borrow lowering** is a `yan-mir` step, not a Yan pass: `let` parameters and views pass by pointer or by value as section 4.1's lowering column says, with no ownership operations (R773).

### 5.4 Drop order and cleanup

Locals drop in reverse declaration order, record fields in declaration order, and collection elements front to back. A local whose fields partly moved out drops the others in its own place in that order (R1590), and a whole assignment to it drops them first. A value that no name holds drops when its statement ends, last made first, and `let _ = e` drops `e` at once. What a condition made, of an `if` or a `while` or on the left of `and` or `or`, drops before the code it decides on runs; what the subject of a `match` or the iterable of a `for` made drops after the statement, since the arms and the body view it (R1588). A type with no custom `Drop` anywhere inside it frees only memory, which R385 makes unobservable, so the optimizer MAY drop it at its last use instead (R770). The children of a `par` block drop before the block exits. A panic aborts without running drops (section 8.3). Cleanup that can fail is an explicit `close() -> () fail E`. Dropping a value of a `@linear` type that was not closed is E412 (R443), except on a path that is already propagating a failure, where the handler's release intrinsic frees the native resource without user I/O. Whether a `@linear` value is still owned at an exit is the maybe-owned fact at that exit (R963). A record or newtype whose field, a sum whose variant's payload, or a tuple whose part holds a `@linear` value at the instance's type arguments is `@linear` itself, attribute or not: it is consumed exactly once (E412), by taking out its fields or tuple parts that hold one, as from a `@linear` record (4.2), or by a `match` arm whose pattern binds every part that holds one (an arm that leaves one to `_` or `..` consumes nothing), and it has no `Drop` (E421); a recursive type ends the walk where it meets itself again. A built-in or std container is not, as whether it still holds an element is a run-time fact; its copies are E428 (R1534) (R1533).

**Drop (R343).** A type gets custom destruction only by implementing `trait Drop` with `def drop(var self)`, which runs once when the value's owner drops it. The body runs first, on the whole value, and then the fields it leaves are dropped (R1583). A copy would run it twice on the same resource, so a copy of a value whose type has its own `Drop`, or of a value that holds one, is E428 (4.2). A `drop` body is infallible, uses no capability except `alloc`, does not block and is not a cancellation point (E421 otherwise). Releasing a native resource, such as closing a file descriptor, is an intrinsic of the handler that created the resource, not a capability call. A `@linear` type MUST NOT implement `Drop` (E421). A write drops what its place holds (4.2), so a write of a binding, an `inout` parameter included, or of a field that may still hold a `@linear` value is E412; the right side is consumed first, so `c = again(c)` writes over nothing (R1594). Because a drop has no effect other than freeing memory and native resources, which task runs the final `Rc` or `Arc` drop is not observable.

### 5.5 Allocators and arenas

All allocation goes through the `alloc` capability (section 7.1), which decides whether code may allocate at all. `alloc` is ambient: passed like any capability but never written in `uses`; `uses none` forbids it.

- Every `alloc` collection takes a type parameter `A: Allocator = Global`. `Global` is zero-size and forwards to the bound `alloc` handler.
- std ships `Arena`, `FixedBuffer`, `PoolAlloc`, `Limited` and `Tracking` allocators.
- `Arena` (Yan L4) is an ordinary value (R441). `arena.alloc(v)` takes the arena by `let` and returns `Ref[T] from arena` (4.7). A collection built over `arena.allocator()` is second-class `from arena` too, so neither may escape or outlive the arena (E414); `copy x` deep-copies a value into the enclosing allocator. Dropping the arena frees all of it in one step. Yan Agent has no arenas.

**The Allocator trait (R1283, RFC 0150 D1).** `core.mem.Allocator` is an unsafe trait (10.2): `alloc(self, size: int, align: int) -> Ptr[u8] fail OutOfMemory`; `unsafe resize(self, block: Ptr[u8], size: int, align: int, new_size: int) -> bool`, which grows or shrinks in place and never moves, by default `false`; `unsafe remap(self, block: Ptr[u8], size: int, align: int, new_size: int) -> Ptr[u8] fail OutOfMemory`, which may move, by default `resize` or else allocate, copy `min(size, new_size)` bytes and free; and `unsafe free(self, block: Ptr[u8], size: int, align: int)`. `self` is taken by `let`. Sizes and alignments are the values of `size_of` and `align_of` (5.2). Implementing it is `unsafe impl` (L6), legal only in std and `ffi` modules (E901) and listed by `yan audit`; naming an allocator as a collection's `A` or through `arena.allocator()` is L4. The interface of the `alloc` capability is `Allocator` (7.1). Yan Agent has no `Allocator`; its collections take `Global`.

**Allocator contracts (R1284, D2).** The caller: `size` and `new_size` are positive, `align` is a power of two, and `size` rounded up to `align` is at most the largest signed value of the target's address width; to `resize`, `remap` and `free` it passes a live block this allocator returned, with its current size and the alignment it was allocated with. These are `pre` lines, so breaking one is UB item 16 (6.7). The implementation: `alloc` and a successful `remap` return a block of at least the size asked, aligned to `align`, inside one live allocation and disjoint from every other live block of the allocator, its bytes `Uninit` beyond those `remap` keeps. `resize` returning `true` keeps the address and the first `min(size, new_size)` bytes; returning `false` changes nothing. A successful `remap` keeps the first `min(size, new_size)` bytes and kills the old block unless it returns the same address; a failed one leaves the old block live and unchanged. An implementation that breaks this is UB item 17.

**Zero-size requests (R1285, D3).** No allocator method is called with size 0. Callers use `core.mem.allocate(a, size, align)`, which returns `Ptr.dangling(align)` for size 0 without calling `a`, and the unsafe `core.mem.reallocate(a, block, size, align, new_size)` and `core.mem.deallocate(a, block, size, align)`, which treat size 0 as no block; collections and `Rc` allocate only through them. `Ptr.dangling(align)` is non-null, aligned to `align` and has no provenance: an access of zero bytes through it is defined and any other is item 2.

**Allocators across tasks (R1287, D5).** An allocator type is Send and Sync by the structural computation of R1040, and a collection over `A` is Send or Sync only if `A` is. `Global` is both, `Arena` is Send and not Sync, and an allocator holding a `Ptr` is neither until it writes `unsafe impl Send` or `unsafe impl Sync` (6.4).

**Allocation failure (R1286, RFC 0150 D4).** `OutOfMemory` is the only failure of an allocator. A handler of `alloc` reports exhaustion as `fail OutOfMemory`; it does not abort. Every growable container operation (`append`, `insert`, `extend`, `reserve`, `with_capacity`) and every whole-input read (`read_all`, `read_to_str`) aborts the process on it, and has a `try_` sibling returning `fail OutOfMemory`. A function whose allocation is bounded at compile time needs none. Freestanding code binds its own `alloc`.

**Allocation is not observable (R385).** The number, size and order of `alloc` operations are unspecified. The optimizer MAY elide an allocation whose block is never read after it is freed, merge allocations, reuse blocks (5.3), and place a block on the stack when it does not escape the function and the solver bounds its size by 4 KiB. A `Tracking` or `Limited` handler reports what happened; tests MUST NOT assert exact allocation counts except through `@forbid(alloc)`. Elision can remove an `OutOfMemory`, never cause one. R480 makes one elision mandatory: a list comprehension that is only iterated is never built. R622 and R623 add closures and std adapter chains.

**Closures without allocation (R622).** After monomorphization the optimizer infers, for each function-typed value, the set of lambdas that can reach it (lambda set specialization, PLDI 2023). A value whose set is closed is a tagged record of its captures, and a call through it is a direct call, or a switch on the tag when the set has more than one member. Such a value whose captures are not heap-backed MUST NOT allocate and MUST NOT be called indirectly, on every backend, so it passes `@forbid(alloc)`. A value whose set is open, because it passes through `dyn` or is stored in a recursive container, stays a boxed closure.

### 5.6 Data-oriented containers

`alloc` provides, beside the collections of section 17:

- `Soa[T]` (Yan Agent `soa[T]`) for any record `T`, generated at stage 0: one allocation, field segments 64-byte aligned; `view`, `span` and per-field accessors return second-class views; growth has `try_` siblings.
- `Pool[T, Tag]`, `DensePool[T]` and `Handle[T]` (u32 index, u32 generation). `get` on a stale handle returns None. A slot whose generation would overflow retires instead of wrapping.
- `Buffer` and `Bitmap`, the aligned columnar buffers shared by `Array` and `std.arrow` (section 11.8).

**Column expressions (R261).** An arithmetic, comparison or cast operator applied to a `Soa` field view returns a `ColExpr`: a second-class, non-allocating expression tree typed by its operands, so the view rules of 4.5 and E414 apply. A `ColExpr` is consumed by a reduction (`sum`, `min`, `max`, `count`, `any`, `all`), by `assign_into`, or by `collect`, which allocates and has a `try_` sibling. Consumption runs one fused loop. Overflow is checked (3.4) and reductions use the fixed tree of 9.3, so results are bit-identical at every width. Operands come from one `Soa`, or have lengths the solver proves equal; otherwise consumption fails with `LengthMismatch` before any element is read. Tables, table kernels and @yan/frame use this same ColExpr type through one trait, Subject\[R\], which Yan's implicit subject targets (R448).

**Keyed tables (R261).** `Keyed[K, T]` is a `Soa[T]` with a unique index on one field, chosen at stage 0, as in `Keyed[Str, Quote](key: .sym)`. Indexing it with a column yields a `ColExpr` of `Option[T]` rows, `or_fail(e)` turns the first miss into `fail e`, `index_many(keys)` looks up a list of keys at once (R626), and inserting a duplicate key fails with `DuplicateKey`. Joins, grouping and query plans stay with tables (11.9).

### 5.7 Proof attributes (Yan L4)

| Attribute | The compiler MUST prove, or report each violating line (E900) |
| --- | --- |
| `@forbid(rc)` | no `Rc` or `Arc` count operation is reachable |
| `@forbid(alloc)` | no use of the `alloc` capability |
| `@forbid(copy)` | no `copy` of a heap-backed value remains |
| `@forbid(panic)` | no reachable panic (bounds, overflow, contracts, exclusivity) |
| `@vectorize` (R624) | every `par for` in the function whose body is `uses none` runs its iterations in SIMD lanes on targets with vector units (9.3) |

**In-place functions (R456).** `@fip` is a proof attribute like those above (Yan L4). The compiler MUST prove that every allocation in the function is a `reuse x as Ctor` (5.3) of a block the function consumed, and that its stack is constant, with recursion only through `become`, including its constructor form (3.5). Each violating line is E900. An `@fip` function MUST NOT take an `Rc` or `Arc` by `sink`, since their blocks are not uniquely owned.
