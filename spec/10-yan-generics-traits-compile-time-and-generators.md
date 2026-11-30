## 10. Yan: generics, traits, compile time and generators

### 10.1 Generics

Functions and types take type, `Nat`, axis and dimension parameters, user-defined types included (`SMatrix[R, C, T]`, `Fixed[I, F]`). Bounds are traits. Generic code is type-checked once, generically, and monomorphized per instantiation. `dyn Trait` is the only runtime polymorphism: a value plus a vtable, opted into explicitly.

**Inference budget.** Inference is local and bidirectional, in the surfaces only. There is no overloading on return type, and literal typing is bounded. A case that would need exponential search is E241 asking for an annotation, never a slow compile.

**Named argument packs.** A parameter `**fields: Expr[_]` collects keyword arguments into an anonymous record whose type stage 0 can read, so a library function can return a type computed from argument names (typed `agg`, `select`, `with_columns`).

### 10.2 Traits

- A trait declares functions whose first parameter is `self`, of type `Self`. Default bodies are allowed.
- **Associated types.** A trait may declare type members, `type Item`, which each impl fixes once. There are no generic associated types and no associated constants; lending iterators use `from` (4.5). The iteration protocol is `trait Iterator { type Item; fn next(inout self) -> Option[Item] }`, and `for` desugars through `IntoIter`. Adapters are lazy with guaranteed fusion, and an exhausted iterator keeps returning `None`.
- **Coherence.** `impl Trait for Type` is legal only in the module that declares `Trait` or the one that declares `Type`. Overlapping impls are E220. There is no specialization.
- Trait resolution happens entirely at compile time, except for `dyn`.
- **`dyn Trait` representation (R1004).** A `dyn Trait` value is an owned pair: the data, boxed through the bound `alloc`, and a vtable pointer. The vtable holds drop, size, align and the trait's methods in declaration order, and is generated per (type, trait) at monomorphization. A coercion from a concrete `T: Trait` to `dyn Trait` is explicit, a method call is one indirect call, and dropping the value runs the vtable's drop and frees the box. `let` and `inout` parameters of type `dyn Trait` pass the pair without copying.
- **Object safety (R1005).** `dyn Trait` is legal only when the trait has no generic method, no associated type without a fixed value in the `dyn` type, and no `Self` in a parameter or result position other than the receiver, except in a method marked `where Self: Sized`, which is not callable through `dyn`. Otherwise E333.
- **Method resolution.** `x.f(...)` always resolves a function, by the order of section 17.2: the type's module, then the current module, then the prelude, first match wins (R1028). A function-typed field is called as `(x.f)(...)` (SQ8). Two functions of one name at one step are E250.

### 10.3 Operators

Surface operators resolve to trait functions: arithmetic to `Num` (and `Field` for `/`), `**` to `Pow`, `//` and `%` to `Num`, comparison to `Eq` and `Ord`, `@` to `MatMul`, `& | ^ ~ << >>` on integer types to `Bits`, and `+` on strings and lists to `Concat`. T \* S, S \* T and T / S for a scalar S resolve to Scale\[S\], which std implements for Quantity, Array, Vec and Duration by integers, and which leaves Num for rings and fields (R439). User types may implement these traits, and only these. No other operator overloading exists.

Indexing a user type, `x[k]` and `x[k] = v`, resolves to `Index[K]`, whose `at` is a subscript (4.4, R457).

### 10.4 Compile time (stage 0)

**Code generation** is only specialization of ordinary functions on stage-0 values: `comptime` parameters, `comptime for` (unrolls over a stage-0 sequence) and `comptime if` (checks only the taken branch). There are no quotes, splices, AST values, token streams or syntactic macros in Yan Core, Yan Agent or Yan. A plain `if` on a stage-0 condition is folded with both branches checked. Every function with a compile-time parameter is monomorphized per distinct stage-0 argument. Its body is checked in two phases (R346): code that does not depend on stage-0 values is type-checked once, generically, at the definition; code that does (a type computed by a stage-0 call, or a branch of an if on a stage-0 condition) is checked at each instantiation, and an error there is E272, reported with the instantiation site and the stage-0 backtrace. Embedded DSLs are `comptime` string parameters parsed at stage 0, with diagnostics placed inside the literal.

**Stage-0 language.** Stage 0 runs checked Yan Core on the abstract machine (6.1) with target semantics (width, endianness, layout), strict IEEE floats and no `@fast_math`. It rejects `unsafe`, `Ptr`, `extern`, `asm`, atomics and `Vec` intrinsics (E268); `par` runs under `sequential`. A stage-0 panic is E260, with a stage-0 backtrace and the use site.

**Limits.** Deterministic per-evaluation budgets: 50 million stage-0 steps (R487), 1 GiB heap, call depth 1,000 (E261 when exceeded). `@limit(stage0_steps: n, stage0_heap: n, stage0_depth: n)` raises them for one item. There is no wall-clock limit.

**Stage-0 steps (R487).** A stage-0 step is one executed call, one loop iteration or one allocation of checked Yan Core, counted the same by every evaluator. The step budget, `@limit(stage0_steps: n)` and `--stage0-profile` count these steps, so a compiled stage-0 evaluator raises E261 at the same point as the bytecode interpreter.

**Capabilities.** Stage 0 gets only `alloc` (a stage-0 arena), `embed(path)` restricted to the package root with its content hash recorded (E267 outside it, checked on the symlink-resolved path, R677), and `diag`: `compile_error` (E270) and `compile_warn` (W816), optionally at a span inside a string-literal argument. Stage 0 is therefore hermetic and deterministic.

**Materialization.** Only materializable values cross into run time (E262 otherwise): scalars, `Str`, `Bytes`, arrays, `List`, `Map`, `Set`, and records, sums or tuples of them, emitted once as read-only data. A materialized Map or Set carries an index built at compile time with a stable hash, independent of the run-time hash seed (R346). A `Type` crosses only as a monomorphization argument. `Rc`, `Arc`, function values and handlers do not cross.

**Closure-free.** A function value passed as a compile-time parameter is always specialized into its caller and never exists at run time as a closure or indirect call (E263 otherwise).

**Type functions.** A function returning `Type` is pure and memoized; it can be used in type position, and type identity is (function, stage-0 argument hash). New nominal types come from `record_type`, `sum_type` and `newtype`, which take reflection records and are checked like declared types (R941). A function returning `Type` is a stage-0 function: it may be defined in Yan Core and Yan, its body is checked once at the definition, and a call is allowed only at stage 0 (in a type position, in another such function, or under `#`), else E262. An application may appear in any type position (a field, parameter or return type, a type argument such as `List[f(T)]`, a `let` annotation); its arguments are stage-0 expressions (literals, stage-0 constants, types, calls of stage-0 functions) (R942). Each distinct application runs once; an application that names another application's alias runs after it, and one that depends on its own result is E261, not a hang. `type X = f(args)` names an application. The result is declared like a written type: the name in the reflection record is the type's name, joins the module's names (E265 when taken, including a sum's variants) and is the target of `X`; `layout` in the argument is ignored and annotations are kept. A reflection record with two fields or two variants of one name panics at stage 0 (E260). Yan Agent applies type functions but does not define one (E283).

**Reflection.** `info(T)` returns a non-exhaustive `TypeInfo` sum (`Record`, `Sum`, `Newtype`, `Scalar`, `Array`, `View`, `Fn`, `Trait` and so on, with annotations and layout). At stage 0 a `Type` is an opaque handle to a resolved type (a nominal path with its type arguments, a built-in with its arguments, or a reified type with its identity). A type expression where a `Type` parameter is expected is a handle; handles compare by type identity, so an alias and its target are one type, and hash structurally. A handle to a parameter of a generic declaration is identified by its declaration and its position: the handle in `params` and the one a field's `ty` names are the same handle, two parameters of one declaration differ, and parameters of different declarations are never equal. Parameter handles appear only in the reflection of a declaration over its own parameters; on an instance, `params` and field types hold the arguments (R1179). A `Type` crosses into run time only as a monomorphization argument: a handle written outside stage 0, or a stage-0 value holding one, is E262 (R939). The shape of `TypeInfo` is in `std.meta` (17.3). `info(f)` gives a signature, parameter names, `uses`, `fail` and doc string, never a body. `info(m)` of a module lists the declarations and aliases its caller can name (R1175, 17.3). `implements(T, Tr)` tests conformance, including the auto traits read-only. `x.(f)` is a field place named at stage 0 (R1171): `f` is a stage-0 `FieldInfo`, bound by a `#for` over a `List[FieldInfo]`, and elaboration reads its `name` and rewrites the expression to the ordinary place `x.name` before type and ownership checking. It is a read, an assignment target or a borrow as `x.name` is, its type is the declared type of that field in the type of `x`, not `f.ty`, and its span is that of the written `x.(f)`. Only `name` is read, so a `FieldInfo` built by hand grants nothing. A type with no field of that name is E203 at `x.(f)`; a field not visible from the access module is E264 at `x.(f)`, the check of 3.5 (R1159) reported under the reflection code, and inside an instantiation it keeps its code and carries the instantiation site. An `f` that is not known at stage 0, or a `#for` that reflects on its target over a sequence that is not a `List[FieldInfo]` known at stage 0, is E291 (R1172). Reflection is access-checked at the call site (E264), and the call site is the access module of the request (R1168): the module whose source holds the `info(...)` call or the `x.(f)`, so a stage-0 function or type function defined in module `a` and applied from module `b` reflects with the access of `a`, and the result of a type function depends only on the function and its arguments (R143). In a `derived` body it is the module of the type that carries `@derive`. Items an attribute function returns are checked as if written in the module of the annotated declaration, while an `info(...)` call in the attribute function's own body has the module that body is written in. A type reified by `record_type`, `sum_type` or `newtype` is declared, for visibility, in the module that holds the reifier call. Reflection values are stage-0 data and may be passed to any module; access does not travel with them.

**Derives.** A trait may define one `derived` body over reflection. `@derive(Tr)` instantiates it for the type with the defining module's access, then specializes it. `Eq`, `Ord`, `Hash`, `Show`, `Default`, `Wire`, `Num` (for newtypes over numeric types) and `Cli` (R694) are std traits with `derived` bodies. Deriving a trait without a `derived` body, or an auto trait, is E269. Deriving `Eq`, `Ord`, `Hash`, `Show` or `Wire` on a record or sum with a field whose type does not implement the trait is E282 (R872), reported once per offending field at the field's type annotation (R873); a field of a user class reads "does not derive `Tr`".

**Attributes.** A user attribute is either a typed annotation (an inert materializable value read through reflection) or an `@attribute` function `Fn(DeclInfo, ...) -> List[Decl]` that may only add impls, reified types and const items, which are then checked like any others. It never rewrites or removes the declaration and cannot emit extern items, exports or built-in attributes (E266). A function marked `@attribute` with another type is E288.

`@f(args)` on a record, sum, newtype, trait or function applies the attribute function `f` to it; on any other declaration it is E289. `DeclInfo` (17.3) gives the declaration's name, its module and a `Subject`: the `Type` of a type declaration, read with `info`, or the `FnInfo` of a function (R1157). The `Type` of a generic record or sum is the declaration applied to its own type parameters, `Pair[T, U]` for `type Pair[T, U]`: `info` lists the parameters in `params`, field types name them, and `derived_impl(tr, ty)` is the impl that `@derive(tr)` on the declaration gives every instance (R1174). Fields and variants take typed annotations only. The parameters after the first are the attribute's arguments: `@f(args)` calls `f(d, args)` at stage 0, the arguments are stage-0 constant expressions checked as for any call, defaults included, and `@f` alone passes none (R1158). The function is named as any item is: `@f` is one of the module's own, and `@m.f` is the attribute function `f` of module `m`, a sibling's or a dependency's, through a `pub use` as well, under the visibility rules of 3.5 (E287 at the application) (R1166).

A `Decl` is an opaque stage-0 value that only `std.meta` builds: `type_item` declares a reified type under the name in its reflection record, `const_item` a constant whose value must be materializable (E262), and `derived_impl(tr, ty)` the impl that `@derive(tr)` on `ty` gives (E269 when `tr` has no `derived` body). An impl's bodies come only from a `derived` body; no stage-0 value denotes an extern item, an export, a removal or a rewrite (R1153).

Each application runs once, as one stage-0 call under the stage-0 limits (`@limit` on the declaration raises them), after the module's declarations resolve. It sees the declaration as written and no item that an application generated, so the result is the union over applications and their order does not matter. Attribute functions do not run on generated items. Generated items join the declaration's module with its visibility and are checked like written ones: a taken name is E265 and a second impl of a trait for a type is E220, each at the application. `info` inside an attribute function is access-checked against the function's own module (E264), while the `derived` body behind `derived_impl` has the access `@derive` gives it (R1154). Another module names a generated item through the declaration's module, as `m.x`, wherever it could name the declaration; where it could not, the name is E287 (R1167).

E266, at the application, rejects what remains writable: a `type_item` or `const_item` named as the declaration (a rewrite, before E265); a `derived_impl` for a type that is neither the declaration nor a type the same call reified; and a reified type whose annotations name a built-in attribute of 10.6 or an `@attribute` function (R1155).

**Hygiene.** Names in `derived` bodies and attribute functions resolve where they are written. Reified names are collision-checked (E265). Generated items have stable paths (`Point.derived.Eq`, and `Point.attr.f.Name` for the item `Name` that `@f` on `Point` added, R1154); `yan expand` and the MCP `query` tool print them.

**Incremental evaluation.** Each stage-0 call is a query keyed by the callee body hash, argument hashes, embedded file hashes and the hash of every `TypeInfo` field read, with early cutoff and local and remote caching. The 0.1.0 evaluator is a bytecode interpreter; `yan check --stage0-profile` reports steps and cache hits.

**Surfaces.** Yan Core spells stage 0 `comptime`; Yan writes `#for`, `#if` and `#expr` (L5). Yan Agent has compile-time parameters in generic brackets and may apply derives, annotations and attribute functions, but cannot define reflective code; a Yan Agent function marked `@attribute` is E283 (R1156).

### 10.5 Generators

Generators are the only control handlers. A generator (Yan L5 `gen name(params) -> T = body`, Yan Core `gen`) yields `T` with `yield e` and ends with `return`. Calling it returns an `Iterator` with `Item = T`, second-class when it borrows a parameter. It compiles to a state machine and yields only from its own body (E141 for `yield` elsewhere). There are no general one-shot continuations, no fiber stacks, and no `effect`, `handle` or `resume`; user capabilities are `@capability` traits bound with `with`. Yan Agent MUST NOT declare generators. A generator cannot fail: Iterator.next has no failure type, so a fallible step yields a Result (R379).

### 10.6 Built-in attributes

| Attribute | Effect | Layer |
| --- | --- | --- |
| `@derive(T, ...)` | instantiate `derived` bodies | L1 |
| `@layout(...)` | fix layout (5.2) | L4 |
| `@export`, `@export(name=...)` | export with the C profile (12.7) | L0 |
| `@weak` | weak import, gives `Option[fn ...]` (12.8) | L6 |
| `@capability` | the trait may appear in `uses` | L2 |
| `@splittable` | capability splits per `par` branch | L3 |
| `@output_only` | every operation of the capability trait returns `None` and declares no `fail`; the capability may run live under `replay` (7.6, R1148); an operation that returns a value or declares `fail` is E338 (R1149) | L3 |
| `@shared` | capability is used by concurrent branches at once, by let access (7.1) | L3 |
| `@linear` | values must be consumed exactly once by a `sink` function such as `close` (E412), except on a path already propagating a failure, where the handler's release intrinsic frees them (R443) | L4 |
| `@non_exhaustive` | outside the package, matches need a wildcard and literals and destructuring need `..` (20.6) | L1 |
| `@prove` | module (written @@prove at the top of the file, R466) or function uses the `prove` level | Contracts |
| `@forbid(rc, alloc, copy, panic)`, any subset (R447); on a module as `@@forbid` (R820) | proof obligations (5.7) | L4 |
| `@vectorize` | `par for` bodies run in SIMD lanes, as a proof obligation (5.7, R624) | L4 |
| `@access(...)` | access pattern of a kernel, extern or engine item, used for fusion; binding syntax in 11.2 (R627, R952) | L4 |
| `@inline`, `@cold` | optimization hints | L1 |
| `@unordered`, `@fast_math` | relax determinism; require `uses nondet`; also as `with unordered:` and `with fast_math:` blocks (7.7, R821) | L3 |
| `nonblocking` | marks a foreign call that does not block; every other foreign call blocks (9.7, R447) | L6 |
| `@reentrant` | actor handler may interleave (9.6) | L3 |
| `@explore` | run the test under `explore` (6.9) | L3 |
| `@limit(name: n, ...)` | raise a hard limit for one item | L1 |
| @multiversion(target, ...) | compile once per target, select at process start (11.3, R386) | L4 |
| `@expect(code, reason="...")` | the only lint suppression; W810 if it suppresses nothing | L0 |
| `@deny(code)` | make a W8xx lint an error inside the item in every build mode (18.2, R797) | L0 |
| `@deprecated(since, note)` | warn at uses (W815); `yan fix` inlines forwarders (20.5) | L0 |
| `@preview("name")` | unstable; use needs opt-in (20.6) | L0 |
| `@since("0.1.x")` | std API version (20.3) | std |
| `@derivative(f)` | custom differentiation rule (11.5) | L1 |
| `@attribute` | the function is an attribute function, applied as `@f(args)` to a record, sum, newtype, trait or function (10.4) | L5 |
| other std attributes | @kernel, @interrupt, @task, @stack (17.1); @cases, @test\_support, @trace, @schedule (18.4); @plan (11.9); @messages, @mf2\_function (17.9); @diagnostic, @trusted\_input, @wire, @cli, @durable, @remote and @fip are each defined in the section that introduces them (R377) | as defined there |
