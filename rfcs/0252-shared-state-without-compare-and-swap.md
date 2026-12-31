# 0252: Shared state on a CPU without compare-and-swap

- Status: accepted (2026-12-31, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is what Rust, C, Zig and Go do on such CPUs, the
  Armv6-M manual, 6.2, 7.1 and 17.1.
- Rows: R1623 to R1626

## Summary

17.1 (R325) says that a CPU without compare-and-swap has the loads and stores of `Atomic[T]` alone, that a
read-modify-write there is E418, and that `critical_section`, `CsAtomic[T]` and `CsMutex[T]` serve in its
place. It does not say which CPUs those are, what a handler of `critical_section` promises, or what the
two types can do. 7.1 (R342) lists `critical_section` as a shared capability, and a program could not yet
declare a shared one.

## Evidence

- **Armv6-M (Cortex-M0, M0+, M1):** no `LDREX` or `STREX`. A load or store of an aligned word is atomic,
  one of eight bytes is two words. Armv7-M and Armv8-M have the pair for up to a word.
- **Rust:** `target_has_atomic` is a fact of the target, and `AtomicU32::fetch_add` does not exist on
  `thumbv6m-none-eabi`. The crate `critical-section` has an unsafe trait, `Impl`, with `acquire` that
  returns a restore state and `release` that takes it. A program has one implementation. `portable-atomic`
  builds the missing operations on it when asked, as a type of its own.
- **C:** clang turns `atomic_fetch_add` on Armv6-M into a call of `__atomic_fetch_add_4`, a library with a
  lock. What an interrupt handler does while the main program holds that lock is a deadlock.
- **Zig:** `@atomicRmw` is a compile error where the target has no instruction for it.
- **Go:** no such target. TinyGo masks interrupts around each operation of `sync/atomic`, unseen.

## Decisions

### D1: the target description says how wide an atomic is

1. Two numbers in the description, the widest value that the CPU loads and stores whole and the widest it
   changes in one step, 0 without compare-and-swap (recommended). E418 is read from them, so a new target
   states its CPU once.
2. A flag for compare-and-swap. It does not say that eight bytes are two words on Armv6-M.
3. Ask LLVM. The check would need the backend, and `yan check` has none.

The first target with 0 is `thumbv6m`, tier 2 of R326: its layouts and its atomics. `yan check --target
thumbv6m` and `yan run --target thumbv6m` take it, as they take `wasm32`. Code for the chip is M4.

E418 is also for an `Atomic` of a type that has no lock-free form anywhere, such as `str`, at each use of
it. Until now only a parameter's type was checked.

### D2: `@shared` on a capability trait

7.1 has it, and it was E017. Yan Core carries it as an attribute of the trait, so the checker reads one
fact. Tasks that run at once share the handler of such a capability, so a handler that is not Sync is
E417 where it is bound.

### D3: `std.embedded.CriticalSection` is an unsafe trait

`unsafe enter(self) -> bool` and `unsafe leave(self, was: bool)`.

1. An unsafe trait whose implementation answers for the whole program (recommended). A `CsMutex` is safe
   to share because no two sections run at once, whichever handler each was entered through. Only the
   author of a handler can know that.
2. A safe trait. A handler that does nothing would then make a data race out of safe code.
3. One handler for the program, named in the manifest, as `abort` is. 7.1 makes `critical_section` a
   capability that `with` binds, and a test wants another handler than the board.

The caller leaves on the task that entered, waits for nothing in between and enters no second section.
Those are obligations of a caller of two `unsafe` functions, so the types of D4 meet them once and their
users never see them. `was` is there for a chip: its handler masks interrupts and has to know whether they
were masked before.

`ProcessSection` is the handler for a program that runs as threads of one process, or as one thread: a
test on a host, or a WebAssembly module. It claims a word that the process has once. No handler is bound
before `main` on any platform. A host has no interrupts to mask, so a program that uses the capability there
says that it means its threads.

### D4: `CsAtomic[T]`

`T` is `bool` or an integer that `Atomic` takes. It has the operations of `Atomic` without orderings:
every section comes before or after every other, so there is one order. `load` enters no section, because
a load of the word is whole. The arithmetic wraps. `fetch_update` takes a total function, `(T) -> T`,
since the section cannot fail; its type says that it waits for no task and uses no capability, so it
enters no second section. `embedded.cs_atomic(v)` makes one.

Its functions are Yan code over the loads and stores of `Atomic`, so no backend knows the type.

### D5: `CsMutex[T]`

It needs a cell that holds any value. `Cell[T]` cannot be built yet (#3530), so the mutex comes with it.

### D6: the handler of a capability of the program

7.1 lets a program declare a capability, and 7.3 says that a handler is a value that implements its trait.
Every operation of one was E306, so no program could use its own (#4658), and `critical_section`, whose
trait is Yan code, is such a capability to every backend. An operation runs the method of the innermost
handler. A handler without the trait is E221, the error of any bound that a type does not meet. No
platform can have a handler for a trait that it does not know, so one that `main` uses is E301 there and not
at its first operation.

A `with` takes its handler, so something has to drop it. Two owners were weighed: the function, which drops it
with its other locals after the `with` has ended, or the body of the `with`. Chosen: the body. The handler then
ends where its binding ends, as R1036 has it for a guard, and the pass that drops a body's locals covers every way
out of it: the end, `return`, `break`, `continue`, `?` and `fail`.

A capability whose trait another module of the package declares is still E017 (#5046).

## Consequences

- A program that uses `Atomic.fetch_add` checks for `thumbv6m` only after it says `CsAtomic`. The cost, a
  section where other CPUs have one instruction, is then written in the program.
- The method of a std type that is written in Yan is found as that of any type is (R1028).

## Spec changes

6.2, 7.1 (R342), 7.3, 17.1 (R325), 5.2 (the target), 3.5 (the attributes of Yan Core).
