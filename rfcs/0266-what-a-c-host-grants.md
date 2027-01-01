# 0266: What a C host grants

- Status: accepted (2027-01-01, under standing acceptance #2437)
- Research: no study (no Claude Doc). The evidence is how the C APIs of wasmtime, Deno, Lua and SQLite give
  an embedded program what it may reach.
- Rows: R1679 to R1681

## Summary

12.7 says that an export with capabilities takes a leading `yan_world *`, "built by the host from explicit
grants", and R672 that nothing else makes a host handler in a library. This RFC says how C makes one, what
each export asks of it, and what happens when a grant is missing. Closures and opaque types are the part of
#4841 that is left.

## Evidence

- **wasmtime:** `wasi_config_new` makes a configuration in which the guest has no directory, no variable and
  no standard stream. One function each adds a stream, a variable and a directory
  (`wasi_config_preopen_dir`). The guest meets a missing one as an error of the operation.
- **Deno:** an embedder passes a permission set, empty by default, with lists of paths, hosts and variables.
  Each operation asks it.
- **Lua:** `luaL_openlibs` opens every library, and a host that wants fewer opens each one it wants by name.
  A script finds out that `io` is not there where it uses it.
- **SQLite:** `sqlite3_set_authorizer` has the host judge, by a callback, each action of a statement while it
  is compiled. What is refused fails before anything ran.

In Yan a function says in `uses` all that it may reach, its callees included. So an export can ask for all of
it once, before it runs, as SQLite does. The other three have no such list, and ask at the operation.

## Decisions

### D1: how C makes a world

1. An opaque `yan_world` with a function for each kind of grant (recommended):

   ```c
   yan_world *yan_world_new(void);                          /* grants nothing */
   void yan_world_allow(yan_world *, const char *cap);      /* a capability, whole */
   void yan_world_allow_read(yan_world *, const char *dir);  /* `fs`, to read a directory and what is in it */
   void yan_world_allow_var(yan_world *, const char *var);  /* `env`, for a variable */
   void yan_world_free(yan_world *);
   ```

   `cap` is the name that `uses` has, and so a new capability needs no new function. The two with a scope are
   those that `fs.only(read=...)` and `env.only(vars=...)` take (17.6). `net`, `proc` and a scope for writes
   get theirs with their operations in native code. The name says `read` because the functions are frozen at
   0.1.0: a host that granted a directory for reading must not find one day that it granted writing.
2. A struct that C fills. Every new grant would change its size, and the C profile is frozen at 0.1.0.
3. The text of a ceiling, such as `"fs.only(read=[...])"`. A path of the host's would have to be quoted into
   a small language, which is how injections start.

A world with no grant is useful: it is what a test passes to show that a function does not get far.

- Decision: 1
- Row: R1679

### D2: what an export asks

1. Each capability in its `uses`, before the function runs and before it reads its arguments (recommended).
   One that is not granted is a `contract` panic that names it, as a `pre` that C's call breaks is.
2. Each operation, when it runs. A host would learn of a missing grant on the day an unusual path is taken.
3. A status. A function that cannot fail has none (RFC 0265 D4), and a wrong world is an error in the host's
   code, not in what it was given.

`nondet`, `shield` and `alloc` need no grant: the first two have no operation, and a library has its memory
with or without `alloc`. A foreign library has the name of its block: the code of the block runs as the host
does, so a host may want to know of it.

- Decision: 1
- Row: R1680

### D3: what a grant gives

The host's own handler, or one that `fs.only` and `env.only` make of it with every directory or variable
granted. A capability granted whole and in part is granted whole.

The world owns the handlers that it gives, and they go when it is freed. So a host may make a world for each
request, or use one world from a new thread for each, for as long as it runs.

Calls from any number of threads may use one world. It may be changed or freed when no call uses it, which
is C's to see to, as for `FILE *`.

Two shared libraries of Yan in one program each have the five functions, and the linker takes those of one for all of
the program. Where the same `yan` built both, a world of one is a world of the other. Otherwise it would lie in memory as
the other does not expect, so a world starts with a number for the build, and a call with one of another build is a
`contract` panic. A host that wants both loads them apart (`dlopen` with `RTLD_LOCAL`) and asks each for its functions.

- Decision: as written
- Row: R1679

### D4: a capability of the program

No world has a handler for a `@capability` trait of the program or of a package, as no platform has one for
`main` (R1626). Such an export is E301. It binds a handler in its body, so the capability is not in its `uses`.

- Decision: as written
- Row: R1681

### D5: the names

A library has the five functions when one of its exports takes a world: when its `uses` names any capability,
also one that needs no grant, as C passes a world to it too. An export whose name starts with
`yan_world_` is E907.

- Decision: as written
- Row: R1679

## Spec changes

12.7 gets two paragraphs, and 7.3's rule for capabilities of the program says "or an export".

## Checks

A C program (`crates/yan-cli/tests/c_library/world.c`) grants a directory and a variable, reads one file
inside the directory and one outside it from five threads, and calls with a grant missing, with a null world
and with an empty grant. It runs with the archive and with the shared library. `worlds.c` makes and frees
200,000 worlds and calls with one world from 3,000 threads, and looks at the memory it took. A library whose only
export uses `nondet` or `alloc` has the five functions.
