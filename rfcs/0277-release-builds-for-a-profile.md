# 0277: Release builds for a profile

- Status: accepted (standing acceptance of 2026-11-30, #2437; decided 2027-01-02)
- Research: none; the evidence is in the items
- Rows: R1703, R1704

## Summary

A program built with `yan build --release --instrument` counts which branches it takes and writes the counts as it ends.
`yan profile --merge` makes one profile of such files and pins its digest in `yan.lock`. `yan build --release --pgo`
makes the program again with that profile, so LLVM knows which code runs most.

RFC 0242 D6 decided that the counts and the format are LLVM's own and that `yan.lock` pins the profile. This says how
each part looks to a user.

## Decisions

### D1: the commands

Options:

1. Three steps with a file between them: build, run, merge, build (recommended).
2. `yan profile --pgo FILE -- ARGS`, which builds, runs once and merges.
3. A profile of a fixed name beside `main`, which a build reads by itself, as `default.pgo` in Go.

A profile should come from the load that the program really has: several runs, on other machines, or a service that runs
for days. Option 2 holds one run on this machine. With option 3 a file that somebody adds changes what a build writes
without a word in the command; `yan build` has no other input of that kind. Option 2 can be added over option 1 later.

- Decision: option 1, 2027-01-02
- Rows: R1703, R1704

### D2: where a program writes its counts

LLVM's default is `default.profraw`, which each run writes anew. With the process in the name each run has a file, and
a service under a supervisor fills its directory. LLVM can also add a run to the file that is there, under a lock, when
the name has the number of the program (`%m`). Another build of the program has another number, so the two never mix.

- Decision: `yan-N.profraw` in the directory the program runs in, to which each run adds, 2027-01-02. LLVM's own
  variable `LLVM_PROFILE_FILE` names another place.
- Row: R1703

### D3: where LLVM counts

Options: count in the program as the generator writes it, or after a first round of simplification, as `clang` does to
have fewer counters.

Instructions of four programs of the gate with a profile of the tuning input, run on the check input, by callgrind
(x86-64, commit d92a0799 with this change, 2027-01-02):

With LLVM's own rule for cold code, which D4 changes:

| | no profile | counted at once | counted after `sroa,early-cse,simplifycfg,instcombine` |
|---|---:|---:|---:|
| graph | 198.6 M | 192.3 M | 206.4 M |
| json | 761.7 M | 748.5 M | 750.0 M |
| lexer | 140.8 M | 141.8 M | 151.0 M |
| query | 670.6 M | 621.4 M | 638.3 M |

The first round moves the later passes too: with it and no profile, lexer takes 154.2 M. Only the build that counts pays
for more counters.

- Decision: at once, 2027-01-02
- Row: none

### D4: what is cold

LLVM calls code cold whose count is among the last 0.0001 percent, and a program's start is always there. It makes such
code small and inlines nothing into it or from it, also a function with one caller. In nbody the list of five planets is
made once. Without its function in `main`, LLVM no longer knows that the loops run five times, and the program takes 57
percent more instructions.

Options: LLVM's rule, or only code that never ran is cold.

Instructions as above, all eight programs:

| | no profile | LLVM's rule | never ran |
|---|---:|---:|---:|
| graph | 198.6 M | 192.3 M | 191.5 M |
| json | 761.7 M | 748.5 M | 746.7 M |
| lexer | 140.8 M | 141.8 M | 140.3 M |
| matmul | 299.1 M | 305.1 M | 298.2 M |
| nbody | 896.5 M | 1404.9 M | 896.5 M |
| query | 670.6 M | 621.4 M | 593.4 M |
| ring | 1515.6 M | 1443.3 M | 1414.6 M |
| sieve | 1072.5 M | 1075.0 M | 1075.0 M |

- Decision: only code that never ran is cold, in the generator and in the link, 2027-01-02
- Row: none

### D5: the pin

Options: pin by `yan lock`, by `yan profile --merge`, or by the build that reads the profile.

`build` reads the lock and never writes it (R896). `yan lock` would have to look for profiles. The command that writes
a profile knows its bytes, as `yan ffi import` knows those of a module it writes, and that one pins too. A profile made
elsewhere is pinned by a merge of that one file.

- Decision: `yan profile --merge` writes a `[[profile]]` table with the path from the package's root and the SHA-256. A
  build with a profile that is not pinned, or that has another digest, is E020. Outside a package there is no lock and
  nothing to hold the profile to. 2027-01-02
- Rows: R1703, R1704

### D6: a program that changed since

LLVM compares the branches of each function with those of the profile. A function that changed is made as without a
profile. The program is right either way, since a profile only says what runs most.

Options: an error, a note, or silence. An error would ask for a new profile after each change. With silence a profile
loses its use unseen.

- Decision: a note on standard error that names the functions, 2027-01-02
- Row: R1704

### D7: what is left out

- The runtime is not counted, and a profile says nothing of it. Its bitcode is the same for all programs.
- Where the LLVM linker does not optimize the program (a library, WebAssembly, a board, macOS until #4741, Windows until
  #5203) both options are refused as not supported yet.
- Profiles from samples of a running program (`perf`), which need no second build, stay open.
