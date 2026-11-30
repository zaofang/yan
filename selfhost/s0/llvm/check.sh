#!/usr/bin/env bash
# LLVM-C binding spike (#1508): ffi/spike.yn builds `add(i64, i64) -> i64` through LLVM's C API on
# the interpreter and natively, at 1 and 4 threads, twice each. Every run prints the same lines and
# writes the same object, byte for byte; the object links with c/main.c and runs.
# Usage: selfhost/s0/llvm/check.sh   (from the repository root; needs target/release/yan and llvm.toml's
# clang and libLLVM)
set -euo pipefail
here=selfhost/s0/llvm
yan=$PWD/target/release/yan
soname=$(sed -n 's/^soname = "\(.*\)"/\1/p' "$here/llvm.toml")
clang=$(sed -n 's/^clang = "\(.*\)"/\1/p' "$here/llvm.toml")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
"$clang" -O2 -Wall -Wextra -Werror -fPIC -shared "$here/shim/yan_llvm.c" -o "$tmp/libyanllvm.so" "-l:$soname"
export LD_LIBRARY_PATH=$tmp${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}
"$yan" build "$here/ffi/spike.yn" -o "$tmp/spike"
runs=()
for threads in 1 4; do
  for n in 1 2; do
    for backend in interp native; do
      d=$tmp/$backend-$threads-$n
      mkdir "$d"
      if [ "$backend" = interp ]; then
        (cd "$d" && YAN_THREADS=$threads "$yan" run "$OLDPWD/$here/ffi/spike.yn" > out)
      else
        (cd "$d" && YAN_THREADS=$threads YAN_REPORT_LIVE=1 "$tmp/spike" > out 2> err)
        grep -q '^live: 0' "$d/err"
      fi
      runs+=("$d")
    done
  done
done
first=${runs[0]}
printf 'built: True\nverify: 0\nemit: 0\n' | cmp - "$first/out"
for d in "${runs[@]:1}"; do
  cmp "$first/out" "$d/out"
  cmp "$first/add.o" "$d/add.o"
done
cc "$here/c/main.c" "$first/add.o" -o "$tmp/add"
"$tmp/add" | cmp - <(printf 'add(40, 2) = 42\nadd(-9000000000, 1) = -8999999999\n')
echo "llvm spike: ${#runs[@]} runs (interpreter and native, 1 and 4 threads), one object $(sha256sum < "$first/add.o" | cut -c1-16), linked and run"
