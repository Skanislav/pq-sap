#!/usr/bin/env bash
# Builds libpqstealth_ffi.so, the ERC-8441 byte layer behind ffi/pqstealth_ffi.h, and runs the C
# smoke test. Run `bash scripts/build_ffi.sh` in lean/ (devcontainer:
# `pqsync bash scripts/build_ffi.sh`). The first run compiles about 3,500 C files.
# The library links Lean's shared libraries: Lean's static runtime cannot go into a shared object.
set -euo pipefail
cd "$(dirname "$0")/.."
[ "$(uname -s)" = Linux ] || { echo "build_ffi.sh: Linux only" >&2; exit 1; }

root=PqStealth.Ffi.Exports
out=$PWD/.lake/build/ffi
libdir=$(lean --print-libdir)
leanlibs=(-lleanshared -lleanshared_2 -lleanshared_1 -lInit_shared)
mkdir -p "$out"

# Objects of the export module and of every module it imports, outside the toolchain's libraries.
imports=$(lake query "+$root:transImports")
targets=()
for m in $imports $root; do targets+=("+$m:o.export"); done
lake query "${targets[@]}" | sed 's/.*/"&"/' > "$out/objects.rsp"

leanc -c -O2 -Wall -Werror -I ffi ffi/pqstealth_ffi.c -o "$out/pqstealth_ffi.o"
leanc -shared -o "$out/libpqstealth_ffi.so" "$out/pqstealth_ffi.o" "@$out/objects.rsp" \
  "${leanlibs[@]}" \
  -Wl,-soname,libpqstealth_ffi.so -Wl,--version-script=ffi/pqstealth_ffi.map -Wl,-z,defs \
  -Wl,-rpath,'$ORIGIN' -Wl,-rpath,"$libdir"

leanc -leanshared -O2 -Wall -Werror -I ffi ffi/smoke.c -o "$out/smoke" \
  -L "$out" -lpqstealth_ffi "${leanlibs[@]}" -Wl,-rpath,"$out" -Wl,-rpath,"$libdir"
"$out/smoke"
echo "ffi smoke test passed"
echo "PQSTEALTH_FFI_DIR=$out"
