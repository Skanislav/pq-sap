# Rust bindings to the Lean byte layer

Two crates that run a Rust implementation of ERC-8441 schemeId 3 against the Lean model in [`lean/PqStealth/`](../lean/PqStealth/).

| Crate | Role |
| --- | --- |
| `pqstealth-lean` | Bindings to `libpqstealth_ffi.so`, the executable byte layer compiled through Lean's C backend. `tests/vectors.rs` replays rows of the pinned fixtures through it |
| `pqstealth-differential` | Tests of the `pqsa-*` crates of `namnc/pq-stealth-scheme3-public` at commit `8b28d49` (ML-KEM-1024) against the model |

## Scope

- The library is a test oracle. Do not link it into a release build.
- The tests are differential evidence on sampled inputs and a replay of rows of the pinned fixtures. Agreement on those inputs does not show that either side is correct.
- The model does not execute ML-KEM-1024. The caller supplies `ek`, `ct` and `ss_pq`, so an ML-KEM that is wrong but consistent with itself passes every test.
- Linux only.

## Build and run

Build the library in `lean/`. The first run compiles about 3,500 C files.

```sh
bash scripts/build_ffi.sh        # devcontainer: pqsync bash scripts/build_ffi.sh
```

The last line it prints is `PQSTEALTH_FFI_DIR=<directory>`. Run the tests in `rust/` with that value:

```sh
PQSTEALTH_FFI_DIR=<directory> cargo test --locked --workspace
```

Without `PQSTEALTH_FFI_DIR`, the build looks in `lean/.lake/build/ffi`. Rebuild the library after a change under `lean/`: Cargo notices a new library file, not a changed Lean source.

## Known difference

One input is pinned on which the two sides differ, so that a change on either side is noticed.

| Input | `pqsa` | Lean model | Test |
| --- | --- | --- | --- |
| A zero viewing scalar handed to the scanner | `bind` returns `NoValidScalar` | `scanBytes` accepts it and skips; `scanSecret` in [`Scheme3Bytes.lean`](../lean/PqStealth/Erc8441/Scheme3Bytes.lean) says why | `scanner_viewing_scalar_range` |

`checkStealthAddress` and `computeStealthKey` reject a zero viewing scalar on both sides.
