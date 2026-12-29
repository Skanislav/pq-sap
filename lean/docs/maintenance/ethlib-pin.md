# Tracking the EthLib pin

[EthLib](https://github.com/ethereum/EthLib) is the shared Lean library of Ethereum definitions and
proofs. PqStealth takes from it only what matches a local declaration exactly. This page records the
pin, what PqStealth imports and what it does not.

## The current pin

| | |
|---|---|
| Package | `ethereum/EthLib` (CC0-1.0) |
| Revision | `d766ac560d9ea2925b201ca852f39807015711eb` |
| Upstream date | 2026-12-24 (EthLib `master`, "proof(beacon-api): show each validator counts once for custody (#7277)") |
| Toolchain and Mathlib | `leanprover/lean4:v4.36.0` and mathlib `fc4f59e5`, the same as ours |
| EthLib's own VCVio pin | `de1c84d6`. It is ignored: Lake takes every package from our manifest (VCVio `0607939f`, PolyFun `3004f89b`) |
| Validated | 2026-12-25: full `pqbuild` green in the `ethlib-reuse` worktree (1 min 44 s; EthLib target build 1 min 3 s) |

## What PqStealth imports

| EthLib module | Provides | Used in |
| --- | --- | --- |
| `EthLib.Cryptography.Proofs.Secp256k1.Order` | `Secp256k1.Fp.modulus_prime`, `Secp256k1.Fn.modulus_prime`, `Secp256k1.card_point` | `Erc8441/Secp256k1Sec2.lean` |
| `EthLib.Cryptography.Proofs.Secp256k1.Order` | `Secp256k1.curve`, `Secp256k1.equation_iff`, `Secp256k1.nsmul_order`, `Secp256k1.Fn.modulus_prime` | `Erc8441/ErcModelCurve.lean` |
| `EthLib.Cryptography.Hash.Sha256` | `Hash.sha256` | `Erc8441Concrete`, `OffsetDigest`, `Scheme3Bytes`, `Crypto/KAT` |
| `EthLib.Cryptography.Proofs.Hash.Sha256` | `Hash.Sha256.hash_size` | `Erc8441Concrete.sha256_length` |

**Import rule.** Import an EthLib module only if its import closure has no `VCVio`, `PolyFun` or
`ToMathlib` module. EthLib checks its VCVio-based proofs against its own VCVio pin, not ours. At
this pin the closures of the modules above reach only Lean core, Std, Batteries and Mathlib.

EthLib also proves its SHA-256 equal to a bit-level FIPS 180-4 transcription
(`Hash.Sha256.hash_eq_spec`, for inputs below 2⁶¹ bytes).

## What PqStealth does not import

| EthLib declaration | Local counterpart | Why not | Missing bridge |
| --- | --- | --- | --- |
| `Hash.Keccak.keccak256 : ByteArray → Vector UInt8 32` | `Crypto.Keccak.keccak256 : ByteArray → ByteArray` | The result type differs, and the local module stays for SHA3-256 anyway. The pinned VCVio's `VCVio.Algorithms.Keccak` has the exact local types, but it is outside this record | `∀ m, (EthLib.Cryptography.Hash.Keccak.keccak256 m).toArray = (PqStealth.Crypto.Keccak.keccak256 m).data` |
| SHA3-256 (none public) | `Crypto.Keccak.sha3_256` | EthLib has no public SHA3-256. It has `Internal.spongeAbsorb` with a suffix byte, and its public `shake256` | A public EthLib SHA3-256 |
| `Secp256k1.decode : ByteArray → Except Secp256k1Error Point` | `decompressPoint : Vector UInt8 33 → Option Secp256k1Point` | EthLib's `Point` admits off-curve pairs (`isOnCurve`), and `decode` also accepts 65-byte encodings | On 33-byte input, the decoder agrees with `decompressPoint` through `Secp256k1.toPoint` |
| `Secp256k1.Point.mul` (Jacobian coordinates, Montgomery form) with `toPoint_mul` | `mulC` with `toXY_nsmul` | The point type and the algorithm differ, and the kernel-checked replay rows run `mulC`. It might shorten `Secp256k1CodecVectors` (270 s); that is unmeasured | `toXY (toPoint (Point.mul k P)) = mulC k.val (toXY (toPoint P))` for a point `P` on the curve |
| `Secp256k1.address : Fp → Fp → Base.Address` (`Vector UInt8 20`) | `ethAddress : Secp256k1Point → ByteArray` | EthLib's takes coordinates and returns a vector. Ours is total, sends the identity to 20 zero bytes, and uses the local keccak256 | The keccak256 bridge above |
| `Secp256k1.ecdh : Fn → Point → Except Secp256k1Error (Vector UInt8 32)` | `xBytesC (mulC k P)` | The error type and the point type differ | The scalar-multiplication bridge above |
| `Hash.Keccak.Keccak256Indifferentiable` and `keccak256_realProb_le` | The address-hash oracle of `Scheme3ROM` | Their import closure reaches VCVio, and EthLib checks it against VCVio `de1c84d6`. At VCVio `17fee88a` it does not compile (bump log). `Scheme3ROM` uses one oracle for all three hashes; SHA-256 is a Merkle–Damgård hash; the statement covers Keccak-256's padding, not SHA3-256's suffix | The keccak256 bridge, a split of the `Scheme3ROM` oracle, and an EthLib pin whose VCVio is ours |

EthLib's other VCVio-based models (`Proofs/RandomOracle*`, `Proofs/Sponge/*`,
`Proofs/Secp256k1/Security/*`) are not imported, for the same pin reason.

## Bump procedure

1. Pick an EthLib `master` commit whose `lean-toolchain` and mathlib rev equal ours.
2. Edit `rev` in `lean/lakefile.toml`, and `rev` and `inputRev` of the `EthLib` entry in
   `lean/lake-manifest.json`, by hand. Never run `lake update`.
3. Walk the import closure of every imported module: it must have no VCVio, PolyFun or ToMathlib
   module.
4. Run `pqbuild`, `check_citations.py` and `build_spec_page.py`. The axiom guards run with the
   build.
5. `.devcontainer/pqsync` seeds a new staged tree only while `lean/lake-manifest.json` equals the
   image's copy. A pin change, this adoption included, breaks that equality. Rebuild the image, or
   run `pqsync lake exe cache get` before the first build in a new worktree. Without the Mathlib
   oleans, that build may compile Mathlib from source.
6. Record the bump here.

## Bump log

- **2026-12-25: adopted at `d766ac56`.**
  - The SEC 2 facts in `Erc8441/Secp256k1Sec2.lean` restate EthLib's proofs.
    `Crypto/Sha256.lean` is removed in favour of `EthLib.Cryptography.Hash.sha256`.
  - Wall times in the `ethlib-reuse` worktree: the EthLib target build (`Secp256k1.Order` and
    `Hash.Sha256` proofs) 1 min 3 s; the full `pqbuild` 1 min 44 s, with VCVio and the
    unchanged modules restored from the artifact cache.
  - No `Axioms.lean` guard list changed. Only the six guards of removed declarations are deleted.
  - Indifferentiability probe
    (`EthLib.Cryptography.Proofs.Hash.Keccak.Indifferentiability`): does not compile at VCVio
    `17fee88a`. The first error is
    `EthLib/Cryptography/Proofs/ChargeBound.lean:47:8: PFunctor.FreeM.IsChargeBound.of_bind_left
    has already been declared`; `Proofs/LazyPermutation.lean` also fails, on the `QueryImpl`
    structure.
