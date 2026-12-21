# Lean development

[![Lean](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml/badge.svg)](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml)

Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) proofs for ERC-8441
schemeId 3 (hybrid ML-KEM-768 + secp256k1 stealth addresses). The top-level
[README](../README.md) says what is proved and what is not. Reviewing the proofs
does not require building Lean: every headline statement is listed in
[`PqStealth/Axioms.lean`](PqStealth/Axioms.lean) with its frozen axioms.

## Reading paths

- **KEM anonymity:** `Games` and `KEMAnonymity`, then `SharedSecretHiding`,
  `AnonymityFromSPR`, `SPRCCA`, `MLKEM`, `SPRTwoHop`. See
  [`proofs/spr-two-hop.md`](docs/proofs/spr-two-hop.md).
- **Maintaining the proofs:** [pin policy](docs/maintenance/vcvio-pin.md),
  [upstream notes](docs/maintenance/vcvio-upstream.md), and
  [tooling](docs/maintenance/tooling.md).

Detailed proof notes, active-security analyses, review handoff, and maintenance
records are indexed in [`docs/README.md`](docs/README.md).

The hybrid, the ERC-8441 scheme-3 modules and their design notes arrive with the
open pull requests listed in the top-level README.

## Module map

All modules live in [`PqStealth/`](PqStealth/).

| Track | Modules | Role |
| --- | --- | --- |
| Announcement model | `Games`, `KEMAnonymity` | The scheme as a game; KEM anonymity and the unlinkability reduction |
| DH leg | `EcdhKEM` | Textbook (EC)DH as a `KEM` with a real `decaps`: determinism, key consistency, `CiphertextFreeRider`, correctness |
| Match oracle | `MatchOracle` | The plaintext-checking anonymity game (`ANO_PCA`), proved equal to ANO-CCA of an embedded adversary |
| secp256k1 DH leg | `Secp256k1KEM` | Conditional on primality of `p` and `n` and annihilation by `n`. Samples nonzero viewing and ephemeral scalars; generated public keys and ciphertexts are nonidentity on support, and decapsulation rejects identity ciphertexts. |
| Reference checks | `CombinerCollision`, `Erc8441VectorReplay` | Ideal combiner collision bound and selected ERC vector checks, not full wire conformance |
| Combiner preimage | `HybridCombineInj` | The `hybridCombine` preimage determines its seven fields once the first six have fixed lengths |
| Combiner link | `HybridCombineLink` | The byte combiner `hybridCombine` at the type of the abstract `combine`; its byte preimage determines the six inputs when the packers are injective on size-correct ML-KEM values (`CombinerPackers.InjOn`, witness `combinerPackers_injOn_witness`) |
| Hybrid with DH leg | `EcdhHybrid768` | `hybrid768_anonAdvantage_le_anoCca` with `ecdhKEM` as leg 1 |
| KEM reductions | `SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop` | Hiding is VCVio's IND-CPA advantage; anonymity from ciphertext pseudorandomness; ML-KEM-768 down to the two MLWE hops |
| SPR-CCA | `SPRCCA` | SPR-CCA (Xagawa, ePrint 2021/1323, Def. 2.9) and the named reduction from the per-branch anonymity term (Theorem 2.5) |
| Detection | `DetectionSoundness` | Smoothness (SSMT-CCA) and the false-positive bound for KEM-built schemes and scheme 3 |
| Completeness | `DeltaCompleteness` | δ-correctness of KEMs, parallel composition, δ-completeness of KEM-built schemes |
| Scheme 3 | `Scheme3`, `Scheme3Wire`, `Erc8441Concrete` | Scheme-3 announcement model; wire-format invariants (ERC-8441 §2–§3); the concrete byte layer |
| Hybrid KEM | `HybridKEM`, `HybridRO`, `HybridMLKEM` | Parallel hybrid KEMs; the random-oracle combiner; the hybrid's ciphertext anonymity down to MLWE |
| ANO-CCA assumption | `ANOAssumption`, `KEMProfile`, `UpstreamANO`, `ClosedUnlinkability` | ERC-8441's ANO-CCA assumption as a named term; KEM-generic unlinkability through a named ANO-CCA reduction; our ANO games against VCVio's `KeyEncapMech.ANO`; the closed ML-KEM-768 unlinkability bound |
| Hash primitives | `Crypto.Sha256`, `Crypto.Keccak`, `Crypto.KAT` | Pure-Lean SHA-256 and Keccak-f[1600] / keccak256 / SHA3-256, with known-answer tests |
| Algebraic core | `Blinding`, `Invariants`, `Advantage` | Blinded-key identity, encoding round-trips, the ℝ interface over the measure API |
| Unintended key | `UnintendedKey`, `UnintendedKeyMLKEM` | The unintended-key guessing game (`badOther`) and its ML-KEM-768 bound: a reduction to a two-key prediction game on the rejection function ([`proof note`](docs/proofs/unintended-key-bound.md)) |
| Proof support | `Reorder`, `ByteSplit` | Reordering of independent draws; fixed-offset splitting of byte vectors |
| Audit | `Axioms` | Frozen axiom lists for the headline declarations |

## Build and verification for maintainers

From `lean/`, using the Lean toolchain and VCVio revision pinned in
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml):

```sh
lake exe cache get
lake build
python3 scripts/check_citations.py
```

VCVio compiles from source; a cold build can take hours. Do not update the pin
as part of routine work: [`docs/maintenance/vcvio-pin.md`](docs/maintenance/vcvio-pin.md)
documents the reviewed procedure.

`Axioms.lean` wraps `#print axioms` in `#guard_msgs`, so an unexpected `sorryAx`
or new axiom fails the build. CI also rejects any warning or `sorry` under
`PqStealth/`. This checks proof dependencies, not whether a hypothesis is true or
non-vacuous. The [Lean workflow](../.github/workflows/lean.yml) runs the build,
the warning check and the citation script. Read build status from an actual run.
