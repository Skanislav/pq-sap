# Lean development

[![Lean](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml/badge.svg)](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml)

Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) proofs for ERC-8441
schemeId 3 (hybrid ML-KEM-768 + secp256k1 stealth addresses). The top-level
[README](../README.md) says what is proved and what is not. Reviewing the proofs
does not require building Lean: every headline statement is listed in
[`PqStealth/Axioms.lean`](PqStealth/Axioms.lean) with its frozen axioms.

## Reading paths

- **KEM anonymity:** `Games` and `KEMAnonymity`, then `SharedSecretHiding`,
  `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop`. Note: [`docs/spr-two-hop.md`](docs/spr-two-hop.md).
- **Maintaining the proofs:** [pin policy](docs/vcvio-pin.md),
  [upstream notes](docs/vcvio-upstream.md), [tooling](docs/tooling.md).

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
| Hybrid with DH leg | `EcdhHybrid768` | `hybrid768_anonAdvantage_le_anoCca` with `ecdhKEM` as leg 1 |
| KEM reductions | `SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop` | Hiding is VCVio's IND-CPA advantage; anonymity from ciphertext pseudorandomness; ML-KEM-768 down to the two MLWE hops |
| Algebraic core | `Blinding`, `Invariants`, `Advantage` | Blinded-key identity, encoding round-trips, the ℝ interface over the measure API |
| Unintended key | `UnintendedKey`, `UnintendedKeyMLKEM` | The unintended-key guessing game (`badOther`) and its ML-KEM-768 bound: a reduction to a two-key prediction game on the rejection function (`docs/unintended-key-bound.md`) |
| Proof support | `Reorder` | Reordering of independent draws |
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
as part of routine work: [`docs/vcvio-pin.md`](docs/vcvio-pin.md) documents the
reviewed procedure.

`Axioms.lean` wraps `#print axioms` in `#guard_msgs`, so an unexpected `sorryAx`
or new axiom fails the build. CI also rejects any warning or `sorry` under
`PqStealth/`. This checks proof dependencies, not whether a hypothesis is true or
non-vacuous. The [Lean workflow](../.github/workflows/lean.yml) runs the build,
the warning check and the citation script. Read build status from an actual run.
