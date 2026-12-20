# Lean development

[![Lean](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml/badge.svg)](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml)

Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development for the
**Scheme 3 / ML-KEM-1024 reference profile (PR #25)**, not the currently
published ERC-8441 draft (ML-KEM-768). Claims are conditional; the top-level
[README](../README.md) summarizes scope and limitations. Proof checks do not
establish that assumptions hold or make vector tests a security proof. Reviewing
the proofs does not require building Lean: headline statements and their frozen
axioms are listed in [`PqStealth/Axioms.lean`](PqStealth/Axioms.lean).

## Reading paths

- **KEM anonymity:** `Games` and `KEMAnonymity`, then `SharedSecretHiding`,
  `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop`. Note: [`docs/spr-two-hop.md`](docs/spr-two-hop.md).
- **Maintaining the proofs:** [pin policy](docs/vcvio-pin.md),
  [upstream notes](docs/vcvio-upstream.md), [tooling](docs/tooling.md).

The active 1024 declarations are distinguished from historical 768 results;
those results are not reused as evidence for this profile. Scheme 3 publishes
announcements and registrations; privacy assumptions exclude feedback to a
public observer and leakage by a delegated scanner. Spending remains
secp256k1. `Scheme3ROSecurity.guardedExperiment_real_ideal_le_min` proves an
abstract one-shot real/ideal bound with partial address derivation: failure
aborts before the adversary runs, and success retains its verdict and direct
query hit flag. The bound assumes a query limit and takes the minimum of the two
averaged component hit bounds. `Scheme3ROByteJoin.guardedByteAnnouncement_real_ideal_le_1024`
transports this guarded one-shot result to the supported-query 1024 byte game.
Neither establishes deployed SHA3-256 as a random oracle or quantum-adversary
security. Concrete secp-to-byte experiment transport is unproved, including
zero-scalar/identity behavior and x-only $P$/$-P$ collisions. Sender retry is
not modeled or established by the one-shot guarded result.

## Module map

All modules live in [`PqStealth/`](PqStealth/).

| Track | Modules | Role |
| --- | --- | --- |
| Announcement model | `Games`, `KEMAnonymity` | The scheme as a game; KEM anonymity and the unlinkability reduction |
| DH leg | `EcdhKEM` | Textbook (EC)DH as a `KEM` with a real `decaps`: determinism, key consistency, `CiphertextFreeRider`, correctness |
| Match oracle | `MatchOracle` | The plaintext-checking anonymity game (`ANO_PCA`), proved equal to ANO-CCA of an embedded adversary |
| secp256k1 DH leg | `Secp256k1KEM` | `ecdhKEM` at Mathlib's `𝔽_p`-points of `y² = x³ + 7`; the SEC 2 generator is on the curve; the hybrid collapse restated with this leg. Takes `Nat.Prime p` and `n • P = 0` as explicit hypotheses |
| Combiner preimage | `HybridCombineInj` | The `hybridCombine` preimage determines its seven fields once the first six have fixed lengths |
| Combiner link | `HybridCombineLink` | Byte combiner preimage recovery on size-correct ML-KEM values (`CombinerPackers.InjOn`, historical 768 witness `combinerPackers768_injOn_witness`) |
| Hybrid with DH leg | `EcdhHybrid768` | Historical ML-KEM-768 hybrid result; not evidence for the active 1024 profile |
| KEM reductions | `SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop` | Conditional hiding/anonymity structure; historical 768 results do not establish the active 1024 profile |


| Completeness | `DeltaCompleteness` | δ-correctness of KEMs, parallel composition, δ-completeness of KEM-built schemes |
| Scheme 3 | `Scheme3`, `Scheme3Wire`, `Erc8441Concrete` | Active 1024 reference-profile model and wire invariants; concrete secp-to-byte experiment transport remains unproved |
| Hybrid KEM | `HybridKEM`, `HybridRO`, `HybridMLKEM` | Parallel hybrid KEMs; the random-oracle combiner; the hybrid's ciphertext anonymity down to MLWE |
| ANO-CCA assumption | `ANOAssumption`, `KEMProfile`, `UpstreamANO`, `ClosedUnlinkability` | ERC-8441's ANO-CCA assumption as a named term; KEM-generic unlinkability through a named ANO-CCA reduction; our ANO games against VCVio's `KeyEncapMech.ANO`; the closed ML-KEM-768 unlinkability bound |
| Hash primitives | `Crypto.Sha256`, `Crypto.Keccak`, `Crypto.KAT` | Pure-Lean SHA-256 and Keccak-f[1600] / keccak256 / SHA3-256, with known-answer tests |
| Algebraic core | `Blinding`, `Invariants`, `Advantage` | Blinded-key identity, encoding round-trips, the ℝ interface over the measure API |
| Unintended key | `UnintendedKey`, `UnintendedKeyMLKEM` | The unintended-key guessing game (`badOther`) and its ML-KEM-768 bound: a reduction to a two-key prediction game on the rejection function (`docs/unintended-key-bound.md`) |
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
as part of routine work: [`docs/vcvio-pin.md`](docs/vcvio-pin.md) documents the
reviewed procedure.

`Axioms.lean` wraps `#print axioms` in `#guard_msgs`, so an unexpected `sorryAx`
or new axiom fails the build. CI also rejects any warning or `sorry` under
`PqStealth/`. This checks proof dependencies, not whether a hypothesis is true or
non-vacuous. The [Lean workflow](../.github/workflows/lean.yml) runs the build,
the warning check and the citation script. Read build status from an actual run.
