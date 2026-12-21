# Lean development

[![Lean](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml/badge.svg)](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml)

Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development targets
ERC-8441 schemeId 3 → ML-KEM-1024, per the confirmed forthcoming update. The
currently published [EIP-8441 draft](https://eips.ethereum.org/EIPS/eip-8441)
still specifies ML-KEM-768. This checkout targets the forthcoming change and
does not claim current wire conformance or deployed ML-KEM-1024 behavior.
[README](../README.md) states the proof boundary. Reviewing proofs does not
require building Lean: headline statements and frozen axioms are listed in
[`PqStealth/Axioms.lean`](PqStealth/Axioms.lean).

## Reading paths

- **KEM anonymity:** `Games` and `KEMAnonymity`, then `SharedSecretHiding`,
  `AnonymityFromSPR`, `SPRCCA`, `MLKEM`, `SPRTwoHop`. See
  [`proofs/spr-two-hop.md`](docs/proofs/spr-two-hop.md).
- **Maintaining the proofs:** [pin policy](docs/maintenance/vcvio-pin.md),
  [upstream notes](docs/maintenance/vcvio-upstream.md), and
  [tooling](docs/maintenance/tooling.md).
- **Composable models:** [Scheme 3 and Scheme 5 model boundaries](docs/composable-scheme-models.md).

Detailed proof notes, active-security analyses, review handoff, and maintenance
records are indexed in [`docs/README.md`](docs/README.md).

Explicitly ML-KEM-768-named results are retained as legacy/reference evidence;
they do not transfer by changing parameters. Treat 1024 correctness/failure
probability and unsupported reductions as hypotheses. There is no concrete
1024 security/failure bound or KEM reduction. Vector replay is evidence only:
it does not establish security, ANO-CCA, active detection, byte-to-game
correspondence, or wire conformance.

The composable modules are typed refinements, not wire-conformance proofs; see
the model-boundary note above.

## Module map

All modules live in [`PqStealth/`](PqStealth/).

| Track | Modules | Role |
| --- | --- | --- |
| Announcement model | `Games`, `KEMAnonymity` | The scheme as a game; KEM anonymity and the unlinkability reduction |
| DH leg | `EcdhKEM` | Textbook (EC)DH as a `KEM` with a real `decaps`: determinism, key consistency, `CiphertextFreeRider`, correctness |
| Match oracle | `MatchOracle` | The plaintext-checking anonymity game (`ANO_PCA`), proved equal to ANO-CCA of an embedded adversary |
| secp256k1 DH leg | `Secp256k1KEM` | Conditional on primality of `p` and `n` and annihilation by `n`; nonzero generated scalars and identity rejection |
| Reference checks | `CombinerCollision`, `Erc8441VectorReplay`, `MLKEM1024ReferenceChecks` | Active 1024 fixture checks/replays; `Erc8441VectorReplay` retains historical 768 vectors as legacy evidence. Not full wire conformance |
| Combiner preimage | `HybridCombineInj` | The `hybridCombine` preimage determines its seven fields once the first six have fixed lengths |
| Combiner link | `HybridCombineLink` | Abstract byte combiner; its concrete fixed-width packer witness is legacy 768, not an active 1024 wire-to-game bridge |
| Hybrid with DH leg | `EcdhHybrid768` | Legacy ML-KEM-768 hybrid result, not the active schemeId-3 binding |
| KEM reductions | `SharedSecretHiding`, `AnonymityFromSPR`, `MLKEM`, `SPRTwoHop` | Legacy 768 results plus active 1024 adapter and conditional two-hop/three-MLWE SPR capstones; no concrete 1024 security bound |
| ML-KEM-1024 lengths | `MLKEM` | Concrete encoder and honest K-PKE/internal public-key and ciphertext lengths: 1536 + 32 and 1408 + 160 bytes (1568 total each); not a full wire-conformance proof |
| SPR-CCA | `SPRCCA` | SPR-CCA (Xagawa, ePrint 2021/1323, Def. 2.9) and the named reduction from the per-branch anonymity term (Theorem 2.5) |
| Detection | `DetectionSoundness`, `MLKEM1024ReferenceChecks` | Generic smoothness/false-positive bounds plus conditional 1024 false-positive statement |
| Completeness | `DeltaCompleteness`, `MLKEM1024ReferenceChecks` | Generic δ composition and conditional 1024 completeness statement; no numeric failure bound |
| Scheme 3 | `Scheme3`, `Scheme3Wire`, `Erc8441Concrete` | SchemeId-3 ML-KEM-1024 announcement and wire-format invariants; not current published-draft/deployed conformance |
| Typed observations | `PaymentObservation`, `Scheme3Observation` | Tag/address recognition and the bridge to the existing Scheme 3 scanner |
| Scheme 5 | `Scheme5` | Typed one-channel counter-window scanner with injected derivations; not wire conformance |
| Scheme 3 → Scheme 5 | `Scheme3ToScheme5Channel` | Separate payment/channel derivations and opt-in-gated channel state transition |
| Scheme 3 transport | `Scheme3Transport` | Carrier-agnostic resolved/skip/held flow; runs the Scheme 3 matcher before reporting |
| Hybrid KEM | `HybridKEM`, `HybridRO`, `HybridMLKEM` | Parallel hybrid/random-oracle results; conditional anonymity capstones for legacy 768 and active 1024, with a free-rider first leg |
| ANO-CCA bridge | `ANOAssumption`, `KEMProfile`, `UpstreamANO`, `ClosedUnlinkability` | The scheme3-specific ANO/unlinkability results still instantiate legacy 768; no active 1024 closed unlinkability theorem |
| Hash primitives | `Crypto.Sha256`, `Crypto.Keccak`, `Crypto.KAT` | Pure-Lean SHA-256 and Keccak-f[1600] / keccak256 / SHA3-256, with known-answer tests |
| Algebraic core | `Blinding`, `Invariants`, `Advantage` | Blinded-key identity, encoding round-trips, the ℝ interface over the measure API |
| Unintended key | `UnintendedKey`, `UnintendedKeyMLKEM` | Legacy ML-KEM-768 unintended-key bound: a reduction to a two-key prediction game |
| Proof support | `Reorder`, `ByteSplit` | Reordering of independent draws; fixed-offset splitting of byte vectors |
| Audit | `Axioms` | Frozen axiom lists, including active 1024 SPR/hybrid/size declarations |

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
