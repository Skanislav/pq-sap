# Lean development

[![Lean](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml/badge.svg)](https://github.com/Skanislav/pq-sap/actions/workflows/lean.yml)

Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development targets
ERC-8441 schemeId 3 → ML-KEM-1024, as updated in ethereum/ERCs
`c5fab622` (2026-12-22). This checkout does not claim wire conformance or
deployed ML-KEM-1024 behavior.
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

Modules live in [`PqStealth/`](PqStealth/), grouped by layer. A module imports only
from its own directory or one listed above it; `Axioms.lean` sits outside the layers and
imports the audited modules.

Each module docstring lists its main definitions and statements and the sources it follows
(`## References`, keys in [`REFERENCES.md`](../REFERENCES.md)).

| Directory | Role |
| --- | --- |
| `Foundations/` | ℝ advantage interface, blinded-key identity, encoding round-trips, independent-draw reordering, byte splitting |
| `Crypto/` | Pure-Lean Keccak (keccak256, SHA3-256) with known-answer tests; SHA-256 comes from EthLib |
| `KEM/` | Stealth-scheme game, KEM anonymity games and reductions, shared-secret hiding, match oracle, unintended-key game, table-form oracles (`KEM/TableOracle`), KEM-generic ANO-CCA bridge |
| `MLKEM/` | ML-KEM adapters (768 legacy, 1024 active), two-hop SPR decomposition and MLWE hops, SPR-CCA, unintended-key bound, closed unlinkability bounds |
| `Hybrid/` | Parallel hybrid KEM, random-oracle combiner, CCA simulator and real games, collision bound, δ-completeness, hybrid ML-KEM bounds, textbook ECDH |
| `Scheme/` | Scheme 3 model, wire invariants, observations and transport, Scheme 5, detection soundness, legacy 768 ANO-CCA assumption and ECDH hybrid |
| `Erc8441/` | Concrete schemeId-3 byte layer, combiner injectivity and link, vector replay, secp256k1 DH leg and point codec, address blinding, offset retry, ML-KEM-1024 reference checks |

A trailing `…` below marks a directory of part files.

| Track | Modules | Role |
| --- | --- | --- |
| Announcement model | `KEM/Games`, `KEM/KEMAnonymity/…` | The scheme as a game; KEM anonymity and the unlinkability reduction |
| DH leg | `Hybrid/EcdhKEM` | Textbook (EC)DH as a `KEM` with a real `decaps`: determinism, key consistency, `CiphertextFreeRider`, correctness |
| Match oracle | `KEM/MatchOracle` | The plaintext-checking anonymity game (`ANO_PCA`), proved equal to ANO-CCA of an embedded adversary; bounded for the hybrid in `CCAHybridMLKEM1024` |
| secp256k1 DH leg | `Erc8441/Secp256k1KEM` | Parameterised by primality of `p` and `n` and annihilation by `n` (proved in `Secp256k1Sec2`); nonzero generated scalars and identity rejection |
| SEC 2 facts | `Erc8441/Secp256k1Sec2`, `Erc8441/Erc8441Sec2Closed` | restated from EthLib: `Nat.Prime p` and `Nat.Prime n` by Pratt certificates, exactly `n` curve points, annihilation by `n`; the ERC capstone and its inhabitance witness with the facts discharged |
| The ERC's Lean package | `Erc8441/ErcModelCurve`, `Erc8441/ErcModelAgreement`, `Erc8441/ErcModelScan`, `Erc8441/ErcModelMetaAddress`, `Erc8441/ErcModelEkCheck`, `Erc8441/ErcModelSender`, `Erc8441/ErcModelMethods` | The curve arithmetic of the `ERC8441` package (assets of ERC-8441) equals Mathlib's group law; its sender and recipient agree, conditional on ML-KEM-1024's lengths and decapsulation for the payment; its scanner gives the outcome of `scanBytes` for a 20-byte address and a nonzero viewing secret; its meta-address decoder and its check of `ek` agree with `decodeMetaAddress` and `ekCheck` on every input; its sender agrees with `generateStealthAddress`, given the same encapsulation; its `checkStealthAddress` and `computeStealthKey` agree with this repository's, given the same key expansion and decapsulation |
| Reference checks | `Hybrid/CombinerCollision`, `Erc8441/Erc8441VectorReplay`, `Erc8441/MLKEM1024ReferenceChecks`, `Erc8441/Secp256k1CodecVectors`, `Erc8441/Erc8441WireVectors` | Active 1024 fixture checks/replays; `Erc8441VectorReplay` retains historical 768 vectors as legacy evidence; `Secp256k1CodecVectors` replays the section-2 point-codec, address, ECDH and additive-tweak rows (all kernel-checked); `Erc8441WireVectors` replays decoder, seed-split, combiner, `ekCheck` and scanner rows (the nine rows that hash or split 1.6 KB fields are `native_decide`). Not full wire conformance |
| Byte layer | `Erc8441/Scheme3Bytes`, `Erc8441/Scheme3BytesGame` | Meta-address decoder (exact acceptance set), `ekCheck`, seed split, announcement codec, `scanBytes` with schemeId dispatch; scanner, combiner and passive-game bridges to the typed model; combiner-ROM bridge (equal output distributions for computations whose typed combiner queries are size-correct) |
| Combiner preimage | `Erc8441/HybridCombineInj` | The `hybridCombine` preimage determines its seven fields once the first six have fixed lengths |
| secp256k1 codec | `Erc8441/Secp256k1Codec`, `Erc8441/Secp256k1ScalarMul` | SEC1 compressed encoding and decoder (exact acceptance set under `Nat.Prime p`), Ethereum address, kernel-evaluable modular exponentiation; coordinate point arithmetic proved equal to Mathlib's `+` and `•` |
| ERC-8441 instantiation | `Erc8441/Scheme3Secp256k1Concrete` | Compressed-point combiner packers with restricted-domain `InjOn`; the retry capstone with every ERC byte function fixed; residual terms unchanged; hypotheses satisfiable given the SEC 2 facts (closed in `Erc8441Sec2Closed`) |
| Combiner link | `Erc8441/HybridCombineLink` | Abstract byte combiner; restricted-domain packer witnesses for active 1024 and legacy 768; conditional passive active-1024 scheme-3 unlinkability that reduces only the anonymity term, plus a conditional `_blinding` corollary that bounds the auxiliary-key term by the `AddressBlinding` advantages (four summands stay unreduced: two shared-secret-hiding and two blinding terms; no term uses secp256k1/ECDH hardness); `_inhabited` witnesses for both hypothesis bundles at `secp256k1KEM`, given the SEC 2 facts; no byte-to-game bridge |
| Hybrid with DH leg | `Scheme/EcdhHybrid768` | Legacy ML-KEM-768 hybrid result, not the active schemeId-3 binding |
| Hybrid KEM | `Hybrid/HybridKEM/…`, `Hybrid/HybridRO`, `Hybrid/HybridMLKEM`, `Hybrid/CCAHybridSim`, `Hybrid/CCAHybridReal` | Parallel hybrid/random-oracle results; conditional anonymity capstones for legacy 768 and active 1024, with a free-rider first leg; simulator form of the random-oracle CCA game and its real run |
| KEM reductions | `KEM/SharedSecretHiding`, `KEM/AnonymityFromSPR`, `MLKEM/MLKEM`, `MLKEM/SPRTwoHop/…` | Legacy 768 results plus active 1024 adapter and conditional two-hop/three-MLWE SPR capstones; no concrete 1024 security bound |
| ML-KEM-1024 lengths | `MLKEM/MLKEM` | Concrete encoder and honest K-PKE/internal public-key and ciphertext lengths: 1536 + 32 and 1408 + 160 bytes (1568 total each); not a full wire-conformance proof |
| SPR-CCA | `MLKEM/SPRCCA` | SPR-CCA (Xagawa, ePrint 2021/1323, Def. 2.9) and the named reduction from the per-branch anonymity term (Theorem 2.5) |
| Detection | `Scheme/DetectionSoundness`, `Erc8441/MLKEM1024ReferenceChecks` | Generic smoothness/false-positive bounds plus conditional 1024 false-positive statement |
| ERC-5564 methods | `Erc8441/Erc8441Methods` | §2.8's three methods on bytes, over the `KemOps` parameter for ML-KEM-1024: the error-versus-`false` discipline, the bridge to `scanBytes`, `computeStealthKey`'s address check and master-key relation, and sender/scanner agreement |
| Random-oracle scheme 3 | `Erc8441/Scheme3ROM`, `Erc8441/Scheme3ROMDetection`, `Erc8441/Scheme3ROMUnlink` | Scheme 3 with the combiner, view-tag/offset and address hashes as one lazily sampled oracle; false-positive bound for honest announcements, the identity-point bound, and the unlinkability bound of the retrying sender in terms of named ML-KEM-1024 reductions, two query budgets and `6 · offsetBadRate` |
| Completeness | `Hybrid/DeltaCompleteness`, `Erc8441/MLKEM1024ReferenceChecks` | Generic δ composition and conditional 1024 completeness statement; no numeric failure bound |
| Scheme 3 | `Scheme/Scheme3`, `Scheme/Scheme3Wire`, `Erc8441/Erc8441Concrete` | SchemeId-3 ML-KEM-1024 announcement and wire-format invariants; not current published-draft/deployed conformance |
| Typed observations | `Scheme/PaymentObservation`, `Scheme/Scheme3Observation` | Tag/address recognition and the bridge to the existing Scheme 3 scanner |
| Scheme 5 | `Scheme/Scheme5` | Typed one-channel counter-window scanner with injected derivations; not wire conformance |
| Scheme 3 → Scheme 5 | `Scheme/Scheme3ToScheme5Channel` | Separate payment/channel derivations and opt-in-gated channel state transition |
| Scheme 3 transport | `Scheme/Scheme3Transport` | Carrier-agnostic resolved/skip/held flow; runs the Scheme 3 matcher before reporting |
| Closed passive unlinkability | `MLKEM/ClosedUnlinkability`, `Erc8441/HybridCombineLink` | Conditional ML-KEM-768 and active 1024 bounds, not closures; `ClosedUnlinkability` is ML-KEM-only (not the scheme-3 hybrid) with shared-secret-hiding and aux-independence terms unreduced; the secp256k1 scheme-3 results retain residual hypotheses, reduce only the anonymity term (the `_blinding` corollary also trades aux-independence for two unreduced `blindingAdvantage` terms), and provide no byte-to-game bridge |
| Address blinding | `Erc8441/AddressBlinding` | `auxKeyIndependence` for an address of the ERC-8441 shape `addrOf (P + h(k)·G)` with total `h` and honest spending keys (`hspend`, a hypothesis on the key generator) reduced to the adversary-dependent `blindingAdvantage`, which equals the advantage of the named one-sample reduction `blindReduction` in telling `(viewTag k, h k)` from `(viewTag k, uniform)`; a computational term, not bounded, and in this fixed-`h` standard-model formulation, for a near-uniform view tag, not a small statistical distance; `addrOf` and the point encoding are parameters here (instantiated in `Scheme3Secp256k1Concrete`); the offset redraw is in `OffsetRetry` and `OffsetSampler`; the `[1, n-1]` range of the offset and `s + h ≡ 0` are not modelled |
| Offset rejection | `Erc8441/OffsetRetry`, `Erc8441/OffsetSampler` | The ERC's failing `offsetScalar` as a fuel-bounded retrying announcement (at most `fuel + 1` attempts) and as the ERC's rejection sampler (`ercEncapsMeasure`, a conditioned measure); each costs at most `2 * pBad` for a hypothesised per-key rejection bound, the retry converges to the sampler, and publishing the attempt count costs at most `2 * pBad`; active-1024 capstones with the offset taken from the 32-byte `ss`; support correctness, δ-correctness at `δ + pBad` and false-positive rate at `+ pBad` carry over; `pBad` is not estimated (a small value needs a hash model the repo lacks) |
| Offset digest | `Erc8441/OffsetDigest` | Exact count `(2^256 − n + 1)/2^256` for an unusable uniform offset digest, and the link from `offsetValid` to that digest test; no bound on an honest secret's rejection probability |
| ERC scanner and timing | `Erc8441/ScannerErc`, `Erc8441/ScannerTiming` | ERC scanner that skips invalid offsets (false positives at most the model's, unlinkability equal, completeness `δ + pBad`); scan stages under a data-independent-primitive cost model and the ANO-STAGE game, equal to ANO-CCA of a named embedding |
| ANO-CCA bridge | `Scheme/ANOAssumption`, `KEM/KEMProfile`, `KEM/UpstreamANO` | Legacy 768 ANO-CCA theorem; bridge to VCVio's ANO-CCA advantage |
| Hybrid ANO-CCA | `KEM/TableOracle`, `Hybrid/CCAHybridSim`, `Hybrid/CCAHybridReal`, `Hybrid/CCAHybridBound`, `Hybrid/CCAHybridTable`, `Hybrid/CCAHybridTableBound`, `Erc8441/CCAHybridMLKEM1024`, `Erc8441/Secp256k1KeyCollision` | Hybrid ANO-CCA with a random-oracle combiner, bounded by named ML-KEM-leg ANO-CCA/IND-CCA/unintended-key reductions plus key collision, ciphertext spread and correctness error; a generic form for a leg 2 with a table-form oracle, with no random-oracle ML-KEM instantiated in it; secp256k1 ‖ ML-KEM-1024 instance with the concrete leg, match-oracle and scan-stage corollaries; key-collision term at most `1/(n-1)`; the ML-KEM-1024 terms stay open |
| Hash primitives | `Crypto/Keccak`, `Crypto/KAT` | Pure-Lean Keccak-f[1600] / keccak256 / SHA3-256; known-answer tests for these and for EthLib's SHA-256 |
| Algebraic core | `Foundations/Blinding`, `Foundations/Invariants`, `Foundations/Advantage` | Blinded-key identity, encoding round-trips, the ℝ interface over the measure API |
| Unintended key | `KEM/UnintendedKey`, `MLKEM/UnintendedKeyMLKEM` | Legacy ML-KEM-768 unintended-key bound: a reduction to a two-key prediction game |
| Proof support | `Foundations/Reorder`, `Foundations/ByteSplit` | Reordering of independent draws; fixed-offset splitting of byte vectors |
| Audit | `Axioms` | Frozen axiom lists, including active 1024 SPR/hybrid/size declarations |

## Build and verification for maintainers

From `lean/`, using the Lean toolchain and VCVio revision pinned in
[`lean-toolchain`](lean-toolchain) and [`lakefile.toml`](lakefile.toml):

```sh
lake exe cache get
lake build
python3 scripts/check_citations.py
python3 scripts/build_spec_page.py
```

From the repository root, `python3 lean/scripts/check_writing.py --base origin/main` gives advisory
wording suggestions ([writing guide](../docs/contributing/writing.md)).

VCVio and EthLib compile from source; a cold build can take hours. Do not update the pin
as part of routine work: [`docs/maintenance/vcvio-pin.md`](docs/maintenance/vcvio-pin.md)
documents the reviewed procedure.

`Axioms.lean` wraps `#print axioms` in `#guard_msgs`, so an unexpected `sorryAx`
or new axiom fails the build. CI also rejects any warning or `sorry` under
`PqStealth/`. This checks proof dependencies, not whether a hypothesis is true or
non-vacuous. The [Lean workflow](../.github/workflows/lean.yml) runs the build,
the warning check and the citation script. Read build status from an actual run.
