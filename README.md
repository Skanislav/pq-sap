# PQ stealth addresses: ERC-8441 proofs

The active target is ERC-8441 schemeId 3 → ML-KEM-1024, as updated in ethereum/ERCs
`c5fab622` (2026-12-22), which moves schemeId 3 to ML-KEM-1024. This checkout
does not establish wire conformance or deployed ML-KEM-1024 behavior.

ML-KEM-768 is retained only as legacy/reference evidence. Dispatch is explicit:
schemeId 3 selects the 1024 profile; unknown IDs and wrong-profile payloads
fail closed, without parsing-based inference.

Repository: <https://github.com/Skanislav/pq-sap>

This repository began as a different design, a scheme-2 ML-KEM-only proposal
with a commitment meta-address. That work, and its decision log, have been
removed from the tree and remain in git history (see `c8aa14f`).

## What is here

| Path | What |
| --- | --- |
| [`lean/`](lean/) | Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development: active ML-KEM-1024 schemeId-3 target, legacy 768 evidence, and typed Scheme 3/Scheme 5 scanner and adapter models |
| [`docs/`](docs/) | Design and research notes, indexed by topic, and the contributor guides in [`docs/contributing/`](docs/contributing/) |
| [`lean/docs/`](lean/docs/) | Proof explanations, active-security gaps, review handoff, and maintenance notes |
| [`REFERENCES.md`](REFERENCES.md) | Papers and standards that the Lean sources and docs cite |

The typed models are described in the [Lean module map](lean/README.md) and
[composable-model design note](lean/docs/composable-scheme-models.md). They do
not claim full ERC wire conformance or prescribe a data carrier for Scheme 3.

## Status

Scope: passive unlinkability, detection, scanner behaviour and active (ANO-CCA) anonymity for
schemeId 3 (secp256k1 ECDH ‖ ML-KEM-1024). Everything in the **Done** table is on `main` and
checked by `lake build`. Everything in **Remaining** is open. Except the key-collision bound and
the random-oracle false-positive bound, whose every term is a number, the bounds are conditional
theorems.
The ML-KEM-1024 terms (ANO-CCA, IND-CCA, IND-CPA, MLWE, unintended-key, failure probability,
ciphertext spread) stay named terms or hypotheses, and no statement here claims wire conformance.
The SEC 2 facts (`Nat.Prime p`, `Nat.Prime n`, annihilation by `n`) are proved, and `_sec2`
corollaries discharge them.

For a clause-by-clause reading of the ERC against the Lean declarations, open the
**[annotated ERC-8441](https://skanislav.github.io/pq-sap/erc8441.html)**. The page shows what is
proved, what holds only in the typed model, what is checked on the pinned vectors, and what has no
Lean counterpart. It marks out of scope the passages that are not statements a Lean proof could
address: rationale, registry policy, implementation practice and figures from outside analyses.
It renders the pinned ERC text with every mapped passage highlighted by status.
Clicking a passage lists the map rows and the Lean statements they cite, linked to the source at
the commit the page was built from.

CI publishes the page from `main` and attaches it to every run as the `erc8441-annotated`
artifact. `python3 lean/scripts/build_spec_page.py` builds it locally. The rows live in
[`lean/docs/spec/map/`](lean/docs/spec/map/), and
[updating the page](lean/docs/maintenance/spec-page.md) explains how to change them. Each Done row
links to its entry under [Existing proof results](#existing-proof-results), and each Remaining row
to its entry under [Not proved](#not-proved).

The Strength column of the Done table says what a result gives as it stands:

- **structural**: a statement about functions, encodings or games, with no open term.
- **numeric**: every term of the bound is a number.
- **ML-KEM terms open**: the open terms are ML-KEM-1024 quantities (advantages of named
  reductions, `γ`, `δ₂`), so the bound is small when they are. No value is proved here.
- **hash terms open**: a standard-model bound that also leaves `sharedSecretHiding`,
  `blindingAdvantage` or `pBad` open. A small value for any of them needs a hash model, and the
  only proved value of `pBad` is `1`, where the bound is trivial.
- **evidence**: a replay on pinned vectors.

"(random-oracle model)" and "(random-oracle combiner)" mark a result that holds only with those
hashes as random oracles.

**Done**

| Piece | Result | Strength | Modules |
| --- | --- | --- | --- |
| [Ciphertext anonymity](#ciphertext-anonymity) | Reduced to the ML-KEM-1024 SPR bound: MLWE advantages of named reductions plus primitive/key-idealization terms; the ECDH leg is a free rider | ML-KEM terms open | `HybridMLKEM`, `HybridCombineLink` |
| [Auxiliary data (tag, address)](#auxiliary-data-tag-address) | `auxKeyIndependence` reduced to two `blindingAdvantage` terms; the spending key drops out exactly | hash terms open | `AddressBlinding` |
| [Offset rejection](#offset-rejection) | Fuel-bounded retry, the ERC rejection sampler and the published attempt count each cost at most `2 * pBad`; the retry converges to the sampler; exact uniform-digest rejection rate | hash terms open (`pBad`); the uniform-digest rate is numeric | `OffsetRetry`, `OffsetDigest`, `OffsetSampler` |
| [ERC byte functions](#erc-byte-functions) | SEC1 codec with exact decoder acceptance set, `ethAddress`, compressed-point packers, and the capstone with every byte function fixed to the ERC's | structural; the capstone: hash and ML-KEM terms open | `Secp256k1Codec`, `Secp256k1ScalarMul`, `Scheme3Secp256k1Concrete` |
| [SEC 2 facts](#sec-2-facts) | `Nat.Prime p` and `Nat.Prime n` by EthLib's Pratt certificates; the curve has exactly `n` points (EthLib's `card_point`), so `n` annihilates every point; the capstone and its inhabitance witness with all three discharged | structural | `Secp256k1Sec2`, `Erc8441Sec2Closed` |
| [The ERC's Lean package](#the-ercs-lean-package) | The curve arithmetic of the Lean package in the assets of ERC-8441 is Mathlib's group law; its sender and recipient agree, conditional on ML-KEM-1024's lengths and decapsulation for the payment; its scanner gives the outcome of `scanBytes`, and its meta-address decoder, encapsulation-key check, sender and recipient methods agree with this repository's | agreement conditional (`hct`, `hdec`); the rest structural | `ErcModelCurve`, `ErcModelAgreement`, `ErcModelScan`, `ErcModelMetaAddress`, `ErcModelEkCheck`, `ErcModelSender`, `ErcModelMethods` |
| [Byte layer and bridges](#byte-layer-and-bridges) | 1634-byte meta-address decoder with exact acceptance set, `ekCheck`, announcement codec and `scanBytes`; scanner, combiner and passive-game bridges; a combiner-ROM bridge for size-correct typed combiner queries only; byte-level capstone | structural; the byte-level capstone: hash and ML-KEM terms open | `Scheme3Bytes`, `Scheme3BytesGame` |
| [ERC scanner and timing](#erc-scanner-and-timing) | The ERC scanner skips invalid offsets: false positives at most the model's, unlinkability equal, completeness `δ + pBad`; stage-oracle and cost-oracle games equal ANO-CCA of named embeddings | structural; completeness: `δ` and `pBad` open | `ScannerErc`, `ScannerTiming` |
| [Active anonymity](#active-anonymity) | Hybrid ANO-CCA with a random-oracle combiner, bounded by named ML-KEM-1024 ANO-CCA/IND-CCA/unintended-key reductions, `keyCollisionProb`, `qDpre·γ`, `δ₂` and `(qPre+qPost)/2^256`; a generic form for a leg 2 with a table-form oracle; schemeId-3 instance; match-oracle (ANO-PCA) and scan-stage corollaries | ML-KEM terms open (random-oracle combiner) | `CCAHybridTableBound`, `CCAHybridMLKEM1024` |
| [Fixtures](#fixtures) | Selected V1 and V3 rows replayed, scanner rows with the fixture's `ss_pq` as decapsulation output, V3-08a as metadata invariance only; CI checks every Lean fixture literal against the pinned JSON | evidence | `Secp256k1CodecVectors`, `Erc8441WireVectors`, `lean/scripts/check_fixture_sync.py` |
| [Sizes and packing](#sizes-and-packing) | Honest 1024 key/ciphertext sizes; packer injectivity on size-correct inputs | structural | `MLKEM`, `HybridCombineLink` |
| [Completeness and detection](#completeness-and-detection) | δ-composition and scheme-3 completeness; conditional false-positive bounds; a bound, with every ERC hash a random oracle, on accepting an honest announcement made for another honest recipient, at every retry budget | completeness: `δ₂` open; standard-model detection: SPR-CCA, SSMT-CCA and collision terms open; honest announcements: numeric (random-oracle model) | `DeltaCompleteness`, `Scheme3`, `DetectionSoundness`, `Scheme3ROM`, `Scheme3ROMDetection` |
| [Key collision](#key-collision) | Two honest secp256k1 key generations give the same public key with probability at most `1/(n-1)`, which bounds `keyCollisionProb` of the hybrid for every second leg | numeric | `Secp256k1KeyCollision` |
| [ERC-5564 methods (§2.8)](#erc-5564-methods-28) | `generateStealthAddress`, `checkStealthAddress` and `computeStealthKey` at the ERC's byte interface: the check agrees with the scanner, and the recipient matches the sender's own announcement under witnessed hypotheses | structural, under the witnessed `KemOps` hypotheses | `Erc8441Methods` |
| [Passive unlinkability (random-oracle hashes)](#passive-unlinkability-random-oracle-hashes) | With every ERC hash a random oracle, the retrying sender's unlinkability advantage is at most named ML-KEM-1024 SPR and IND-CPA terms, `2·qC/2²⁵⁶ + 2·qA/2²⁵⁶` (at most `qC` combiner and `qA` view-tag/offset queries) and `6·offsetBadRate`, at every retry budget | ML-KEM terms open (random-oracle model) | `Scheme3ROM`, `Scheme3ROMUnlink` |

**Remaining**

| Gap | What is missing |
| --- | --- |
| [ML-KEM-1024 terms](#ml-kem-1024-terms) | Every ML-KEM-1024 quantity is a named term or hypothesis, never a number. There is no KEM IND-CPA-to-MLWE bridge. The active bound has a random-oracle-leg form, but no random-oracle ML-KEM is instantiated in it, and the schemeId-3 instance uses the concrete leg |
| [Standard-model hash terms](#standard-model-hash-terms) | With the ERC's concrete hashes, the passive capstone leaves the two `sharedSecretHiding` terms, the two `blindingAdvantage` terms and `pBad` unbounded. The random-oracle capstone is a different game in a different model, and nothing relates the oracles to the concrete hashes |
| [Active detection](#active-detection) | False positives for announcements crafted by an active sender are bounded only by the SPR-CCA/SSMT-CCA terms; the random-oracle false-positive bound covers honest announcements only |
| [Offset model](#offset-model) | In the standard model the offset range `[1, n-1]` against uniform `ZMod n` is not modelled and the sampler's law carries `pBad` as a hypothesis. The random-oracle capstone pays for both, but only for the fuel-truncated sender |
| [Wire and scanner](#wire-and-scanner) | No full wire conformance. Fixture parts that need ML-KEM execution are not replayed. The combiner-ROM bridge does not cover a typed query with a key or ciphertext of another size. The byte sender of the passive-game bridge does not apply `ekCheck`; only `generateStealthAddress` does |
| [Spec surface outside the model](#spec-surface-outside-the-model) | ERC §2.3 (registry and scheme selection) and the wallet's SHOULD-level checks of §2.5 concern the ERC-6538 registry, which the model does not contain; the [annotated ERC](https://skanislav.github.io/pq-sap/erc8441.html) marks them out of scope |
| [Evidence limits](#evidence-limits) | 16 replay rows rest on `native_decide` and are not axiom-guarded. The fixture-sync check does not tie a value to the vector its theorem names |
| [Side channels](#side-channels) | Primitive-level timing is not modelled. Every scan of an announcement carrying the challenge's `ephemeralPubKey` is outside the scan-stage bound. The hybrid stage bound is not instantiated at the ERC address check, which also needs the spending key |

## Existing proof results

Every statement is checked by `lake build`; `lean/PqStealth/Axioms.lean` freezes
the axioms of the headline theorems, so a `sorry` or an additional axiom fails the build. Each
entry gives the model, the assumptions and the bound, and its statement table names the
reductions. Module docstrings list the other declarations.

### Ciphertext anonymity

Ciphertext anonymity is reduced to the ML-KEM-1024 SPR bound: MLWE advantages of named reductions
plus primitive/key-idealization terms. The ECDH leg is a free rider. `Games` and `KEMAnonymity`
hold the games and advantages for ciphertext anonymity (CPA) and the unlinkability reduction. For
the active schemeId-3 target, `MLKEM`, `SPRTwoHop`, and `HybridMLKEM` provide 1024-specific
two-hop and three-MLWE SPR decompositions, plus a conditional passive parallel-hybrid capstone.

| Statement | Guarantee |
| --- | --- |
| `mlkem1024_unlinkAdvantage_le_three_mlwe_compressed` (`ClosedUnlinkability`) | Conditional passive unlinkability bound for the ML-KEM-only scheme `StealthScheme.ofKEMFull mlkem1024KEM auxGen`, with both shared-secret-hiding terms, auxiliary-key independence, six seeded-MLWE advantages, and explicit primitive/key-idealization residuals; the compressed-uniform ciphertext makes encoding regularity zero |
| `HybridCombineLink` | A typed secp256k1/ML-KEM-1024 scheme-3 bound that reduces only the ciphertext-anonymity term; the secp256k1 leg enters solely as a ciphertext free rider |
| `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited` | The hypotheses of the `HybridCombineLink` bound are jointly satisfiable at the `secp256k1KEM` instance with the honest spending-key generator `spendingPubOfScalar`, given the SEC 2 facts. Each idealization residual is witnessed at its maximum over the two branches, which says nothing about its size |
| `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` | The anonymity term of the unlinkability adversary needs only ciphertext-only ANO-CPA |

**Assumptions.** Primitive idealizations and simulator residuals remain assumptions. In the
`ClosedUnlinkability` result the shared-secret-hiding terms are unreduced KEM IND-CPA advantages,
and `auxKeyIndependence` is unbounded for arbitrary `auxGen`. In the `HybridCombineLink` bound
both hybrid shared-secret-hiding terms and auxiliary-key independence stay unreduced, and no
secp256k1 hardness assumption or combiner property is used. The `_blinding` corollary under
[Auxiliary data (tag, address)](#auxiliary-data-tag-address) replaces the auxiliary-key
independence term. SEC 2 hypotheses, the ECDH map, key-reconstruction functions, and fixed-width
packers remain inputs.

**Limits.** The `ClosedUnlinkability` result is ML-KEM-only, not the ECDH/ML-KEM scheme-3 hybrid.
It is not a concrete bound, ANO-CCA result, byte-to-game bridge, or wire-conformance claim. There
is no KEM IND-CPA-to-MLWE reduction or concrete 1024 security/failure bound. The unlinkability
adversary gets no decapsulation oracle. [ML-KEM-1024 terms](#ml-kem-1024-terms) lists the terms
that stay open.

### Auxiliary data (tag, address)

`AddressBlinding` bounds `auxKeyIndependence` for an address of the ERC-8441 shape
`addrOf (P + h(k)·G)` with a total `h` and honest spending keys `s·G`. The bound is the sum of the
two adversary-dependent `blindingAdvantage` terms. Each term is the advantage of the named
reduction `blindReduction` in distinguishing `(viewTag k, h k)` from `(viewTag k, uniform)`.
Translation invariance of the uniform scalar removes the spending key exactly. The result is a
conditional bound with unreduced terms, not a closure of the unlinkability gap.

| Statement | Guarantee |
| --- | --- |
| `secp256k1_scheme3_auxKeyIndependence_le` | `auxKeyIndependence` is at most the sum of the two `blindingAdvantage` terms; the theorem does not take `Nat.Prime n` |
| `honestSpendingKeys_spendingPubOfScalar` | The separate generator witness; unlike the bound above, it uses `Nat.Prime n` |
| `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` | Conditional corollary that substitutes this bound for the `auxKeyIndependence` term of the active 1024 bound; it also consumes `Nat.Prime n` through `secp256k1KEM` |
| `..._blinding_inhabited` | The hypotheses are jointly satisfiable with the honest generator `spendingPubOfScalar`, given the SEC 2 facts |

**Assumptions.** The bound adds no assumption beyond the SEC 2 hypotheses (`Nat.Prime p`,
annihilation by `n`) that already define the scalar action. In the corollary four summands stay
unreduced: both `sharedSecretHiding` terms and both `blindingAdvantage` terms, alongside both
ML-KEM idealization hypotheses. No term depends on secp256k1 or ECDH hardness: the ECDH ciphertext
`r·G` is independent of the recipient, so ciphertext anonymity rests on ML-KEM alone. `viewTag`,
`h`, `addrOf`, the ECDH map `f`, the domain separator `ds` and the packers are arbitrary
parameters, not the ERC's SHA-256 view-tag and offset derivations or keccak address.

**Limits.** `AddressBlinding` removes the spending-key dependence of `auxKeyIndependence` for the
address `addrOf (P + h(k)·G)` but leaves `blindingAdvantage` unbounded. It is a computational term
and no numeric estimate is established. In this standard-model formulation, with a fixed `h` and
no oracle, a statistical distance does not bound it usefully. `h` is deterministic on `|K|`
secrets, and the ideal sample gives each point `(v, x)` mass at most `p_max / n`, where `p_max` is
the largest view-tag probability. So the statistical distance is at least `1 - |K| · p_max / n`,
about `1 - 2⁻⁸` for a near-uniform one-byte tag and `|K| = 2²⁵⁶`. This estimate depends on the tag
marginal (a constant tag gives no such estimate).

The random-oracle capstone replaces `blindingAdvantage` by ML-KEM-1024 terms and
`6 · offsetBadRate`, in a different model, so it leaves the standard-model term untouched
([Passive unlinkability (random-oracle hashes)](#passive-unlinkability-random-oracle-hashes)).
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` instantiates `addrOf := ethAddress` and the point
encoding but leaves `blindingAdvantage` unbounded.
[Standard-model hash terms](#standard-model-hash-terms) lists the terms that need a hash model.

### Offset rejection

`OffsetRetry` models the ERC's failing `offsetScalar` (zero or `≥ n` hash) as a retrying
announcement (`KEM.withRetry`, at most `fuel + 1` attempts, any fuel). `OffsetSampler` models the
ERC's rejection sampler as one encapsulation conditioned on a valid offset (`ercEncapsMeasure`).
The fuel-bounded retry and the sampler each cost at most `2 * pBad` over the plain scheme's
unlinkability advantage. Here `pBad` bounds the chance that one encapsulation yields an invalid
offset, for every honest key (`hbad`). `OffsetDigest` gives the exact rejection rate of a uniform
digest; the ERC's "below 2^-127" is a heuristic for a uniformly random digest.

| Statement | Guarantee |
| --- | --- |
| `unlinkAdvantage_withRetry_le` | The retrying scheme's unlinkability advantage is at most the plain scheme's plus `2 * pBad` |
| `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry` | Combines the retry bound with the address-blinding capstone; the offset is computed from the 32-byte hybrid `ss` as the ERC hashes it (`vecToByteArray`), through the total scalar `offsetTotal` |
| `KEM.withRetry_correctOnSupport` | If the plain KEM is correct on its support, so is the retrying KEM |
| `KEM.withRetry_deltaCorrect` | δ-correctness at `δ + pBad`, from the same coupling |
| `falsePositiveRate_ofKEMFull_withRetry_le` | A false-positive rate at most `+ pBad`, from the same coupling |
| `ercUnlinkAdvantage_le` | The sampler's unlinkability is at most the plain scheme's plus `2 * pBad` |
| `erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le` | The capstone `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` with the ERC's rejection sampler as sender: its unlinkability is at most the capstone's residual terms plus `2 * pBad` |
| `abs_retryEncaps_sub_ercEncapsMeasure_le` | On every set, the fuel sender with `fuel + 1` attempts is within `rejectProb^(fuel+1)` of the sampler |
| `retry_tendsto_erc` | When `rejectProb < 1`, the fuel sender converges to the sampler on every set as the fuel grows |
| `unlinkAdvantage_withRetryCount_le` | Publishing the attempt count costs at most `2 * pBad` |
| `OffsetDigest` | `2^256 − n + 1` of the `2^256` digests fail, so a uniform digest is unusable with probability exactly `offsetBadRate` |

**Limits.** [Offset model](#offset-model) states what the hypothesis `pBad` and the offset
derivation leave open.

### ERC byte functions

`Secp256k1Codec` defines the SEC1 compressed encoding and its decoder, with the exact decoder
acceptance set, and the Ethereum address `ethAddress = keccak256(x ‖ y)[12..32]`.
`Secp256k1ScalarMul` restates point addition and double-and-add on coordinates with a Fermat
inverse, and proves them equal to Mathlib's `+` and `•`. `Scheme3Secp256k1Concrete` gives the
compressed-point packers and the capstone with every byte function fixed to the ERC's (domain
separator, packers, `ss_ec = x`, view tag, `ethAddress`, offset). Key generation and
encapsulation sample nonzero scalars, and decapsulation rejects identity ciphertexts.

| Statement | Guarantee |
| --- | --- |
| `compressPoint_injective` | Under `Nat.Prime p` the encoder is injective |
| `decompressPoint_eq_some_iff` | Under `Nat.Prime p` the decoder accepts exactly the canonical encodings of affine points |
| `toXY_add` | Point addition on coordinates equals Mathlib's `+` |
| `toXY_nsmul` | Double-and-add on coordinates equals Mathlib's `•` for `k < 2^256` |
| `secp256k1Packers1024_injOn` | Gives the compressed-point combiner packers |
| `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` | The retry capstone with every byte function fixed to the ERC's; its residual terms and hypotheses are those of the retry capstone |
| `erc8441_scheme3_mlkem1024_hypotheses_inhabited` | Those hypotheses are jointly satisfiable given the SEC 2 facts, at `pBad = 1`, where the bound is trivial |
| `erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` | `Erc8441Sec2Closed` restates the capstone with the SEC 2 facts discharged |
| `erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2` | The remaining hypotheses of the `_sec2` capstone are jointly satisfiable, at the same values |

**Limits.** The capstone leaves two groups of terms unbounded. The first is the two
`sharedSecretHiding` terms, the two `blindingAdvantage` terms and `pBad`
([Standard-model hash terms](#standard-model-hash-terms)). The second is the two ML-KEM-1024 SPR
bounds, with their MLWE advantages and primitive/key-idealization residuals
([ML-KEM-1024 terms](#ml-kem-1024-terms)).

### SEC 2 facts

`Secp256k1Sec2` restates EthLib's proofs of the three SEC 2 facts (pinned; see
`lean/docs/maintenance/ethlib-pin.md`): `Nat.Prime p` and `Nat.Prime n` by Pratt certificates, and
that the curve has exactly `n` points, so every point is annihilated by `n`.
`Erc8441Sec2Closed` restates the capstone and its inhabitance witness with all three discharged.
The parameterised theorems keep their `hp`/`hord`/`hn` binders as general statements; the `_sec2`
corollaries are the closed ones.

| Statement | Guarantee |
| --- | --- |
| `Secp256k1.p_prime` | `Nat.Prime p`: EthLib's Pratt certificate `Fp.modulus_prime` |
| `Secp256k1.n_prime` | `Nat.Prime n`: EthLib's Pratt certificate `Fn.modulus_prime` |
| `secp256k1_natCard_points` | The curve has exactly `n` points: EthLib's `card_point` (`G` has order `n`, there are at most `2p + 1` points, and `-7` is not a cube in `𝔽_p`, so there is no 2-torsion) |
| `secp256k1_pointOrderDividesN` | Every point is annihilated by `n` |
| `Erc8441Sec2Closed` | The capstone and its inhabitance witness with all three facts discharged |

### The ERC's Lean package

The ERC's package and this repository answer different questions, and neither replaces the other.

| | The ERC's package | This repository |
| --- | --- | --- |
| Question | Which bytes does the Specification accept, derive and match? | What do announcements tell an adversary, and under which assumptions? |
| Model | Functions on byte strings, with the hash functions and ML-KEM as parameters; no probability and no adversary | Games between a scheme and an adversary, with VCVio |
| Security statements | None | Conditional, with the open terms in [Status](#status) |

ethereum/ERCs pull request [#2444](https://github.com/ethereum/ERCs/pull/2444) adds a small Lean
package without dependencies to the assets of ERC-8441 (`ERC8441`, pinned in `lean/lakefile.toml`).
Its three agreement theorems assume facts about secp256k1. `ErcModelCurve` proves that the package's
`add` and `mul` are Mathlib's `+` and `•`, and `ErcModelAgreement` restates the three theorems
without the curve hypotheses. Both import only that package, EthLib and Mathlib. `ErcModelScan`
compares the package's scanner with `scanBytes`, and `ErcModelMetaAddress` compares its meta-address
decoder with `decodeMetaAddress`. `ErcModelEkCheck` compares its FIPS 203 modulus check of `ek` with
`ekCheck`. `ErcModelSender` compares its sender with `generateStealthAddress`, and `ErcModelMethods`
compares its `checkStealthAddress` and `computeStealthKey` with the methods of the same names in
`Erc8441Methods`.

The package is the reference byte-level model of the ERC, and new byte-level statements belong
there. The security proofs here use this repository's own byte layer. `ErcModelScan`,
`ErcModelMetaAddress`, `ErcModelEkCheck`, `ErcModelSender` and `ErcModelMethods` link the two for
the scanner, the meta-address decoder, the check of `ek`, the sender and the recipient's methods.

| Statement | Guarantee |
| --- | --- |
| `ErcModel.add_coords`, `ErcModel.mul_coords` | The package's point addition and scalar multiplication equal Mathlib's, for every scalar |
| `ErcModel.decompress_compress` | The package's decoder accepts the encoding of every affine point |
| `ErcModel.scan_sender`, `ErcModel.checkStealthAddress_sender`, `ErcModel.computeStealthKey_sender` | The scanner finds the sender's announcement, the check answers `true`, and the recipient gets a key |
| `ErcModel.payment_roundtrip` | The three together, from the recipient's seed |
| `ErcModel.payment_roundtrip_hypotheses_inhabited` | Its hypotheses are jointly satisfiable, at constant stand-ins for the hash functions and ML-KEM-1024 |
| `ErcModel.decompress_bytes` | The package's point decoder and `decodePoint` agree on every input |
| `ErcModel.outcome_scan` | `ERC8441.scan` and `scanBytes` give the same outcome, stage by stage, for a 20-byte address and a nonzero viewing secret, with this repository's hash functions and the same decapsulation |
| `ErcModel.scan_found_iff_scanBytes_matched` | They report the same matches for an address of any length |
| `ErcModel.outcome_scan_hypotheses_inhabited` | The hypotheses of `outcome_scan` are jointly satisfiable, for every decapsulation function |
| `ErcModel.decode_meta_bytes` | `ERC8441.decode_meta` and `decodeMetaAddress` agree on every input |
| `ErcModel.outcome_scan_of_bind_scanner` | `outcome_scan` for a scanner bound to a registered meta-address, where the viewing secret is nonzero and the spending point is affine by `bind_scanner_eq_scannerKeys` |
| `ErcModel.outcome_scan_of_bind_scanner_hypotheses_inhabited` | Its hypotheses are jointly satisfiable, for every decapsulation function |
| `ErcModel.ek_check_bytes` | `ERC8441.ek_check`, which compares coefficients with `q`, and `ekCheck`, which decodes and encodes again, agree on every byte string |
| `ErcModel.reencode_eq_iff` | Decoding modulo `q` and encoding again gives the same bytes exactly when every coefficient is below `q` |
| `ErcModel.sender_bytes` | `ERC8441.sender` and `generateStealthAddress` fail on the same byte strings and otherwise give the same announcement, with this repository's hash functions and the same encapsulation |
| `ErcModel.generateStealthAddress_bytes` | So does the package's §2.8 method |
| `ErcModel.sender_bytes_hypothesis_inhabited` | The hypothesis of `sender_bytes` is satisfiable, for every encapsulation function |
| `ErcModel.decode_tracking_bytes` | `ERC8441.decode_tracking` and `decodeTrackingKey` agree on every input |
| `ErcModel.checkStealthAddress_bytes` | The two `checkStealthAddress` fail on the same byte strings and otherwise give the same answer, with this repository's hash functions and the same key expansion and decapsulation |
| `ErcModel.computeStealthKey_bytes` | The two `computeStealthKey` fail on the same byte strings and otherwise return the same key, under the same conditions |
| `ErcModel.sameRecipientKem_inhabited` | The hypothesis of these two is satisfiable, for every `KemOps` |

**Limits.** The theorems assume, for the one payment, that the ciphertext has 1568 bytes (`hct`) and
that decapsulation returns the encapsulated secret (`hdec`). They give no bound on the probability
that `hdec` fails, and they are not security statements. No theorem relates the package's key
generation to the byte layer below, or its hash functions to this repository's.

### Byte layer and bridges

`Scheme3Bytes` implements the 1634-byte meta-address decoder with its exact acceptance set,
`ekCheck` (FIPS 203 §7.2), `seedSplit`, the announcement codec and `scanBytes`.
`Scheme3BytesGame` links them to the typed model: the scanner, combiner and passive unlinkability
game are bridged from bytes to the typed model. In the random-oracle model the combiner-ROM bridge
states that a byte-level combiner oracle and the typed one give equal output distributions for
computations whose typed combiner queries are size-correct.

| Statement | Guarantee |
| --- | --- |
| `decodeMetaAddress_eq_some_iff` | The meta-address decoder accepts exactly the canonical encodings of nonidentity points and well-formed keys |
| `scanBytes_of_schemeId_ne` | `scanBytes` dispatches on the schemeId before parsing |
| `scanBytes_encodeAnnouncement_eq_matched_iff` | Byte scan `matched` iff typed scan plus the ERC's offset and identity skips |
| `scanSecret_eq_concreteCombine` | The hashed bytes are the typed combiner's |
| `unlinkAdvantage_onBytes_eq` | The byte-level unlinkability game equals the typed one for the named `byteAdvTyped` |
| `erc8441_combiner_bytesRO_evalDistEq_typedRO` | A computation whose typed combiner queries are size-correct has the same output distribution with a byte-level combiner random oracle as with the typed one, raw byte queries unrestricted |
| `Scheme3BytesGame` | The byte-level capstone |

**Limits.** When the ECDH result is the identity, `scanBytes` hashes 32 zero bytes, mirroring
`xCoordBytes`, where the Python reference raises; the case is unreachable for valid keys.
[Wire and scanner](#wire-and-scanner) lists what the bridges do not cover.

### ERC scanner and timing

`ScannerErc` defines the ERC scanner `StealthScheme.scheme3Erc`, generic and at the ERC types
(`erc8441Scheme3Erc`). The scanner skips announcements whose offset derivation fails, so it
rejects the fuel-exhaustion fallback. Its completeness is `δ + pBad` for the fuel sender and the
sampler, not `δ`, because conditioning on a valid offset can concentrate decapsulation failures.
`ScannerTiming` defines the scan stages and models scanner timing under data-independent
primitives as a stage oracle, and as a cost oracle obtained from it. The stage-oracle and
cost-oracle games equal ANO-CCA of named embeddings.

| Statement | Guarantee |
| --- | --- |
| `ScannerErc` | Acceptance by the ERC scanner implies model acceptance, its false positives are at most the model's, and its unlinkability is equal |
| `scheme3Erc_completeWithin_withRetry` | The ERC scanner's completeness is `δ + pBad` |
| `KEM.ANO_COST_Advantage_eq_ANO_CCA` | The cost-oracle game equals ANO-CCA of a named embedding |
| `KEM.ANO_STAGE_Advantage_eq_ANO_CCA` | Reduces the stage-oracle game to ANO-CCA of a named embedding |
| `mlkem1024_hybrid_ANO_STAGE_Advantage_le` | Bounds the stage-oracle advantage by the hybrid ANO-CCA terms, for every stage function on the pair of leg keys |
| `stoOfDecaps_scheme3ScanStage` | Ties the oracle to the real scanner for a KEM whose public key is the meta-address |

**Limits.** The stage bound is not instantiated at the ERC address check, which also needs the
spending key. [Side channels](#side-channels) lists the scans outside the bound.

### Active anonymity

`KEM.hybrid_ANO_CCA_Advantage_le` bounds the ANO-CCA advantage of the parallel hybrid with a
lazily sampled random-oracle combiner. The bound is the ML-KEM leg's ANO-CCA advantage of
`reductionB` plus twice the sum of `keyCollisionProb`, `qDpre · γ`, `δ₂`, the IND-CCA advantage of
`reductionC` plus `(qPre + qPost) / |K₂|`, and the unintended-key advantage of `reductionD`. At
schemeId 3 the terms are those of the named ML-KEM-1024 ANO-CCA/IND-CCA/unintended-key reductions,
`keyCollisionProb`, `qDpre·γ`, `δ₂` and `(qPre+qPost)/2^256`. "Key-revealing" ANO-CCA means the
adversary receives the real hybrid shared secret after the challenge, not a secret key. The
combiner is a classical random oracle on typed tuples.

| Statement | Guarantee |
| --- | --- |
| `KEM.hybrid_ANO_CCA_Advantage_le` | The bound above, for the parallel hybrid with a lazily sampled random-oracle combiner |
| `KEM.hybrid_ANO_CCA_Advantage_le_of_realizes` | The same bound for a leg 2 over `OracleComp spec₂` whose oracle has a table form `L`: one table is drawn and answers every query. The hybrid's advantage is under the bespoke runtime `L.hybridRuntime` (one leg-2 table drawn up front, combiner sampled lazily), and the leg-2 terms are under any runtime `rt₂` that realizes the table (`L.Realizes rt₂`). `ProbCompRuntime.rom` realizes `TableOracle.uniform`, a random oracle with a finite domain |
| `mlkem1024_hybrid_ANO_CCA_Advantage_le` | Instantiates `KEM.hybrid_ANO_CCA_Advantage_le` at secp256k1 ‖ ML-KEM-1024 (`_sec2` with the SEC 2 facts discharged) |
| `mlkem1024_hybrid_ANO_PCA_Advantage_le` | Carries it to the match oracle (ANO-PCA) |
| `mlkem1024_hybrid_ANO_STAGE_Advantage_le` | Carries it to the scan-stage oracle |

**Assumptions.** The bound is conditional. The ML-KEM-1024 ANO-CCA, IND-CCA and unintended-key
advantages of `reductionB`, `reductionC` and `reductionD`, the correctness error `δ₂` and the
ciphertext spread `γ` (hypotheses `CorrectnessError`, `CtSpread`) are not bounded here
([ML-KEM-1024 terms](#ml-kem-1024-terms)). `mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited` witnesses
the hypotheses with the query-free adversary at `γ = δ₂ = 1`, where the right-hand side is at least
2. The bound is small only if `γ` and `δ₂` are. `γ` is about `2⁻²⁵⁶` if encapsulation is injective
in the message, and FIPS 203 estimates `δ₂` at `2^(-174.8)`; neither value is proved here.

`KEM.hybrid_ANO_CCA_Advantage_le_of_realizes` needs `DecapsFn`, `PublicKeyBound` and `CtSpread` of
leg 2 at every table, so `γ` is a worst case over tables. Its `δ₂` bounds the correctness error under
`rt₂`, which averages over the table. Its query bound covers `A`'s direct combiner queries and its
pre-challenge decapsulation queries; it does not bound `A`'s leg-2 oracle queries.
`mlkem1024_hybrid_ANO_CCA_table_hypotheses_inhabited` shows only that the hypotheses can hold
together: its leg 2 is the concrete `mlkem1024KEM`, which ignores the table, and it takes the
query-free adversary at `γ = δ₂ = 1`, where the bound is trivial.

**Limits.** A PCA-specific reduction (dropping `qDpre · γ`) is not formalised. The match-oracle
and scan-stage bounds go through the CCA embedding, and their query bound is a hypothesis on the
embedded adversary (no lemma derives it from the oracle adversary's own query count). There is no
QROM statement, and the byte combiner is related to the typed random oracle only for size-correct
queries (`Scheme3BytesGame`). [Wire and scanner](#wire-and-scanner) states the queries that bridge
does not cover, and [Side channels](#side-channels) the scans outside the scan-stage bound.

### Fixtures

Replay rows cover V1-03/04/05 and V3-01, V3-02, V3-02a, V3-03, V3-04, V3-05, V3-06a, V3-06b,
V3-07, V3-09 (secp256k1 parts), V3-10, V3-11, V3-12, V3-13, V3-14, V3-15, V3-16, V3-17, V3-18 and
V3-19. The scanner rows take the fixture's `ss_pq` as decapsulation output. V3-08a is replayed as
metadata invariance only (outcome excluded). CI runs the Python reference runner and checks every
Lean fixture literal against the pinned JSON.

| Statement | Guarantee |
| --- | --- |
| `Secp256k1CodecVectors` | Replays V3-04, V3-13 and V3-16, and the point-validation parts of V3-03, V3-12 and V3-18, including the address and `ss_ec` computed by the capstone's own `erc8441StealthAddress` and `xCoordBytes`; all its rows are kernel-checked (`decide +kernel`) and axiom-guarded |
| `Erc8441WireVectors` | Replays the other listed rows, and the meta-address and entry-check parts of V3-03, V3-12 and V3-18 (`v303_meta_rejected`, `v312_meta_point`, `v318_entry_checks`) |
| `lean/scripts/check_fixture_sync.py` | Checks every Lean fixture literal against the pinned JSON |

**Limits.** Nine rows of `Erc8441WireVectors` rest on `native_decide` and are not axiom-guarded
([Evidence limits](#evidence-limits)). Fixture parts that need ML-KEM execution are not replayed
([Wire and scanner](#wire-and-scanner)).

### Sizes and packing

Honest ML-KEM-1024 keys and ciphertexts have proved encoded component sizes 1536 + 32 bytes and
1408 + 160 bytes (1568 bytes each). The first size holds for honest K-PKE key generation and the
internal keygen constructor, the second for honest K-PKE encryption and the internal
encapsulation constructor. `CombinerPackers.InjOn` gives packer injectivity only on size-correct
domains, and honest 1024 outputs lie in them.

| Statement | Guarantee |
| --- | --- |
| `combinerPackers1024_injOn_witness` | `CombinerPackers.InjOn` for active ML-KEM-1024 (`t̂ ‖ ρ` = 1536 + 32 B and `u ‖ v` = 1408 + 160 B, each 1568 B): injectivity only on size-correct domains |
| `combinerPackers_injOn_witness` | `CombinerPackers.InjOn` for legacy ML-KEM-768: injectivity only on size-correct domains |
| `keygenInternal_mlkem1024_mem` | Honest 1024 key-generation outputs lie in the size-correct domains |
| `encapsInternal_mlkem1024_mem` | Honest 1024 encapsulation outputs lie in the size-correct domains |
| `secp256k1Packers1024_injOn` | Adds the compressed-point packers on the same ML-KEM domains |

**Limits.** Injectivity off that domain is not claimed: the packers zero-pad and truncate to 1568
bytes. The sizes and the packer injectivity are not full wire conformance or a byte-to-game
bridge, and no security bound uses `InjOn`. [Wire and scanner](#wire-and-scanner) states the size
validation that no Lean game enforces.

### Completeness and detection

The completeness results are δ-composition and scheme-3 completeness. The only proved value of the
ML-KEM-1024 failure probability `δ` is `1` (`KEM.deltaCorrect_one`), where completeness is trivial.
The standard-model detection bound takes no hypotheses, but its SPR-CCA, SSMT-CCA and
auxiliary-collision terms are unbounded, and its simulator is a free parameter. With every ERC hash
a random oracle, a further bound, whose every term is a number, covers an honest announcement made
for another honest recipient, at every retry budget.

| Statement | Guarantee |
| --- | --- |
| `scheme3_completeWithin` | Bounds missed detections by the hybrid decapsulation failure `δ` |
| `DeltaCompleteness` | Component composition gives `δ = δ₁ + δ₂`, and the ECDH leg's `δ₁ = 0` |
| `scheme3_falsePositiveRate_le` | Bounds false positives by named SPR-CCA, SSMT-CCA smoothness, and auxiliary-collision terms |
| `falsePositiveRate_le_of_mlkem1024Reference` | Gives the same conditional shape for the ML-KEM-only adapter (`StealthScheme.ofKEMFull mlkem1024KEM auxGen`), not for the scheme-3 hybrid |
| `erc8441_scheme3_rom_falsePositiveRate_le` (`Scheme3ROMDetection`) | With every ERC hash a random oracle, the ERC scanner accepts an honest announcement made for another honest recipient with probability at most `keyCollisionProb` of the two legs plus `2⁻²⁵⁶ + 2⁻⁸·(2⁻²⁵⁶ + 2⁻¹⁶⁰)`, at every retry budget |
| `erc8441_scheme3_rom_falsePositiveRate_le_sec2` (`Secp256k1KeyCollision`) | The same bound with the key-collision term replaced by `1/(n-1)` and the SEC 2 facts discharged: at most `1/(n-1) + 2⁻²⁵⁶ + 2⁻⁸·(2⁻²⁵⁶ + 2⁻¹⁶⁰)` |

**Limits.** [Active detection](#active-detection) covers announcements crafted by an active
sender, and [ML-KEM-1024 terms](#ml-kem-1024-terms) the ML-KEM-1024 failure-probability value.

### Key collision

Two honest secp256k1 key generations give the same public key with probability at most `1/(n-1)`.
This probability bounds `keyCollisionProb` of the hybrid for every second leg.

| Statement | Guarantee |
| --- | --- |
| `Secp256k1KeyCollision` | Two honest secp256k1 key generations give the same public key with probability at most `1/(n-1)` |
| `secp256k1KEM_keyCollisionProb_le` | `keyCollisionProb` for secp256k1 ‖ ML-KEM-1024 is at most `1/(n-1)`; the ML-KEM-1024 factor is bounded by 1 |

### ERC-5564 methods (§2.8)

`Erc8441Methods` gives `generateStealthAddress`, `checkStealthAddress` and `computeStealthKey` at
the ERC's byte interface. A malformed caller key is an error and a malformed announcement field a
`false`. The check agrees with the scanner. A key that `computeStealthKey` returns has the
announced address, and for a caller whose spending public key encodes its spending key it returns
one exactly when the check says `true`. The key minus `H(ss)`, for the secret `ss` the method
derives from the announcement, is the master key. The recipient matches the sender's own announcement, with the ECDH agreement
proved and the hypotheses witnessed.

| Statement | Guarantee |
| --- | --- |
| `generateStealthAddress`, `scanBytes_generateStealthAddress` | `generateStealthAddress`: from the 1634-byte `meta`, an announcement carrying `address`, `epk ‖ ct` and the view tag; its announcement is matched by the recipient's scanner and accepted by `checkStealthAddress` |
| `decodeMetaAddress_keygen_erc8441`, `decodeMetaAddress_size` | `stealthMetaAddress` is the 1634-byte `meta`: honestly generated meta-addresses decode back from their bytes, for a spending-key generator that avoids the identity |
| `encodeEphemeralPubKey`, `encodeEphemeralPubKey_size`, `extract_ephemeralPubKey` | `ct` is carried in `ephemeralPubKey` |
| `checkStealthAddress`, `scanBytes_eq_matched_iff_checkStealthAddress` | `checkStealthAddress` as a method: no `schemeId`, no `metadata`, no view-tag test; on an announcement whose `metadata[0]` is the derived view tag it agrees with the scanner |
| `checkStealthAddress_isOk`, `checkStealthAddress_eq_ok_false_of_size_ne` | With well-formed caller keys the method answers for every announcement field, and a malformed `ephemeralPubKey` is `false`, not an error |
| `computeStealthKey`, `computeStealthKey_isOk_iff_checkStealthAddress`, `computeStealthKey_address_eq`, `masterOfStealthKey_computeStealthKey` | `computeStealthKey` implements Section 2.6: a key it returns has the announced address; for a caller whose `spendingPubKey` encodes its `spendingKey` it returns one exactly when the check returns `true`; and the key minus `H(ss)`, for the secret `ss` the method derives from the announcement, is the master spending key |
| `decodeTrackingKey_eq_error_of_size_ne`, `decodeTrackingKey_eq_error_of_scalar`, `checkStealthAddress_eq_error_of_viewingKey`, `checkStealthAddress_eq_error_of_spendingPubKey`, `computeStealthKey_eq_error_spendingScalar`, `computeStealthKey_eq_error_of_spendingKey_size_ne` | The two methods fail, rather than return `false`, on a malformed `viewingKey`, `spendingPubKey` or `spendingKey` |
| `computeStealthKey_eq_error_of_size_ne`, `computeStealthKey_address_eq` | `computeStealthKey` MUST fail on a malformed `ephemeralPubKey`, and a key it does return has the announced address |

**Assumptions.** ML-KEM-1024 is not executable in Lean, so key expansion, decapsulation and
encapsulation are the `KemOps` parameter. `scanBytes_generateStealthAddress` takes two hypotheses
about `KemOps`: decapsulation returns the encapsulated secret (`hdec`), and the encapsulated
ciphertext is size-correct (`hct`). It also takes the meta-address as the one that the tracking
key determines (`hm`, `hdecode`). `scanBytes_generateStealthAddress_hypotheses_inhabited`
witnesses the hypotheses other than `hgen`, the success of `generateStealthAddress`.

**Limits.** The wallet's SHOULD-level checks have no Lean counterpart
([Spec surface outside the model](#spec-surface-outside-the-model)).

### Passive unlinkability (random-oracle hashes)

`erc8441_scheme3_rom_unlinkAdvantage_le` bounds `romUnlinkAdvantage`: the unlinkability advantage
of the retrying scheme-3 sender, at every retry budget, with every ERC hash a random oracle. In
this model the combiner, the view-tag/offset hash and the address hash are one lazily sampled
random oracle. The adversary makes at most `qC` combiner and `qA` view-tag/offset queries. The
hypotheses are inhabited, and a `_sec2` corollary discharges the SEC 2 facts.

| Statement | Guarantee |
| --- | --- |
| `erc8441_scheme3_rom_unlinkAdvantage_le` | `romUnlinkAdvantage` is at most the two ML-KEM-1024 SPR bounds of the named ciphertext-only reduction `romReducedAdv`, the ML-KEM-1024 IND-CPA advantages of the two named combiner-hit reductions `romOwReduction true/false`, `2·qC/2²⁵⁶ + 2·qA/2²⁵⁶` under the two query budgets, and `6 · offsetBadRate` for the offset rejection |
| `erc8441_scheme3_rom_hypotheses_inhabited` | Witnesses the hypotheses |
| `erc8441_scheme3_rom_unlinkAdvantage_le_sec2` | Discharges the SEC 2 facts |

**Assumptions.** The theorem takes `HonestSpendingKeys` for the spending-key generator and the two
query budgets (`hqC`, `hqA`). It also takes the two ML-KEM-1024 idealization hypotheses `hPrim`
and `hKeyIdeal`. They bound the primitive idealization and the key idealization of
`romReducedAdv` by `epsilonPrim` and `epsilonKeyIdeal`. The ML-KEM-1024 terms stay open
([ML-KEM-1024 terms](#ml-kem-1024-terms)).

**Limits.** Nothing relates the oracles to the concrete hashes
([Standard-model hash terms](#standard-model-hash-terms)).

### Legacy ML-KEM-768

Legacy ML-KEM-768 results are retained only as reference/vector evidence; they are not the active
schemeId-3 binding.

| Statement | Guarantee |
| --- | --- |
| `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` | A legacy ML-KEM-768 result, not a result about the active schemeId-3 binding |

**Limits.** Explicit ML-KEM-768 results remain conditional on their named assumptions. They do
not prove an active concrete-to-ROM bridge or bound the active detection theorem's key-including
SPR-CCA term ([Active detection](#active-detection)).

## Not proved

Each subsection expands one row of the Remaining table.

### ML-KEM-1024 terms

Every ML-KEM-1024 quantity is a named term or hypothesis, never a number:

- the MLWE advantages and the primitive/key-idealization residuals of the SPR bounds;
- the IND-CPA advantages of the random-oracle reductions;
- the ANO-CCA, IND-CCA and unintended-key advantages of `reductionB`/`reductionC`/`reductionD`;
- the ciphertext spread `γ`;
- the decapsulation-failure value `δ₂`.

The hybrid ANO-CCA bound (`KEM.hybrid_ANO_CCA_Advantage_le`) is conditional: the advantages of
`reductionB`, `reductionC` and `reductionD`, the correctness error `δ₂` and the ciphertext spread
`γ` (hypotheses `CorrectnessError`, `CtSpread`) are not bounded here. The bound has a
random-oracle-leg form (`KEM.hybrid_ANO_CCA_Advantage_le_of_realizes`), but no random-oracle ML-KEM
is instantiated in it. The schemeId-3 instance uses the concrete leg: a standard-model `ProbComp`
KEM running its concrete hashes, so its three leg-2 advantages are standard-model quantities.
There is no KEM IND-CPA-to-MLWE bridge. The ML-KEM-1024 failure-probability value is
an independent hypothesis; no concrete value is asserted here.

Treat correctness/failure probability and any unsupported reduction as hypotheses, not
established bounds. No parameter migration or vector replay by itself proves security, ANO-CCA,
active detection, byte-to-game correspondence, or wire conformance. The ERC specifies ML-KEM-1024
(ethereum/ERCs `c5fab622`); this checkout does not establish wire conformance or deployed 1024
behavior.

### Standard-model hash terms

With the ERC's concrete hashes, the passive capstone leaves the two `sharedSecretHiding` terms,
the two `blindingAdvantage` terms and `pBad` unbounded; a small value for any of them needs a hash
model. The random-oracle capstone replaces them, but it is a different game in a different model,
and nothing relates the oracles to SHA3-256, SHA-256 or keccak256. The Limits of
[Auxiliary data (tag, address)](#auxiliary-data-tag-address) explain why a statistical distance
does not bound `blindingAdvantage` usefully.

### Active detection

False positives for announcements crafted by an active sender are bounded only by the
SPR-CCA/SSMT-CCA terms. The random-oracle false-positive bound covers honest announcements only.
The conditional bound of [Completeness and detection](#completeness-and-detection) is by named
SPR-CCA, SSMT-CCA smoothness, and auxiliary-collision terms. No concrete bound for these terms is
established for the legacy ML-KEM-768 hybrid; existing ciphertext-only decompositions do not
cover the active profile's key-including term. The simulator is a parameter, and the SPR-CCA,
SSMT-CCA and auxiliary-collision quantities are unbounded terms of the bound, not hypotheses.

### Offset model

In the standard model the offset range `[1, n-1]` against uniform `ZMod n` is not modelled and the
sampler's law carries `pBad` as a hypothesis. The random-oracle capstone pays for both, but only
for the fuel-truncated sender: the unbounded sampler's law is not formalised in that model.
Neither that offset range nor the case `s + h ≡ 0 (mod n)`, where the stealth point is the
identity, is bounded in the standard model. The offset-failure case is bounded conditionally on
`pBad` ([Offset rejection](#offset-rejection)).

`pBad` is a hypothesis; no small value is proved. `rejectBound_one` inhabits it at `pBad = 1`, and
every `pBad ≥ 1/2` makes the unlinkability bound trivial. A small `pBad` for SHA-256 on honest
shared secrets needs a hash model. `Scheme3ROM` provides one, where the capstone pays
`6 * offsetBadRate` for the rejection, for the fuel-truncated sender only. The sender's timing
within one attempt is not modelled.

### Wire and scanner

No full wire conformance and no live concrete-to-ROM bridge are proved. Fixture parts that need
ML-KEM execution are not replayed: keygen, encaps and decaps in V3-06/V3-20, V3-09's `ek`, `ss_pq`
generation, and V3-08a's outcome, whose decapsulation the fixture does not give. The combiner-ROM
bridge does not cover a typed query with a key or ciphertext of another size. The byte sender of
the passive-game bridge (c) does not apply `ekCheck`; `generateStealthAddress` applies it, and no
game runs it. Bridge (a), the scanner bridge of `Scheme3BytesGame`, is stated for encoded typed
announcements only.

Packer injectivity holds only on size-correct domains
([Sizes and packing](#sizes-and-packing)). An implementation or an active game must therefore
validate sizes (the FIPS 203 encapsulation-key check); no Lean game here enforces it.

### Spec surface outside the model

ERC §2.3 (registry and scheme selection) and the wallet's SHOULD-level checks of §2.5 concern the
ERC-6538 registry, which the model does not contain. The
[annotated ERC](https://skanislav.github.io/pq-sap/erc8441.html) marks these passages out of scope,
together with rationale, implementation practice and figures from outside analyses. Its Gaps tab
lists only the clauses that a Lean statement could address and does not.

### Evidence limits

16 replay rows rest on `native_decide` and are not axiom-guarded: five legacy ML-KEM-768 rows in
`Erc8441VectorReplay`, two in `MLKEM1024ReferenceChecks` and nine in `Erc8441WireVectors`. They
hash or split 1.6–3.3 KB inputs; the seven that were measured passed 11 GB of kernel memory and
were stopped. The fixture-sync check does not tie a value to the vector its theorem names.

### Side channels

Primitive-level timing and other side channels are not modelled. After the challenge the
scan-stage oracle answers `decapsReject` for every query on the challenge ciphertext, under either
key and for every tag and address, so it answers nothing about the challenge ciphertext. The bound
therefore says nothing about any scan of an announcement that carries the challenge's
`ephemeralPubKey`. These scans are the recipient's own scan (it reaches `matched` while every
other scan stops earlier), and the scan of a later announcement that reuses the same bytes with a
different tag or address, which anyone can post.

A deployment matches the model only if the scanner skips a repeated `ephemeralPubKey` at entry or
runs in constant time through the address stage. The stage game's challenge is the ciphertext
alone; no statement covers an observer who also sees the challenge's tag and address together with
the stage oracle. The hybrid stage bound is not instantiated at the ERC address check, which also
needs the spending key.

## Build and check

```sh
cd lean
lake exe cache get      # Mathlib oleans only; VCVio and EthLib compile from source
lake build              # a cold build takes hours
python3 scripts/check_citations.py
python3 scripts/build_spec_page.py   # validates spec/map/ and writes docs/spec/erc8441.html
```

For local checkouts with the worktree-cache devcontainer setup, run `pqbuild`
from your Git worktree instead of building on the host bind mount. This
devcontainer setup is not included in the repository. Rebuild and recreate
your local devcontainer once to attach the shared Lake cache volume. The first
build with an empty cache can still be cold; later worktrees on the same
Docker engine reuse matching proof and dependency artifacts. Each worktree
keeps its own staged sources and build directory, including its own copy of
the prebuilt Mathlib seed when it uses the image's pins.

Use `pqbuild` or `pqsync lake …` for commands that use this cache: these
entrypoints serialize cache access across worktrees. For a worktree with a
different dependency pin, run `pqsync lake exe cache get` first if its
Mathlib artifacts are not already available.

CI runs `lake build` and rejects any `sorry` or warning under `lean/PqStealth/`.
Never `lake update` casually: the pin is reviewed; see
[`lean/docs/maintenance/vcvio-pin.md`](lean/docs/maintenance/vcvio-pin.md).

Contribution requirements are in [`CONTRIBUTING.md`](CONTRIBUTING.md); agent conventions are in [`AGENTS.md`](AGENTS.md).
