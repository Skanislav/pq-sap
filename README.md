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
checked by `lake build`; everything in **Remaining** is open. The bounds are conditional
theorems: the ML-KEM-1024 terms (ANO-CCA, IND-CCA, IND-CPA, MLWE, unintended-key, failure
probability, ciphertext spread) stay named terms or hypotheses, and no statement here claims wire
conformance. The SEC 2 facts (`Nat.Prime p`, `Nat.Prime n`, annihilation by `n`) are proved, and
`_sec2` corollaries discharge them.

For a clause-by-clause reading of the ERC against the Lean declarations — what is proved, what
holds only in the typed model, what is checked on the pinned vectors, and what has no Lean
counterpart — open the **[annotated ERC-8441](https://skanislav.github.io/pq-sap/erc8441.html)**.
It renders the pinned ERC text with every mapped passage highlighted by status; clicking one lists
the map rows and the Lean statements they cite, linked to the source at the commit it was built
from. CI publishes it from `main` and attaches it to every run as the `erc8441-annotated`
artifact; `python3 lean/scripts/build_spec_page.py` builds it locally. The rows live in
[`lean/docs/spec/map/`](lean/docs/spec/map/); [updating the page](lean/docs/maintenance/spec-page.md)
explains how to change them.
Longer prose is in [Existing proof results](#existing-proof-results) and
[Not proved](#not-proved).

**Done**

| Piece | Result | Modules |
| --- | --- | --- |
| Ciphertext anonymity | Reduced to the ML-KEM-1024 SPR bound: MLWE advantages of named reductions plus primitive/key-idealization terms; the ECDH leg is a free rider | `HybridMLKEM`, `HybridCombineLink` |
| Auxiliary data (tag, address) | `auxKeyIndependence` reduced to two `blindingAdvantage` terms; the spending key drops out exactly | `AddressBlinding` |
| Offset rejection | Fuel-bounded retry and the ERC rejection sampler each cost at most `2 * pBad`; the retry converges to the sampler with error `rejectProb^(fuel+1)`; publishing the attempt count costs at most `2 * pBad`; exact rejection rate of a uniform digest | `OffsetRetry`, `OffsetDigest`, `OffsetSampler` |
| ERC byte functions | SEC1 codec with exact decoder acceptance set, `ethAddress`, compressed-point packers, and the capstone with every byte function fixed to the ERC's | `Secp256k1Codec`, `Secp256k1ScalarMul`, `Scheme3Secp256k1Concrete` |
| SEC 2 facts | `Nat.Prime p` and `Nat.Prime n` by Pratt certificates; the curve has exactly `n` points, so every point is annihilated by `n`; the capstone and its inhabitance witness with all three discharged | `Secp256k1Sec2`, `Erc8441Sec2Closed` |
| Byte layer and bridges | 1634-byte meta-address decoder with exact acceptance set, `ekCheck` (FIPS 203 §7.2), seed split, announcement codec, `scanBytes` with schemeId dispatch before parsing; scanner, combiner and passive-game bridges; combiner-ROM bridge (equal output distributions for computations whose typed combiner queries are size-correct); byte-level capstone | `Scheme3Bytes`, `Scheme3BytesGame` |
| ERC scanner and timing | ERC scanner (skips invalid offsets), generic and at the ERC types (`erc8441Scheme3Erc`): acceptance implies model acceptance, false positives at most the model's, unlinkability equal, completeness `δ + pBad` for the fuel sender and the sampler; scan stages, and stage-oracle and cost-oracle games equal to ANO-CCA of named embeddings | `ScannerErc`, `ScannerTiming` |
| Active anonymity | Hybrid ANO-CCA with a random-oracle combiner, bounded by named ML-KEM-1024 ANO-CCA/IND-CCA/unintended-key reductions, `keyCollisionProb`, `qDpre·γ`, `δ₂` and `(qPre+qPost)/2^256`; schemeId-3 instance (also with the SEC 2 facts discharged); match-oracle (ANO-PCA) and scan-stage corollaries | `CCAHybridBound`, `CCAHybridMLKEM1024` |
| Fixtures | V1-03/04/05; V3-01, V3-02, V3-02a, V3-03, V3-04, V3-05, V3-06a, V3-06b, V3-07, V3-09 (secp256k1 parts), V3-10, V3-11, V3-12, V3-13, V3-14, V3-15, V3-16, V3-17, V3-18, V3-19 replayed, scanner rows with the fixture's `ss_pq` as decapsulation output; V3-08a as metadata invariance only (outcome excluded); CI runs the Python reference runner and checks every Lean fixture literal against the pinned JSON | `Secp256k1CodecVectors`, `Erc8441WireVectors`, `lean/scripts/check_fixture_sync.py` |
| Sizes and packing | Honest 1024 key/ciphertext sizes; packer injectivity on size-correct inputs | `MLKEM`, `HybridCombineLink` |
| Completeness and detection | δ-composition and scheme-3 completeness; conditional false-positive bounds. With every ERC hash a random oracle, the ERC scanner accepts an honest announcement made for another honest recipient with probability at most `1/(n-1) + 2⁻²⁵⁶ + 2⁻⁸·(2⁻²⁵⁶ + 2⁻¹⁶⁰)`, at every retry budget | `DeltaCompleteness`, `Scheme3`, `DetectionSoundness`, `Scheme3ROM`, `Scheme3ROMDetection` |
| Key collision | Two honest secp256k1 key generations give the same public key with probability at most `1/(n-1)`, which bounds `keyCollisionProb` of the hybrid for every second leg | `Secp256k1KeyCollision` |
| ERC-5564 methods (§2.8) | `generateStealthAddress`, `checkStealthAddress` and `computeStealthKey` at the ERC's byte interface: a malformed caller key is an error and a malformed announcement field a `false`; the check agrees with the scanner; `computeStealthKey` returns a key exactly when the check says `true`, that key's address is the announced one, and the key with its `ss` gives the master key back; the sender's own announcement is matched by the recipient, with the ECDH agreement proved and the hypotheses witnessed | `Erc8441Methods` |
| Passive unlinkability (random-oracle hashes) | With every ERC hash a random oracle, the unlinkability advantage of the retrying sender, at every retry budget, is at most the two ML-KEM-1024 SPR bounds of a named ciphertext-only reduction, the ML-KEM-1024 IND-CPA advantages of the two named combiner-hit reductions, `2·qC/2²⁵⁶ + 2·qA/2²⁵⁶` for an adversary making at most `qC` combiner and `qA` view-tag/offset queries, and `6·offsetBadRate` for the offset rejection; the hypotheses are inhabited and a `_sec2` corollary discharges the SEC 2 facts | `Scheme3ROM`, `Scheme3ROMUnlink` |

**Remaining**

| Gap | What is missing |
| --- | --- |
| ML-KEM-1024 terms | Every ML-KEM-1024 quantity is a named term or hypothesis, never a number: the MLWE advantages and the primitive/key-idealization residuals of the SPR bounds, the IND-CPA advantages of the random-oracle reductions, the ANO-CCA, IND-CCA and unintended-key advantages of `reductionB`/`reductionC`/`reductionD`, the ciphertext spread `γ`, and the decapsulation-failure value `δ₂`. There is no KEM IND-CPA-to-MLWE bridge, and leg 2 is a standard-model `ProbComp` KEM, so a random-oracle proof for ML-KEM cannot be substituted into the active bound as it stands |
| Standard-model hash terms | With the ERC's concrete hashes, the passive capstone leaves the two `sharedSecretHiding` terms, the two `blindingAdvantage` terms and `pBad` unbounded; a small value for any of them needs a hash model. The random-oracle capstone replaces them, but it is a different game in a different model, and nothing relates the oracles to SHA3-256, SHA-256 or keccak256 |
| Active detection | False positives for announcements crafted by an active sender are bounded only by the SPR-CCA/SSMT-CCA terms; the random-oracle false-positive bound covers honest announcements only |
| Offset model | In the standard model the offset range `[1, n-1]` against uniform `ZMod n` is not modelled and the sampler's law carries `pBad` as a hypothesis. The random-oracle capstone pays for both, but only for the fuel-truncated sender: the unbounded sampler's law is not formalised in that model |
| Wire and scanner | No full wire conformance. Fixture parts that need ML-KEM execution are not replayed (keygen, encaps and decaps in V3-06/V3-20, V3-09's `ek`, `ss_pq` generation, and V3-08a's outcome, whose decapsulation the fixture does not give). The combiner-ROM bridge does not cover a typed query with a key or ciphertext of another size, and the byte sender does not apply `ekCheck` |
| Spec surface with no Lean counterpart | ERC §2.3 (registry and scheme selection) exists only as the ERC's text, and so do the wallet's SHOULD-level checks of §2.5; see the Gaps tab of the [annotated ERC](https://skanislav.github.io/pq-sap/erc8441.html) |
| Evidence limits | 16 replay rows rest on `native_decide` and are not axiom-guarded: five legacy ML-KEM-768 rows in `Erc8441VectorReplay`, two in `MLKEM1024ReferenceChecks` and nine in `Erc8441WireVectors`. They hash or split 1.6–3.3 KB inputs; the seven that were measured passed 11 GB of kernel memory and were stopped. The fixture-sync check does not tie a value to the vector its theorem names |
| Side channels | Primitive-level timing is not modelled. The scan-stage oracle answers nothing about the challenge ciphertext, so every scan of an announcement carrying the challenge's `ephemeralPubKey` is outside the bound: the recipient's own scan, and a re-announcement of the same bytes with another tag or address. The hybrid stage bound is not instantiated at the ERC address check, which also needs the spending key |

## Existing proof results

Every statement is checked by `lake build`; `lean/PqStealth/Axioms.lean` freezes
the axioms of the headline theorems, so a `sorry` or a new axiom fails the build.

- **KEM anonymity (CPA).** Games and advantages for ciphertext anonymity, and the
  unlinkability reduction (`Games`, `KEMAnonymity`).
- **ML-KEM-1024.** Active schemeId-3 target: `MLKEM`, `SPRTwoHop`, and
  `HybridMLKEM` provide 1024-specific two-hop and three-MLWE SPR decompositions,
  plus a conditional passive parallel-hybrid capstone. Honest K-PKE key generation
  and encryption, and internal keygen/encapsulation constructors, have proved
  encoded component sizes 1536 + 32 and 1408 + 160 bytes respectively (1568 bytes
  each). This is not full wire conformance or a byte-to-game bridge. Primitive
  idealizations and simulator residuals remain assumptions; there is no KEM
  IND-CPA-to-MLWE reduction or concrete 1024 security/failure bound.
- **Closed passive unlinkability.** `ClosedUnlinkability` proves
  `mlkem1024_unlinkAdvantage_le_three_mlwe_compressed` conditionally, with both
  shared-secret-hiding terms, auxiliary-key independence, six seeded-MLWE
  advantages, and explicit primitive/key-idealization residuals. The
  compressed-uniform ciphertext makes encoding regularity zero. This is an
  ML-KEM-only result (`StealthScheme.ofKEMFull mlkem1024KEM auxGen`), not the
  ECDH/ML-KEM scheme-3 hybrid: the shared-secret-hiding terms are unreduced KEM
  IND-CPA advantages and `auxKeyIndependence` is unbounded for arbitrary `auxGen`.
  It is not a concrete bound, ANO-CCA result, byte-to-game bridge, or
  wire-conformance claim.
  `HybridCombineLink` separately gives a typed secp256k1/ML-KEM-1024 scheme-3
  bound that reduces only the ciphertext-anonymity term (the secp256k1 leg enters
  solely as a ciphertext free rider); both hybrid shared-secret-hiding terms and
  auxiliary-key independence stay unreduced in that theorem (the `_blinding` corollary below
  replaces it), and no secp256k1 hardness assumption
  or combiner property is used. SEC 2 hypotheses, the ECDH map,
  key-reconstruction functions, and fixed-width packers remain inputs.
  `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited` shows its hypotheses are
  jointly satisfiable at the `secp256k1KEM` instance with the honest spending-key generator
  `spendingPubOfScalar`, given the SEC 2 facts.
- **Address blinding.** `AddressBlinding` bounds `auxKeyIndependence` for an address of the
  ERC-8441 shape `addrOf (P + h(k)·G)` with a total `h` and honest spending keys `s·G`
  (`secp256k1_scheme3_auxKeyIndependence_le`). The bound is the sum of the two
  adversary-dependent `blindingAdvantage` terms, the advantage of a named reduction in
  distinguishing `(viewTag k, h k)` from `(viewTag k, uniform)`. Translation invariance of
  the uniform scalar removes the spending key exactly. This adds no assumption beyond the
  SEC 2 hypotheses (`Nat.Prime p`, annihilation by `n`) that already define the scalar action.
  `secp256k1_scheme3_auxKeyIndependence_le` does not take `Nat.Prime n`; only the separate
  generator witness `honestSpendingKeys_spendingPubOfScalar` uses it. The conditional
  corollary `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` substitutes this
  bound for the `auxKeyIndependence` term of the active 1024 bound; it also consumes `Nat.Prime n`
  through `secp256k1KEM`. Four summands stay unreduced: both `sharedSecretHiding` terms and both
  `blindingAdvantage` terms, alongside both ML-KEM idealization hypotheses. No term depends on
  secp256k1 or ECDH hardness: the ECDH ciphertext `r·G` is independent of the recipient, so
  ciphertext anonymity rests on ML-KEM alone. `viewTag`, `h`, `addrOf`, the ECDH map `f`, the
  domain separator `ds` and the packers are arbitrary parameters, not the ERC's SHA-256 view-tag
  and offset derivations or keccak address. `..._blinding_inhabited` shows the hypotheses are
  jointly satisfiable with the honest generator `spendingPubOfScalar`, given the SEC 2 facts. It
  is a conditional bound with unreduced terms, not a closure of the unlinkability gap.
- **ERC-8441 byte functions over secp256k1.** `Secp256k1Codec` defines the SEC1 compressed
  encoding and its decoder; under `Nat.Prime p` the encoder is injective
  (`compressPoint_injective`) and the decoder accepts exactly the canonical encodings of affine
  points (`decompressPoint_eq_some_iff`). It also defines the Ethereum address
  `ethAddress = keccak256(x ‖ y)[12..32]`. `Secp256k1ScalarMul` restates point addition and
  double-and-add on coordinates with a Fermat inverse, and proves them equal to Mathlib's `+`
  and `•` (`toXY_add`, `toXY_nsmul`). `secp256k1Packers1024_injOn` gives the compressed-point
  combiner packers. `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` is the retry capstone with
  every byte function fixed to the ERC's (domain separator, packers, `ss_ec = x`, view tag,
  `ethAddress`, offset); its residual terms and hypotheses are those of the retry capstone.
  `erc8441_scheme3_mlkem1024_hypotheses_inhabited` shows those hypotheses are jointly
  satisfiable given the SEC 2 facts; `Erc8441Sec2Closed` restates both with the facts discharged
  (`erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2`). `Secp256k1CodecVectors` replays
  V3-04, V3-13 and V3-16, and the point-validation parts of V3-03, V3-12 and V3-18, including the
  address and `ss_ec` computed by the capstone's own `erc8441StealthAddress` and `xCoordBytes`.
  All its rows are kernel-checked (`decide +kernel`) and axiom-guarded.
- **SEC 2 facts.** `Secp256k1Sec2` proves `Secp256k1.p_prime` and `Secp256k1.n_prime` with
  Mathlib `primality` certificates, `secp256k1_natCard_points` (the curve has exactly `n`
  points: `n • G = 0`, and `-7` is not a cube in `𝔽_p`, so there is no 2-torsion), and
  `secp256k1_pointOrderDividesN`. The parameterised theorems keep their `hp`/`hord`/`hn` binders
  as general statements; the `_sec2` corollaries are the closed ones.
- **ERC sender and scanner.** `OffsetSampler` models the ERC's rejection sampler as one
  encapsulation conditioned on a valid offset (`ercEncapsMeasure`); its unlinkability is at most
  the plain scheme's plus `2 * pBad` (`erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le`),
  and the fuel sender converges to it (`retry_tendsto_erc`). `ScannerErc` defines the ERC scanner
  `StealthScheme.scheme3Erc`, which skips invalid offsets, with false positives at most the
  model's and completeness `δ + pBad` (`scheme3Erc_completeWithin_withRetry`).
- **Byte layer.** `Scheme3Bytes` implements the 1634-byte meta-address decoder
  (`decodeMetaAddress_eq_some_iff`: accepted exactly on canonical encodings of nonidentity points
  and well-formed keys), `ekCheck`, `seedSplit`, the announcement codec and `scanBytes`, which
  dispatches on the schemeId before parsing (`scanBytes_of_schemeId_ne`). `Scheme3BytesGame`
  links them to the typed model: byte scan `matched` iff typed scan plus the ERC's offset and
  identity skips (`scanBytes_encodeAnnouncement_eq_matched_iff`), the hashed bytes are the
  typed combiner's (`scanSecret_eq_concreteCombine`), the byte-level unlinkability game equals
  the typed one for the named `byteAdvTyped` (`unlinkAdvantage_onBytes_eq`), and a computation
  whose typed combiner queries are size-correct has the same output distribution with a
  byte-level combiner random oracle as with the typed one, raw byte queries unrestricted
  (`erc8441_combiner_bytesRO_evalDistEq_typedRO`).
- **Hybrid ANO-CCA.** `KEM.hybrid_ANO_CCA_Advantage_le` bounds the ANO-CCA advantage of the
  parallel hybrid with a lazily sampled random-oracle combiner by the ML-KEM leg's ANO-CCA
  advantage of `reductionB` plus twice the sum of `keyCollisionProb`, `qDpre · γ`, `δ₂`, the
  IND-CCA advantage of `reductionC` plus `(qPre + qPost) / |K₂|`, and the unintended-key
  advantage of `reductionD`. `mlkem1024_hybrid_ANO_CCA_Advantage_le` instantiates it at
  secp256k1 ‖ ML-KEM-1024 (`_sec2` with the SEC 2 facts discharged), and
  `mlkem1024_hybrid_ANO_PCA_Advantage_le` and `mlkem1024_hybrid_ANO_STAGE_Advantage_le` carry it
  to the match oracle and the scan-stage oracle.
- **Passive unlinkability with random-oracle hashes.** `erc8441_scheme3_rom_unlinkAdvantage_le`
  bounds `romUnlinkAdvantage`, the unlinkability advantage of the scheme-3 sender at every retry
  budget when the combiner, the view-tag/offset hash and the address hash are one lazily sampled
  random oracle. The bound is the two ML-KEM-1024 SPR bounds of the named ciphertext-only
  reduction `romReducedAdv`, the ML-KEM-1024 IND-CPA advantages of the named combiner-hit
  reductions `romOwReduction true/false`, `2·qC/2²⁵⁶ + 2·qA/2²⁵⁶` under the two query budgets,
  and `6 · offsetBadRate`. `erc8441_scheme3_rom_hypotheses_inhabited` witnesses the hypotheses and
  `erc8441_scheme3_rom_unlinkAdvantage_le_sec2` discharges the SEC 2 facts. The ML-KEM-1024 terms
  stay open, and nothing relates the oracles to the concrete hashes.

- **Legacy ML-KEM-768.** Retained only as reference/vector evidence; no longer
  the active schemeId-3 binding.

## Not proved

- **Passive versus active anonymity.** The unlinkability adversary gets no
  decapsulation oracle. Its anonymity term needs only ciphertext-only ANO-CPA
  (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`). The hybrid ANO-CCA bound
  (`KEM.hybrid_ANO_CCA_Advantage_le`) is conditional: the ML-KEM-1024 ANO-CCA, IND-CCA and
  unintended-key advantages of `reductionB`, `reductionC` and `reductionD`, the correctness
  error `δ₂` and the ciphertext spread `γ` (hypotheses `CorrectnessError`, `CtSpread`) are not
  bounded here. `keyCollisionProb` for secp256k1 ‖ ML-KEM-1024 is at most `1/(n-1)`
  (`secp256k1KEM_keyCollisionProb_le`; the ML-KEM-1024 factor is bounded by 1). The three leg-2
  advantages are standard-model quantities (leg 2 is a `ProbComp` KEM running its concrete
  hashes); a random-oracle proof for ML-KEM cannot be substituted into the theorem as it stands.
  "Key-revealing" ANO-CCA means the adversary receives the real hybrid shared secret after the
  challenge, not a secret key. A PCA-specific reduction (dropping `qDpre · γ`) is not formalised;
  the match-oracle and scan-stage bounds go through the CCA embedding, and their query bound is
  a hypothesis on the embedded adversary (no lemma derives it from the oracle adversary's own
  query count). The combiner is a classical random oracle on typed tuples: there is no QROM
  statement, and the byte combiner is related to it only for size-correct queries
  (`Scheme3BytesGame`). `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` remains legacy.
- **ML-KEM-1024 proof boundary.** Treat correctness/failure probability and
  any unsupported reduction as hypotheses, not established bounds. No
  parameter migration or vector replay by itself proves security, ANO-CCA,
  active detection, byte-to-game correspondence, or wire conformance. The
  ERC now specifies ML-KEM-1024 (ethereum/ERCs `c5fab622`); this checkout does
  not establish wire conformance or deployed 1024 behavior.
- **Packing.** `CombinerPackers.InjOn` with `combinerPackers1024_injOn_witness` (active ML-KEM-1024: `t̂ ‖ ρ` = 1536 + 32 B and `u ‖ v` = 1408 + 160 B, each 1568 B) and `combinerPackers_injOn_witness` (legacy 768) gives injectivity only on size-correct domains; `keygenInternal_mlkem1024_mem` and `encapsInternal_mlkem1024_mem` show honest 1024 outputs lie in them. Injectivity off that domain is not claimed: the packers zero-pad and truncate to 1568 bytes. An implementation or an active game must therefore validate sizes (the FIPS 203 encapsulation-key check); no Lean game here enforces it. `secp256k1Packers1024_injOn` adds the compressed-point packers on the same ML-KEM domains. A byte-to-game bridge is not proved, and no security bound uses `InjOn`.
- **Completeness.** `scheme3_completeWithin` bounds missed detections by the hybrid decapsulation
  failure `δ`; component composition gives `δ = δ₁ + δ₂`, and the ECDH leg's `δ₁ = 0`. The
  ML-KEM-1024 failure-probability value is an independent hypothesis; no
  concrete value is asserted here.
- **Detection.** `scheme3_falsePositiveRate_le` bounds false positives by named SPR-CCA,
  SSMT-CCA smoothness, and auxiliary-collision terms. These are formal conditional bounds, not
  vacuous ones. No concrete bound for these terms is established for the legacy
  ML-KEM-768 hybrid; existing ciphertext-only decompositions do not cover the
  active profile's key-including term. `falsePositiveRate_le_of_mlkem1024Reference` gives the same
  conditional shape for the ML-KEM-only adapter (`StealthScheme.ofKEMFull mlkem1024KEM auxGen`),
  not for the scheme-3 hybrid. The simulator is a parameter, and the SPR-CCA, SSMT-CCA and
  auxiliary-collision quantities are unbounded terms of the bound, not hypotheses.
- **Blinding indistinguishability.** `AddressBlinding` removes the spending-key dependence of
  `auxKeyIndependence` for the address `addrOf (P + h(k)·G)` but leaves `blindingAdvantage`
  unbounded: the advantage of the reduction `blindReduction` in telling `(viewTag k, h k)` from
  `(viewTag k, uniform)`. It is a computational term and no numeric estimate is established.
  In this standard-model formulation, with a fixed `h` and no oracle, a statistical distance does
  not bound it usefully: `h` is deterministic on `|K|` secrets, and the ideal sample gives each
  point `(v, x)` mass at most `p_max / n`, where `p_max` is the largest view-tag probability. So
  the statistical distance is at least `1 - |K| · p_max / n`, about `1 - 2⁻⁸` for a near-uniform
  one-byte tag and `|K| = 2²⁵⁶`. This depends on the tag marginal (a constant tag gives no such
  estimate). The random-oracle capstone replaces this term by ML-KEM-1024 terms and
  `6 · offsetBadRate` (below), in a different model, so it leaves this one untouched.
  `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` instantiates `addrOf := ethAddress` and the point
  encoding but leaves `blindingAdvantage` unbounded. In the standard model neither the offset
  range `[1, n-1]` against uniform `ZMod n` nor the case `s + h ≡ 0 (mod n)`, where the stealth
  point is the identity, is bounded; the offset-failure case is bounded conditionally on `pBad`
  (below).
- **Offset rejection.** `OffsetRetry` models the ERC's failing `offsetScalar` (zero or `≥ n`
  hash) as a retrying announcement (`KEM.withRetry`, at most `fuel + 1` attempts, any fuel). The
  retrying scheme's unlinkability advantage is at most the plain scheme's plus `2 * pBad`
  (`unlinkAdvantage_withRetry_le`), where `pBad` bounds the chance that one encapsulation yields
  an invalid offset, for every honest key (`hbad`).
  `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry` combines this with the
  address-blinding capstone; the offset is computed from the 32-byte hybrid `ss` as the ERC
  hashes it (`vecToByteArray`), through the total scalar `offsetTotal`. The same coupling gives
  `KEM.withRetry_correctOnSupport`, δ-correctness at `δ + pBad` (`KEM.withRetry_deltaCorrect`)
  and a false-positive rate at most `+ pBad` (`falsePositiveRate_ofKEMFull_withRetry_le`).
  `pBad` is a hypothesis; no small value is proved. `rejectBound_one` inhabits it at `pBad = 1`,
  and every `pBad ≥ 1/2` makes the unlinkability bound trivial. `2^256 − n + 1` of the `2^256`
  digests fail, so a uniform digest is unusable with probability exactly `offsetBadRate`
  (`OffsetDigest`); the ERC's "below 2^-127" is a heuristic for a uniformly random digest. A small
  `pBad` for SHA-256 on honest shared secrets needs a hash model: `Scheme3ROM` provides one, where
  the capstone pays `6 * offsetBadRate` for the rejection, for the fuel-truncated sender only. `OffsetSampler` also models the ERC's rejection sampler, one
  encapsulation conditioned on a valid offset (`ercEncapsMeasure`). Its unlinkability is at most
  the plain scheme's plus `2 * pBad` (`ercUnlinkAdvantage_le`), the fuel sender converges to it
  with error `rejectProb^(fuel+1)` (`retry_tendsto_erc`), and publishing the attempt count costs
  at most `2 * pBad` (`unlinkAdvantage_withRetryCount_le`). The ERC scanner
  `StealthScheme.scheme3Erc` skips announcements whose offset derivation fails, so it rejects the
  fuel-exhaustion fallback; its completeness is `δ + pBad`, not `δ`, because conditioning on a
  valid offset can concentrate decapsulation failures. The sender's timing within one attempt is
  not modelled.
- **Legacy SPR results.** Explicit ML-KEM-768 results remain conditional on
  their named assumptions; they do not prove an active concrete-to-ROM bridge
  or bound the active detection theorem's key-including SPR-CCA term.
- **Byte-to-game correspondence.** The scanner, combiner and passive unlinkability game are
  bridged from bytes to the typed model (`Scheme3BytesGame`). In the random-oracle model a
  byte-level combiner oracle and the typed one give equal output distributions for computations
  whose typed queries are size-correct; a typed query with a key or ciphertext of another size is
  not covered. The byte sender does not apply `ekCheck`, and bridge (a) is stated for encoded
  typed announcements only. No live concrete-to-ROM bridge and no full wire conformance are
  proved.
- **secp256k1.** The SEC 2 facts are proved (`Secp256k1Sec2`). Key generation and encapsulation
  sample nonzero scalars, and decapsulation rejects identity ciphertexts. When the ECDH result is
  the identity, `scanBytes` hashes 32 zero bytes, mirroring `xCoordBytes`, where the Python
  reference raises; the case is unreachable for valid keys.
- **Side channels.** Scanner timing is modelled under data-independent primitives as a stage
  oracle, and as a cost oracle obtained from it (`KEM.ANO_COST_Advantage_eq_ANO_CCA`);
  `KEM.ANO_STAGE_Advantage_eq_ANO_CCA` reduces it to ANO-CCA of a named embedding, and
  `mlkem1024_hybrid_ANO_STAGE_Advantage_le` bounds it by the hybrid ANO-CCA terms, for every
  stage function on the pair of leg keys (it is not instantiated at the ERC address check, which
  also needs the spending key; `stoOfDecaps_scheme3ScanStage` ties the oracle to the real scanner
  for a KEM whose public key is the meta-address). After the
  challenge the oracle answers `decapsReject` for every query on the challenge ciphertext, under
  either key and for every tag and address. So the bound says nothing about any scan of an
  announcement that carries the challenge's `ephemeralPubKey`: the recipient's own scan (it
  reaches `matched` while every other scan stops earlier), and a later announcement that reuses
  the same bytes with a different tag or address, which anyone can post. A deployment matches
  the model only if the scanner skips a repeated `ephemeralPubKey` at entry or runs in constant
  time through the address stage. The stage game's challenge is the ciphertext alone; no
  statement covers an observer who also sees the challenge's tag and address together with the
  stage oracle. Primitive-level timing and other side channels are not modelled.

## Build and check

```sh
cd lean
lake exe cache get      # Mathlib oleans only; VCVio compiles from source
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
