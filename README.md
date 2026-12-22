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
| [`docs/`](docs/) | Design and research notes, indexed by topic |
| [`lean/docs/`](lean/docs/) | Proof explanations, active-security gaps, review handoff, and maintenance notes |

The typed models are described in the [Lean module map](lean/README.md) and
[composable-model design note](lean/docs/composable-scheme-models.md). They do
not claim full ERC wire conformance or prescribe a data carrier for Scheme 3.

## Status

Scope: passive unlinkability and detection for schemeId 3 (secp256k1 ECDH ‖ ML-KEM-1024).
Everything listed as done is checked by `lake build`. The bounds are conditional theorems. The
uniform rejection count and the decode, hash and coordinate fixture rows are hypothesis-free
evaluations; the Mathlib-level fixture rows (point arithmetic, the capstone's own address and
`ss_ec`) hold under the SEC 2 hypotheses `Nat.Prime p` and, for the capstone rows, annihilation
by `n`. Details are in
[Existing proof results](#existing-proof-results) and [Not proved](#not-proved).

**Done**

| Piece | Result | Modules |
| --- | --- | --- |
| Ciphertext anonymity | Reduced to the ML-KEM-1024 SPR bound: MLWE advantages of named reductions plus primitive/key-idealization terms; the ECDH leg is a free rider | `HybridMLKEM`, `HybridCombineLink` |
| Auxiliary data (tag, address) | `auxKeyIndependence` reduced to two `blindingAdvantage` terms; the spending key drops out exactly | `AddressBlinding` |
| Offset rejection | Fuel-bounded retry costs at most `2 * pBad`; exact rejection rate of a uniform digest | `OffsetRetry`, `OffsetDigest` |
| ERC byte functions | SEC1 codec with exact decoder acceptance set, `ethAddress`, compressed-point packers, and the capstone with every byte function fixed to the ERC's | `Secp256k1Codec`, `Secp256k1ScalarMul`, `Scheme3Secp256k1Concrete` |
| Fixtures | V3-04, V3-13, V3-16 and the point-validation parts of V3-03, V3-12, V3-18 replayed, including on the capstone's own definitions | `Secp256k1CodecVectors` |
| Sizes and packing | Honest 1024 key/ciphertext sizes; packer injectivity on size-correct inputs | `MLKEM`, `HybridCombineLink` |
| Completeness and detection | δ-composition and scheme-3 completeness; conditional false-positive bounds | `DeltaCompleteness`, `Scheme3`, `DetectionSoundness` |

**Remaining**

| Gap | What is missing |
| --- | --- |
| Residual terms | No bound on the two `sharedSecretHiding` terms, the two `blindingAdvantage` terms, the ML-KEM primitive/key-idealization terms (no KEM IND-CPA-to-MLWE bridge), or `pBad`; the MLWE advantages stay as named assumption terms. A small `blindingAdvantage` or `pBad` needs a hash model (e.g. a random oracle) that is not formalised |
| SEC 2 facts | `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` are hypotheses; non-vacuity holds only modulo them |
| Active security | No ANO-CCA for ML-KEM-1024 or the hybrid; the match-oracle model and active detection are not bounded |
| ML-KEM-1024 failure | No concrete decapsulation-failure value |
| Wire and scanner | No meta-address decoder (1634-byte rule, `ek` check), no scanner, no byte-to-game bridge, no wire conformance; fixtures that need keygen, meta-address decoding, decapsulation or the scanner are not replayed (e.g. V3-01, V3-11, V3-17, V3-08a, V3-15, and the meta-address/scanner outcomes of V3-03, V3-12, V3-18) |
| Offset model | The ERC's unbounded redraw, the offset range `[1, n-1]` against uniform `ZMod n`, and `s + h ≡ 0 (mod n)` are not modelled; the model's scanner accepts the zero-offset fallback that an ERC scanner skips |
| Evidence limits | Hash and scalar-multiplication replay rows rest on `native_decide` and are not axiom-guarded; CI does not run the `python/erc8441_ref` reference runner, so the Lean replay is not cross-checked against it automatically |
| Side channels | Timing and attempt counts are outside the model |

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
  satisfiable given the SEC 2 facts, so non-vacuity holds only modulo the unproved
  `Nat.Prime p`, annihilation by `n`, and `Nat.Prime n`. `Secp256k1CodecVectors` replays
  V3-04, V3-13 and V3-16, and the point-validation parts of V3-03, V3-12 and V3-18 (their
  meta-address and scanner outcomes stay excluded: no decoder or scanner exists), including the
  address and `ss_ec` computed by the capstone's own `erc8441StealthAddress` and `xCoordBytes`.
  Decode-only rows are kernel-checked; hash and scalar-multiplication rows use `native_decide` and
  are not axiom-guarded.

- **Legacy ML-KEM-768.** Retained only as reference/vector evidence; no longer
  the active schemeId-3 binding.

## Not proved

- **Passive versus active anonymity.** The unlinkability adversary gets no
  decapsulation oracle. Its anonymity term needs only ciphertext-only ANO-CPA.
  The ANO-CCA expression in Lean is exactly the same advantage for the named
  adversary that never queries decapsulation
  (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`).
  No concrete ANO-CCA guarantee is established for the active ML-KEM-1024
  profile or hybrid ANO-CCA. `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` remains
  legacy and is an active decomposition, not a bound on the remaining terms.
  The [match-oracle model](lean/docs/active-security/match-oracle-threat-model.md) likewise
  gives an embedding, not an active security bound.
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
  estimate). A random-oracle model for the view-tag and offset hashes would make the gap
  statistical; no such model is formalised here. `erc8441_scheme3_mlkem1024_unlinkAdvantage_le`
  instantiates `addrOf := ethAddress` and the point encoding but leaves `blindingAdvantage`
  unbounded there as well. Not modelled: the ERC's partial offset (`offsetScalar` fails on
  a zero or out-of-range hash) and the sender's behaviour when it fails (aborting or retrying
  conditions the shared secret on success); the ERC offset lying in `[1, n-1]` while the ideal
  scalar ranges over all of `ZMod n`; and the case `s + h ≡ 0 (mod n)`, where the point is the
  identity. The retry bridge below bounds the offset-failure case, conditionally on `pBad`; the
  other gaps are not bounded in Lean.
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
  `pBad` for SHA-256 on honest shared secrets would need a hash model (e.g. a random oracle) that
  the repository does not provide. The sender is fuel-truncated, not the ERC's rejection sampler,
  and the proofs use only that it agrees with a plain encapsulation when the first attempt is
  valid. If every attempt fails, the model publishes the last one with offset `0`, which is the
  address of the registered spending key. The ERC never publishes that; the model's scanner
  (`StealthScheme.ofKEMFull`) accepts it, whereas an ERC scanner skips announcements whose offset
  derivation fails (ERC §2.7). The bounds cover the event. Only the final announcement is
  observable: the number of attempts and the sender's timing are outside the model.
- **Legacy SPR results.** Explicit ML-KEM-768 results remain conditional on
  their named assumptions; they do not prove an active concrete-to-ROM bridge
  or bound the active detection theorem's key-including SPR-CCA term.
- **Byte-to-game correspondence.** The byte combiner is a deterministic SHA3-256 function. The
  proof that the preimage determines inputs on the restricted witness domain does not establish
  injectivity for all queries or a byte-to-tuple oracle game equivalence. No end-to-end
  wire-to-game transfer or live concrete-to-ROM bridge is proved.
- **secp256k1.** `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` remain explicit
  hypotheses. Key generation and encapsulation sample nonzero scalars, and decapsulation
  rejects identity ciphertexts. `Secp256k1Codec` implements compressed-point encoding and
  decoding; the meta-address decoder (the 1634-byte rule and the `ek` check) and the scanner are
  not implemented.
- Timing and other side channels are not modeled.

## Build and check

```sh
cd lean
lake exe cache get      # Mathlib oleans only; VCVio compiles from source
lake build              # a cold build takes hours
python3 scripts/check_citations.py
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

Contributor and agent conventions are in [`AGENTS.md`](AGENTS.md).
