# What links the byte layer to the abstract scheme

Plain status of the gap between `Erc8441Concrete` (bytes) and `Scheme3` / the
abstract hybrid theorems. This records the proved links and remaining limits. The byte layer
(`Scheme3Bytes`) and its bridges to the typed game (`Scheme3BytesGame`) are proved; the remaining
limits are the ML-KEM primitives, the hashes as random oracles, and full wire conformance, which
is not claimed. SchemeId 3 → ML-KEM-1024
is the active target (ERC-8441 as updated in ethereum/ERCs `c5fab622`,
2026-12-22); this note does not claim wire conformance.

## Connected (proved)

* **Combiner preimage.** `Erc8441.hybridCombine_preimage_injective` (`HybridCombineInj`): the
  concatenation `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek` determines all seven fields when
  the first six have fixed lengths. This supports the tuple-oracle model (`combinerSpec`, six
  inputs plus constant `ds`), but does not itself identify that model with the byte implementation.
* **Leg 1 over secp256k1.** `Erc8441.secp256k1KEM` (`Secp256k1KEM`) is the DH KEM over Mathlib's
  `WeierstrassCurve.Affine.Point` for `y² = x³ + 7`. Key generation and encapsulation sample
  nonzero scalars. `secp256k1KEM_publicKey_ne_zero` proves the honest viewing public key is
  nonidentity; identity ciphertexts are representable but rejected. These results take
  `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` as explicit hypotheses; `Secp256k1Sec2`
  proves all three (`Secp256k1.p_prime`, `Secp256k1.n_prime`, `secp256k1_pointOrderDividesN`).
* **Combiner as an instance of the abstract `combine`.** `concreteCombine` applies deterministic
  SHA3-256 to a fixed-width packed preimage. Its passive anonymity specialization holds for any
  packers; it does not rely on injectivity or treat SHA3-256 as a random oracle.

## Byte layer: codecs, checks and the scanner (`Scheme3Bytes`)

* **Meta-address (§2.2).** `Erc8441/Scheme3Bytes.lean:289 decodeMetaAddress` takes exactly 1634 bytes, decodes both
  33-byte points with `decompressPoint` and reads the last 1568 bytes as `t̂ ‖ ρ`.
  `Erc8441/Scheme3Bytes.lean:367 decodeMetaAddress_eq_some_iff`: under `Nat.Prime p` it accepts exactly the encodings
  (`Erc8441/Scheme3Bytes.lean:283 encodeMetaAddress`) of meta-addresses with two affine points and a size-correct key;
  `Erc8441/Scheme3Bytes.lean:334 encodeMetaAddress_of_decode` (re-encoding gives the input) and
  `Erc8441/Scheme3Bytes.lean:339 decodeMetaAddress_size` need no hypothesis.
* **Key check (FIPS 203 §7.2).** `Erc8441/Scheme3Bytes.lean:381 ekCheck` is VCVio's FFI-free `encapsulationKeyCheck`
  at ML-KEM-1024; `Erc8441/Scheme3Bytes.lean:384 ekCheck_keygenInternal`: honest keys pass. The check is
  defined and replayed (V3-19). Only the §2.8 method `generateStealthAddress` applies it:
  `decodeMetaAddress` accepts a size-correct key that fails it, and so does the byte sender of
  bridge (c), whereas the reference sender rejects such a key (`_encaps_internal` raises). This
  does not affect bridge (c), whose keys are honest.
* **Seed envelope (§2.1).** `Erc8441/Scheme3Bytes.lean:440 seedSplit` rejects lengths other than 128, then a
  `spending_seed` equal to `viewing_ec_seed`, `d` or `z`, then secrets outside `[1, n − 1]`, in
  the reference implementation's order; `Erc8441/Scheme3Bytes.lean:458 seedSplit_eq_ok`.
* **Offset base (§1).** `Erc8441/Scheme3Bytes.lean:393 offsetOfBase` is the range check on a supplied base;
  `Erc8441/Scheme3Bytes.lean:398 offsetScalar_eq_offsetOfBase` ties it to `offsetScalar` without changing it.
* **Announcement (§2.3).** `Erc8441/Scheme3Bytes.lean:496 encodeAnnouncement` / `Erc8441/Scheme3Bytes.lean:501 decodeAnnouncement`: schemeId 3,
  the 1601-byte `ephemeralPubKey = epk ‖ ct`, the view tag `metadata[0]`, the 20-byte address;
  round trip `Erc8441/Scheme3Bytes.lean:524 decodeAnnouncement_encodeAnnouncement`.
* **Scanner (§2.5, §2.7).** `Erc8441/Scheme3Bytes.lean:613 scanBytes` dispatches on the announcement's schemeId before
  parsing (`Erc8441/Scheme3Bytes.lean:631 scanBytes_of_schemeId_ne`; the KEM is never inferred from a length), then
  runs the entry checks (`Erc8441/Scheme3Bytes.lean:656 scanBytes_eq_skipEntry_iff`), ECDH, ML-KEM decapsulation (a
  parameter), the combiner, the view tag, the range-checked offset and the address. The
  `ScanOutcome` is distinct per stage, not per cause: a wrong length and an invalid `epk` are
  both `skipEntry`, an identity stealth point and an address mismatch both `skipAddress`. Only
  `metadata[0]` is read (`Erc8441/Scheme3Bytes.lean:674 scanBytes_metadata_congr`).
  Points are computed on coordinates (`addC`, `mulC`), so fixture rows can evaluate them; the
  identity has `ss_ec` of 32 zero bytes. `scanBytes` accepts `viewingSk = 0` and then hashes
  those 32 zero bytes as `ss_ec`, where the reference scanner raises an error; `seedSplit` never
  returns a zero viewing secret.

## Byte-to-game bridges (`Scheme3BytesGame`)

* **(a) Scanner.** `Erc8441/Scheme3BytesGame.lean:300 scanBytes_encodeAnnouncement_eq_matched_iff`: with ML-KEM
  `Decaps_internal`, the byte scanner on the wire encoding of a typed announcement (one-byte view
  tag, size-correct ciphertext), for a recipient whose registered `viewing_pk_ec` and `ek` are
  those of its tracking key, reports `matched` exactly when the typed scheme-3 scan of
  `erc8441Hybrid1024` finds a secret `k` with the announced view tag and address, the ERC's offset
  of `k` is valid, and the stealth point is not the identity. The last two are the ERC's skips that
  the model's total `offsetTotal` and `ethAddress` lack. `Erc8441/Scheme3BytesGame.lean:124 scan_erc8441_eq` and
  `Erc8441/Scheme3BytesGame.lean:137 true_mem_support_scan_erc8441_iff` compute the typed scan. The bridge is stated
  for `encodeAnnouncement ann` only, not for arbitrary wire bytes, and its hypotheses `hview` and
  `hek` (the registered keys are those of the tracking key) have no witness from honest key
  generation: the model's `viewingPublicOfSecret` and `encapsulationPublicOfSecret` are
  parameters.
* **(b) Combiner.** `Erc8441/Scheme3BytesGame.lean:227 scanSecret_eq_concreteCombine`: the bytes the scanner hashes are the
  `concreteCombine secp256k1Packers1024 erc8441Ds` preimage of the decoded values. Decoded keys
  and ciphertexts are size-correct (`Erc8441/Scheme3Bytes.lean:313 decodeMetaAddress_sound`,
  `Erc8441/Scheme3BytesGame.lean:251 decodeAnnouncement_sound`), so on decoded inputs the preimage determines all six
  combiner inputs (`Erc8441/Scheme3BytesGame.lean:272 decoded_combineInput_injective`).
* **(c) Passive game.** `Erc8441/Scheme3BytesGame.lean:394 unlinkAdvantage_onBytes_eq`: the unlinkability game in which keys
  are published as 1634-byte meta-addresses, the sender decodes the registered bytes and the
  adversary sees only bytes has the typed advantage of the named adversary
  `Erc8441/Scheme3BytesGame.lean:388 byteAdvTyped`, when honest meta-addresses decode back
  (`Erc8441/Scheme3BytesGame.lean:413 decodeMetaAddress_keygen_erc8441`). `Erc8441/Scheme3BytesGame.lean:439 erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le`
  carries the capstone `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` to the byte game with the
  same residual terms, adding a spending-key generator that avoids the identity;
  `Erc8441/Scheme3BytesGame.lean:504 erc8441_scheme3_mlkem1024_byte_hypotheses_inhabited` is its inhabitance witness.
  The byte scheme `StealthScheme.onBytes` scans with the typed model scan on the decoded
  announcement, not with `scanBytes`; the unlinkability game does not run the scanner.
* **(d) Combiner random oracle on bytes.** `Erc8441/Scheme3BytesGame.lean:598 erc8441CombinerEncoding` instantiates VCVio's
  `RandomOracleEncoding`: SHA3-256 as one random oracle on byte strings encodes the typed
  combiner oracle `KEM.combinerSpec`. A raw byte string that is a combiner preimage is read as
  the size-correct typed query it encodes: every preimage has one
  (`Erc8441/Scheme3BytesGame.lean:562 exists_mem_erc8441CombinerDomain_preimage_eq`, because the packers pad and
  truncate to 1568 bytes and every 1568-byte block splits as 1536 + 32 and as 1408 + 160), under
  `Nat.Prime p` exactly one (`Erc8441/Scheme3BytesGame.lean:584 erc8441CombinerPreimage_injOn`), and no other is ever
  returned (`Erc8441/Scheme3BytesGame.lean:619 erc8441CombinerEncoding_route_mem`).
  `Erc8441/Scheme3BytesGame.lean:731 erc8441_combiner_bytesRO_evalDistEq_typedRO`: a computation whose typed combiner
  queries all have a size-correct key and ciphertext
  (`Erc8441/Scheme3BytesGame.lean:650 Erc8441CombinerQueryInDomain`, a condition on the queries it issues) has the same
  output distribution in the byte-level random oracle model as with the typed oracle. Its raw
  byte queries are unrestricted, so it may hash a combiner preimage itself; the witness
  `Erc8441/Scheme3BytesGame.lean:754 erc8441_combiner_bytesRO_hypotheses_inhabited` is such a computation.
  `Erc8441/Scheme3BytesGame.lean:704 erc8441_combiner_bytesRO_le_typedRO` is the event bound from VCVio, whose clash term
  vanishes because the typed world caches size-correct queries only
  (`Erc8441/Scheme3BytesGame.lean:658 erc8441CombinerEncoding_typedCache_mem`) and the packers are injective on them
  (`Erc8441/Scheme3BytesGame.lean:639 not_clash_erc8441CombinerEncoding`); both runs are total, so the bound for every
  event is an equality. Not covered: a computation that makes a typed query with a key or
  ciphertext of another size, which shares its preimage with a size-correct query.

## Fixture replay (`Erc8441WireVectors`)

The byte functions run on the pinned `data/1024/section-{1,2}.json` rows: V1-03/04/05, V3-01,
V3-02, V3-02a, V3-10, the secp256k1 keys of V3-09, V3-03 and the entry checks of V3-15 and V3-18
(with the for-every-recipient rows `v315_skip_at_entry` and `v318_skip_at_entry` built on them)
by `decide +kernel` (axiom-guarded; the long inputs are written as numerals, `natBA`); V3-11,
V3-12, V3-19 (`ekCheck` is `false` on the ek of ACVP tcId 156 and `true` on tcId 158), the 1024
combiner bindings V3-05, V3-06a, V3-06b, V3-07 and the scanner rows V3-14 and V3-17
(decapsulation replaced by the fixture's `ss_pq`; that the scanner derives the fixture's
`expect.ss` is not replayed) by `native_decide`, because hashing or splitting the 1601- and
1634-byte fields exceeds the kernel's memory. V3-08a's "same view tag" is `Erc8441/Erc8441WireVectors.lean:368 v308a_metadata_same_outcome`
for every recipient. ML-KEM key generation, encapsulation and decapsulation (V3-06, V3-09's `ek`,
V3-20, V3-08a's outcome) stay excluded. `lean/scripts/check_fixture_sync.py` checks in CI that
every hex literal of at least 16 digits in the replay files equals a string value of the pinned
JSON fixtures.

## Packing: active fixed-width 1024 witness

`combinerPackers1024_injOn_witness` proves restricted injectivity for the active ML-KEM-1024
packers: `t̂ ‖ ρ` is 1536 + 32 bytes and `u ‖ v` is 1408 + 160 bytes, each packed into a
1568-byte vector. `keygenFromSeed_mlkem1024_mem` and `encrypt_mlkem1024_mem` show honest K-PKE
outputs belong to those size-correct domains. The legacy `combinerPackers_injOn_witness` remains
the 768-width witness.

Decoded inputs lie in these domains (bridge (b) above). Bridge (d) requires the typed combiner
queries of a computation to lie in them and puts no condition on its raw byte queries. Full wire
conformance is not claimed.

## Point codec, address and concrete packers

`Secp256k1Codec` defines the SEC1 compressed encoding (`compressPoint`, identity ↦ 33 zero bytes)
and its decoder (`decompressPoint`). Under `Nat.Prime p`, `compressPoint_injective` holds on all
points, and `decompressPoint_eq_some_iff` states that the decoder accepts exactly the canonical
encodings of affine points; the square root uses a kernel-evaluable `powMod`. `ethAddress` is
`keccak256(x ‖ y)[12..32]` (identity ↦ 20 zero bytes). `Secp256k1ScalarMul` proves coordinate
addition and double-and-add equal to Mathlib's `+` and `•` (`toXY_add`, `toXY_nsmul`).

`Scheme3Secp256k1Concrete` builds `secp256k1Packers1024` (compressed points, the 1024 ML-KEM
packers, `ss_ec` as `xCoordBytes`) with `secp256k1Packers1024_injOn` on the size-correct ML-KEM
domains, and `erc8441_scheme3_mlkem1024_unlinkAdvantage_le`, the retry capstone with every byte
function fixed to the ERC's. Its residual terms are unchanged; its hypotheses are jointly
satisfiable given the SEC 2 facts (`erc8441_scheme3_mlkem1024_hypotheses_inhabited`), which
`Secp256k1Sec2` proves; `Erc8441Sec2Closed` restates both theorems with them discharged.

`Secp256k1CodecVectors` replays the section-2 fixtures V3-04, V3-13 and V3-16, and the
point-validation parts of V3-03, V3-12 and V3-18 (the 33-byte points run through
`decompressPoint`), including `erc8441StealthAddress` and `xCoordBytes` on V3-16 and V3-04. The
meta-address outcomes of V3-03 and V3-12 and the scanner outcome of V3-18 are replayed in
`Erc8441WireVectors` (above). All rows of `Secp256k1CodecVectors` are `decide +kernel` and
axiom-guarded.

## Conditional passive active-1024 unlinkability

`Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le` instantiates
the typed scheme-3 model with secp256k1 ECDH and the active ML-KEM-1024 KEM.
Its combiner packer `pk` has the protocol's 1568-byte key and ciphertext widths,
but is an arbitrary supplied packer. The theorem neither requires `InjOn` nor proves unrestricted
combiner-domain membership; `erc8441_scheme3_mlkem1024_unlinkAdvantage_le` fixes `pk` to the
compressed-point packers.
It also retains the SEC 2 facts (primality of `p` and `n`, and order-divides-`n`) as explicit
hypotheses, with the ECDH map `f`, viewing/encapsulation public-key reconstruction functions, and
spending-key generator supplied as parameters. The result is passive and conditional on the two
explicit `primitiveIdealization` and `keyIdealization` bounds for the named ML-KEM reduction
adversary. It reduces only the ciphertext-anonymity term: the secp256k1 leg enters solely through
`secp256k1KEM_freeRider`, and no secp256k1 hardness assumption or property of `concreteCombine`,
`f`, `pk` or `ds` is used (the same inequality holds for any `combine`). Both `sharedSecretHiding`
terms (each the IND-CPA advantage of the full hybrid, `sharedSecretHiding_eq_indCpaAdvantage`) and
`auxKeyIndependence` remain unreduced at `adv`. It is not a byte-to-game equivalence, full
wire-conformance result, or ANO-CCA theorem.
`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_inhabited`
(`Erc8441/HybridCombineLink.lean:452`) shows that its idealization hypotheses are jointly satisfiable at
the `secp256k1KEM` instance with `spendingPubOfScalar`, given the SEC 2 facts, by taking
each residual's maximum over the two branches. It does not show that the residuals are small.

`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` (`Erc8441/HybridCombineLink.lean:558`)
is a conditional corollary, not a closed result. For the secp256k1 address `addrOf (P + h(k)·G)`
and honest spending keys (`hspend`), it replaces `auxKeyIndependence` with the two
`blindingAdvantage` terms of `AddressBlinding`. Four summands stay unreduced: both
`sharedSecretHiding` terms and both `blindingAdvantage` terms. No term depends on secp256k1 or
ECDH hardness, because the ECDH ciphertext `r·G` is independent of the recipient; ciphertext
anonymity rests on ML-KEM alone. `viewTag`, `h`, `addrOf`, `f`, `ds` and `pk` are arbitrary
parameters, not the ERC's SHA-256 view-tag and offset derivations or keccak address;
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` (above) fixes them to the ERC's.
`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_inhabited`
(`Erc8441/HybridCombineLink.lean:645`) shows the hypotheses are jointly satisfiable with
`spendingPubOfScalar` as the spending-key generator, given the SEC 2 facts.

## Completeness and detection

`scheme3_completeWithin` bounds missed detections by the KEM's decapsulation failure `δ`.
The parallel composition adds its component error bounds; the ML-KEM-1024 failure bound is an
explicit hypothesis, with no concrete value established. `scheme3_falsePositiveRate_le` retains
named SPR and SSMT advantages and an auxiliary-collision probability. It neither gives a small
concrete rate nor bounds detection for adversarial announcements. Its key-including SPR term is
not the ciphertext-only CPA term.

## Separate active obligations

Bridge (d) identifies the byte-level and the typed combiner random oracles for computations
whose typed queries are size-correct: equal output distributions, inside the random oracle
model. The live-oracle
concrete-to-ROM bridge remains unproved; the passive `primitiveIdealization` term does not
supply it. See `fo-anonymity-lift.md` for the boundary of the existing SPR-CCA decomposition.
The passive capstone transfers to the byte game (bridge (c)); it keeps the capstone's residual
terms and its model of ML-KEM, and says nothing about active attacks or a deployed implementation.
