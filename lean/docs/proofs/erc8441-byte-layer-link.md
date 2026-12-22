# What links the byte layer to the abstract scheme

Plain status of the gap between `Erc8441Concrete` (bytes) and `Scheme3` / the
abstract hybrid theorems. This records the proved links and remaining limits;
it does not claim an end-to-end byte-to-game correspondence. SchemeId 3 → ML-KEM-1024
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
  `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` as explicit hypotheses, not a proof of
  group cardinality.
* **Combiner as an instance of the abstract `combine`.** `concreteCombine` applies deterministic
  SHA3-256 to a fixed-width packed preimage. Its passive anonymity specialization holds for any
  packers; it does not rely on injectivity or treat SHA3-256 as a random oracle.

## Packing: active fixed-width 1024 witness

`combinerPackers1024_injOn_witness` proves restricted injectivity for the active ML-KEM-1024
packers: `t̂ ‖ ρ` is 1536 + 32 bytes and `u ‖ v` is 1408 + 160 bytes, each packed into a
1568-byte vector. `keygenFromSeed_mlkem1024_mem` and `encrypt_mlkem1024_mem` show honest K-PKE
outputs belong to those size-correct domains. The legacy `combinerPackers_injOn_witness` remains
the 768-width witness.

This is not a full byte-to-game bridge: arbitrary query-domain membership, byte-to-game
equivalence, and full wire conformance are not proved.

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
satisfiable given the SEC 2 facts (`erc8441_scheme3_mlkem1024_hypotheses_inhabited`), which stay
unproved.

`Secp256k1CodecVectors` replays the section-2 fixtures V3-04, V3-13 and V3-16, and the
point-validation parts of V3-03, V3-12 and V3-18 (the 33-byte points run through
`decompressPoint`), including `erc8441StealthAddress` and `xCoordBytes` on V3-16 and V3-04. The
meta-address outcomes of V3-03 and V3-12 and the scanner outcome of V3-18 stay excluded: the
meta-address decoder and the scanner are not implemented. Decode-only rows are `decide +kernel`;
hash and scalar-multiplication rows are `native_decide` and not axiom-guarded.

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
(`Erc8441/HybridCombineLink.lean:417`) shows that its idealization hypotheses are jointly satisfiable at
the `secp256k1KEM` instance with `spendingPubOfScalar`, given the SEC 2 facts, by taking
each residual's maximum over the two branches. It does not show that the residuals are small.

`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` (`Erc8441/HybridCombineLink.lean:523`)
is a conditional corollary, not a closed result. For the secp256k1 address `addrOf (P + h(k)·G)`
and honest spending keys (`hspend`), it replaces `auxKeyIndependence` with the two
`blindingAdvantage` terms of `AddressBlinding`. Four summands stay unreduced: both
`sharedSecretHiding` terms and both `blindingAdvantage` terms. No term depends on secp256k1 or
ECDH hardness, because the ECDH ciphertext `r·G` is independent of the recipient; ciphertext
anonymity rests on ML-KEM alone. `viewTag`, `h`, `addrOf`, `f`, `ds` and `pk` are arbitrary
parameters, not the ERC's SHA-256 view-tag and offset derivations or keccak address;
`erc8441_scheme3_mlkem1024_unlinkAdvantage_le` (above) fixes them to the ERC's.
`secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_inhabited`
(`Erc8441/HybridCombineLink.lean:610`) shows the hypotheses are jointly satisfiable with
`spendingPubOfScalar` as the spending-key generator, given the SEC 2 facts.

## Completeness and detection

`scheme3_completeWithin` bounds missed detections by the KEM's decapsulation failure `δ`.
The parallel composition adds its component error bounds; the ML-KEM-1024 failure bound is an
explicit hypothesis, with no concrete value established. `scheme3_falsePositiveRate_le` retains
named SPR and SSMT advantages and an auxiliary-collision probability. It neither gives a small
concrete rate nor bounds detection for adversarial announcements. Its key-including SPR term is
not the ciphertext-only CPA term.

## Separate active obligations

Restricted preimage injectivity is not a byte-to-tuple oracle game equivalence. The live-oracle
concrete-to-ROM bridge also remains unproved; the passive `primitiveIdealization` term does not
supply it. See `fo-anonymity-lift.md` for the boundary of the existing SPR-CCA decomposition.
The offset, view tag and address functions have executable definitions, but no end-to-end
transfer from the deployed wire format to scheme-3 unlinkability follows.
