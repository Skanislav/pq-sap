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

This is not a full byte-to-game bridge: arbitrary query-domain membership, a concrete point codec,
byte-to-game equivalence, and full wire conformance are not proved.

## Conditional passive active-1024 unlinkability

`Erc8441.secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le` instantiates
the typed scheme-3 model with secp256k1 ECDH and the active ML-KEM-1024 KEM.
Its combiner packer `pk` has the protocol's 1568-byte key and ciphertext widths,
but is an arbitrary supplied packer. The theorem neither requires `InjOn` nor identifies `pk`
with a concrete secp256k1 point codec or proves unrestricted combiner-domain membership.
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
