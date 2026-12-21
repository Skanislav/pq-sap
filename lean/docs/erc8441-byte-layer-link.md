# What links the byte layer to the abstract scheme

Plain status of the gap between `Erc8441Concrete` (bytes) and `Scheme3` / the hybrid theorems
(abstract types). Nothing here is a new claim; it records what is and is not connected.

## Connected (proved)

* **Combiner preimage.** `Erc8441.hybridCombine_preimage_injective` (`HybridCombineInj`): the
  concatenation `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek` determines all seven fields when
  the first six have fixed lengths. This is what the tuple-oracle model (`combinerSpec`, six
  inputs plus the constant `ds`) needs to be faithful.
* **Leg 1 over secp256k1.** `Erc8441.secp256k1KEM` (`Secp256k1KEM`) is the DH KEM over Mathlib's
  `WeierstrassCurve.Affine.Point` for `y² = x³ + 7`. Key generation and encapsulation sample
  scalars uniformly from the nonzero scalars (`nonzeroScalar`), so generated viewing public keys
  and ciphertexts are nonidentity on support (`secp256k1KEM_publicKey_ne_zero` proves the former).
  Decapsulation rejects the identity ciphertext. The SEC 2 generator is on the curve and
  nonsingular (kernel `decide`). Free-rider and correctness specialise, and
  `secp256k1_hybrid768_anonAdvantage_le_anoCca` restates the hybrid collapse with this leg.
  The correctness theorem's statement and decapsulation behavior are unchanged.

## Assumed (explicit hypotheses, not axioms)

* `Nat.Prime Secp256k1.p`: needed for Mathlib's point group. Not proved (256-bit prime).
* `PointOrderDividesN`: every point is killed by `n`. This is an annihilation
  hypothesis, not a proved group-cardinality statement.
* `Nat.Prime Secp256k1.n`: the scalar field is a field, so nonzero scalars times the generator are
  nonzero; the nonzero-scalar sampler is well defined. Not proved.
* The deterministic SHA3-256 function is not modeled as a random oracle here.
  The passive hybrid theorem quantifies over an abstract `combine`.
* The headline bound uses the ciphertext-only ML-KEM-768 ANO-CPA advantage,
  written as ANO-CCA for the named reduction that never queries decapsulation.

## Not connected

* **No theorem says `hybridCombine` on bytes is an instance of the abstract `combine`.** That
  needs byte encodings of curve points and ML-KEM keys and ciphertexts, with their decoding
  and rejection rules. Mathlib points carry no 33-byte compressed encoding here.
* **Point validation is by type only.** A `Point` is the identity or an on-curve point. Decoding
  bytes to a `Point` is not modelled; while identity points are representable, decapsulation
  rejects the identity ciphertext.
* **The offset, view tag, address derivation and announcement layout** are executable
  definitions with length facts only; none is related to `Scheme3`'s `aux`, `viewTag` or address.
* **`Fact`-style hypotheses are not discharged anywhere**, so `secp256k1KEM`'s theorems are
  conditional on the three SEC 2 facts above.
