# What links the byte layer to the abstract scheme

Plain status of the gap between `Erc8441Concrete` (bytes) and `Scheme3` / the hybrid theorems
(abstract types). Nothing here is a new claim; it records what is and is not connected.

## Connected (proved)

* **Combiner preimage.** `Erc8441.hybridCombine_preimage_injective` (`HybridCombineInj`): the
  concatenation `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek` determines all seven fields when
  the first six have fixed lengths. This is what the tuple-oracle model (`combinerSpec`, six
  inputs plus the constant `ds`) needs to be faithful.
* **Leg 1 over secp256k1.** `Erc8441.secp256k1KEM` (`Secp256k1KEM`) is the DH KEM over Mathlib's
  `WeierstrassCurve.Affine.Point` for `y² = x³ + 7`. Encapsulation samples the ephemeral scalar
  uniformly from the nonzero scalars (`nonzeroScalar`), so the ciphertext is never the identity;
  decapsulation rejects the identity ciphertext. The SEC 2 generator is on the curve and
  nonsingular (kernel `decide`). Free-rider and correctness specialise, and
  `secp256k1_hybrid768_anonAdvantage_le_anoCca` restates the hybrid collapse with this leg.

## Assumed (explicit hypotheses, not axioms)

* `Nat.Prime Secp256k1.p`: needed for Mathlib's point group. Not proved (256-bit prime).
* `PointOrderDividesN`: every point is killed by `n`, i.e. the group has order `n`. Not proved
  (it needs point counting for secp256k1).
* `Nat.Prime Secp256k1.n`: the scalar field is a field, so a nonzero scalar times the generator is
  nonzero, and the nonzero-scalar sampler is well defined. Not proved.
* SHA3-256 as a random oracle for the combiner. Not modelled: `hybridCombine` is a function on
  bytes, and the hybrid theorems quantify over an abstract `combine`.
* ML-KEM-768 ANO-CCA (the right-hand side of the headline bound).

## Not connected

* **No theorem says `hybridCombine` on bytes is an instance of the abstract `combine`.** That
  needs byte encodings of curve points and ML-KEM keys and ciphertexts, with their decoding
  and rejection rules. Mathlib points carry no 33-byte compressed encoding here.
* **Point validation is by type only.** A `Point` is the identity or an on-curve point. Decoding
  bytes to a `Point` is not modelled, and the identity is a legal ciphertext in this model.
* **The offset, view tag, address derivation and announcement layout** are executable
  definitions with length facts only; none is related to `Scheme3`'s `aux`, `viewTag` or address.
* **`Fact`-style hypotheses are not discharged anywhere**, so `secp256k1KEM`'s theorems are
  conditional on the three SEC 2 facts above.
