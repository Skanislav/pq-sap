# What links the byte layer to the abstract scheme

Plain status of the gap between `Erc8441Concrete` (bytes) and `Scheme3` / the hybrid theorems
(abstract types). Nothing here is a new claim; it records what is and is not connected.

## Connected (proved)

* **Combiner preimage.** `Erc8441.hybridCombine_preimage_injective` (`HybridCombineInj`): the
  concatenation `ds ‖ ssEc ‖ ssPq ‖ epk ‖ ct ‖ viewingPkEc ‖ ek` determines all seven fields when
  the first six have fixed lengths. This is what the tuple-oracle model (`combinerSpec`, six
  inputs plus the constant `ds`) needs to be faithful.
* **Leg 1 over secp256k1.** `Erc8441.secp256k1KEM` (`Secp256k1KEM`) is `ecdhKEM` over Mathlib's
  `WeierstrassCurve.Affine.Point` for `y² = x³ + 7`. The SEC 2 generator is on the curve and
  nonsingular (kernel `decide`). Free-rider and correctness specialise, and
  `secp256k1_hybrid768_anonAdvantage_le_anoCca` restates the hybrid collapse with this leg.

* **Combiner as an instance of the abstract `combine`.** `HybridCombineLink`:
  `concreteCombine` is `hybridCombine` after fixed-width packers (33 B points, 1184 B key, 1088 B
  ciphertext, 32 B ECDH x-coordinate) and has the type of the abstract `combine`;
  `concreteCombine_eq` says it is SHA3-256 of the byte preimage `combineInput`;
  `combineInput_injective` says that preimage determines the six inputs when the packers are
  injective. Distinct tuples therefore have distinct preimages. The hybrid collapse holds for
  every `combine`, so `secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca` is that theorem
  specialised to `concreteCombine`; it does not use the injectivity or model SHA3-256.

**Caveat: `CombinerPackers.Injective` is unsatisfiable at the ML-KEM types.** The concrete
ML-KEM-768 ciphertext (and encapsulation key) are `ByteArray`-backed and infinite
(`infinite_mlkem768Ciphertext`), so no function into a fixed-width vector is injective, and
`combineInput_injective` is vacuous there. It is meaningful for the point and ECDH-secret packers.
The honest statement is injectivity on size-correct values, which is not proved yet.

**Game-level step.** That a random oracle on bytes may stand in for one on tuples is needed only
by the parked CCA-hybrid argument. `HybridRO` holds simulation and correctness lemmas
(`parallelROWith_eq_parallel`, `parallelROWith_perfectlyCorrect`), none of which uses a
random-oracle argument.

## Assumed (explicit hypotheses, not axioms)

* `Nat.Prime Secp256k1.p`: needed for Mathlib's point group. Not proved (256-bit prime).
* `PointOrderDividesN`: every point is killed by `n`, i.e. the group has order `n`. Not proved
  (it needs point counting for secp256k1).
* SHA3-256 as a random oracle for the combiner. Not modelled: `hybridCombine` is a function on
  bytes, and the hybrid theorems quantify over an abstract `combine`.
* ML-KEM-768 ANO-CCA (the right-hand side of the headline bound).

## Not connected

* **The packers themselves.** `CombinerPackers` is a parameter. There is no compressed-point
  encoding (33 B, `0x02`/`0x03` ‖ x, with its decoding and rejection rules) and no concrete
  ML-KEM key or ciphertext packer here; their injectivity is a hypothesis of
  `combineInput_injective`.
* **The game-level step.** That a random oracle on bytes may be replaced by one on tuples is
  argued from `combineInput_injective`, not proved as a game equivalence.
* **Point validation is by type only.** A `Point` is the identity or an on-curve point. Decoding
  bytes to a `Point` is not modelled, and the identity is a legal ciphertext in this model.
* **The offset, view tag, address derivation and announcement layout** are executable
  definitions with length facts only; none is related to `Scheme3`'s `aux`, `viewTag` or address.
* **`Fact`-style hypotheses are not discharged anywhere**, so `secp256k1KEM`'s theorems are
  conditional on the two SEC 2 facts above.
