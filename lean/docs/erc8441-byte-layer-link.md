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
  injective on size-correct values (`CombinerPackers.InjOn`). Distinct tuples therefore have
  distinct preimages. The hybrid collapse holds for
  every `combine`, so `secp256k1_concrete_hybrid768_anonAdvantage_le_anoCca` is that theorem
  specialised to `concreteCombine`; it does not use the injectivity or model SHA3-256.

**The packers are injective on size-correct ML-KEM values.** `CombinerPackers.InjOn` requires
injectivity everywhere for the point and ECDH packers, and on `mlkem768WellFormedEk` /
`mlkem768WellFormedCt` for the ML-KEM key and ciphertext packers. The concrete ML-KEM-768 packers
`mlkem768EkPacker` and `mlkem768CtPacker` are injective on those sets
(`HybridCombineLink.lean:149 mlkem768EkPacker_injOn`, `HybridCombineLink.lean:162
mlkem768CtPacker_injOn`). `combinerPackers_injOn_witness` (`HybridCombineLink.lean:180`) shows the
hypothesis is satisfiable there. The concrete ciphertext type is infinite
(`infinite_mlkem768Ciphertext`), so no injection into a fixed-width vector exists on all values;
the restriction to size-correct values is what makes the packers injective. Not proved: that honest
keys and ciphertexts are size-correct, and the compressed-point encoding. (`combineInput_injective`
takes the `InjOn` hypothesis at `HybridCombineLink.lean:94`.)

**Game-level step.** `sampledCombinerGame_eq_lazy` identifies, for every adaptive game over the
six-tuple combiner interface, a uniformly sampled complete function with VCVio's lazy random
oracle. `ByteTupleROGame.adaptive_evalDist` couples the answers and restricted caches for every
adaptive game routed through an injective byte encoder. `combiner_adaptive_evalDist` applies this
to well-formed six-tuples with `CombinerPackers.InjOn`; `mlkem768_adaptive_evalDist` supplies the
concrete size-correct ML-KEM-768 packers and protocol domain separator. These are equalities
between *ideal* lazy random-oracle games, not claims about deterministic SHA3-256.
`HybridRO` supplies the fixed-function handler and its simulation/correctness lemmas.

## Assumed (explicit hypotheses, not axioms)

* `Nat.Prime Secp256k1.p`: needed for Mathlib's point group. Not proved (256-bit prime).
* `PointOrderDividesN`: every point is killed by `n`, i.e. the group has order `n`. Not proved
  (it needs point counting for secp256k1).
* The *concrete deterministic* SHA3-256 function is not shown to have random-oracle output
  distributions. `SHA3ROGameLink` models SHA3 as an independently sampled function instead;
  this is an idealization, not a theorem about the deployed hash.
* ML-KEM-768 ANO-CCA (the right-hand side of the headline bound).

## Not connected

* **The packers themselves.** There is no compressed-point encoding (33 B, `0x02`/`0x03` ‖ x,
  with its decoding and rejection rules) on this branch; the point and ECDH packers are parameters.
  The ML-KEM key and ciphertext packers are concrete (`mlkem768EkPacker`, `mlkem768CtPacker`) and
  injective on size-correct values; that honestly generated values are size-correct is not proved.
* **Unrestricted byte-to-tuple substitution.** The proved adaptive game equality requires
  injectivity on the queried input domain; the ML-KEM instance restricts queries to size-correct
  keys and ciphertexts. It does not justify arbitrary malformed inputs or identify concrete
  SHA3-256 with the sampled oracle.
* **Point validation is by type only.** A `Point` is the identity or an on-curve point. Decoding
  bytes to a `Point` is not modelled, and the identity is a legal ciphertext in this model.
* **The offset, view tag, address derivation and announcement layout** are executable
  definitions with length facts only; none is related to `Scheme3`'s `aux`, `viewTag` or address.
* **`Fact`-style hypotheses are not discharged anywhere**, so `secp256k1KEM`'s theorems are
  conditional on the two SEC 2 facts above.
