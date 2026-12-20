# What links the byte layer to the abstract scheme

**Profile context:** the active candidate is Scheme 3 / ML-KEM-1024 reference
profile (PR #25), not the currently published ERC-8441 draft (ML-KEM-768).
Statements below are conditional. Historical ML-KEM-768 results are not reused
as evidence for this profile.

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
* **Compressed point validation.** `decodeCompressedCoords` checks length, prefix, canonical
  x-coordinate and the existence of a nonsingular point with the requested parity. Its soundness
  theorem relates the returned coordinates to the input bytes; `Secp256k1Codec` proves
  compression/decompression returns the original nonidentity point. Root selection uses
  classical choice, so this decoder is not an executable scanner.
* **Typed byte combiner.** `secpMlkem1024Combine_bytes` identifies the bytes of a `SharedSecret`
  produced by the typed secp256k1/ML-KEM hybrid combiner with `hybridCombine` in protocol field
  order. This abstract typed connection does not establish concrete secp-to-byte experiment
  transport; zero scalar/identity handling and x-only `P`/`-P` encoding collisions remain
  unresolved. ML-KEM key and ciphertext encoders remain explicit parameters, not proved FIPS serializers.
* **Idealized random-oracle results.** `Scheme3ROSecurity.guardedExperiment_real_ideal_le_min`
  bounds the abstract one-shot real/ideal distance for a partial address function: failure
  aborts before the adversary runs, while success retains the verdict and direct-query hit flag.
  Given a query bound, it uses the minimum of the two averaged component hit bounds via the
  guard adapter. `Scheme3ROByteJoin.guardedByteAnnouncement_real_ideal_le_1024` transports
  the guarded one-shot result to the supported-query 1024 byte game, preserving the verdict,
  hit flag and component bounds. `SHA3ROGameLink` relates
  sampled-function and lazy-oracle games, and `ByteTupleROGame` relates supported fixed-width
  byte-preimage and tuple-oracle games. These results do not establish an equivalence with
  deployed SHA3-256 or a quantum-adversary claim.

## Assumed (explicit hypotheses, not axioms)

* `Nat.Prime Secp256k1.p`: needed for Mathlib's point group. Not proved (256-bit prime).
* `PointOrderDividesN`: every point is killed by `n`, i.e. the group has order `n`. Not proved
  (it needs point counting for secp256k1).
* `Nat.Prime Secp256k1.n`: the scalar field is a field, so a nonzero scalar times the generator is
  nonzero, and the nonzero-scalar sampler is well defined. Not proved.
* SHA3-256 as a random oracle for the combiner. `hybridCombine` is deterministic; the idealized
  oracle games do not establish an equivalence with deployed SHA3-256.
* The named conditional assumptions and residuals of the relevant theorem; historical
  ML-KEM-768 ANO-CCA is not evidence for the active ML-KEM-1024 profile.

## Not connected

* **Sender retry is not established.** Guard failure aborts the abstract one-shot experiment;
  it does not model or prove a sender's retry behavior.

* **The ML-KEM byte encodings are not linked to FIPS 203.** The typed combiner takes the
  ciphertext and encapsulation-key serializers as parameters. It does not validate malformed
  ML-KEM input bytes or prove that a sender/scanner uses these serializers.
* **Concrete secp-to-byte transport is not proved.** The compressed-point decoder chooses a
  square root by classical choice, so it cannot replay a scanner's byte input with `native_decide`.
  Identity/zero-scalar handling and the x-only encoding's `P`/`-P` collision still block treating
  the abstract supported-byte theorem as a concrete scanner result.
* **The offset, view tag, address derivation and announcement layout** are executable
  definitions with length facts only; none is related to `Scheme3`'s `aux`, `viewTag` or address.
* **`Fact`-style hypotheses are not discharged anywhere**, so `secp256k1KEM`'s theorems are
  conditional on the three SEC 2 facts above.
