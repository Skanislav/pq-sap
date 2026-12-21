# ERC-8441 proof handoff

**Review the passive announcement model first.** Lean proves a conditional bound on what an observer can learn from an announcement. It is not an end-to-end proof of the ERC implementation, and it does not cover an observer who can ask a scanner to process chosen ciphertexts and see the result.

## What the proof says

- **Ciphertext anonymity:** In a parallel hybrid, the ECDH ciphertext is independent of the recipient in the model. The anonymity loss then comes from the ML-KEM leg, against a specific adversary constructed by the proof. This does not imply a confidentiality guarantee for an arbitrary combiner.
- **Announcement unlinkability:** The bound still contains two shared-secret hiding terms and an auxiliary-data independence term (for the tag and address). The scheme-3 theorem fills the ciphertext-anonymity slot; it does not show all four terms are small for the deployed scheme.
- **CPA vs CCA:** The announcement observer has no decapsulation oracle. The anonymity slot therefore needs only **ciphertext-only ANO-CPA**. The quantity labeled ANO-CCA in Lean is equal to that CPA quantity for the specific adversary that never queries decapsulation. The ERC names a stronger ML-KEM-768 ANO-CCA assumption; the passive theorem neither needs that stronger guarantee nor proves it. Active scanner behavior, hybrid ANO-CCA, and timing are outside the passive claim.
- **Parameter sets:** This stack instantiates **ML-KEM-768**, not ML-KEM-1024. The VCVio pins supply the [1024 parameter record](https://github.com/Verified-zkEVM/VCVio/blob/17fee88aeef82af4e59466f95ee485aa662d384d/LatticeCrypto/MLKEM/Params.lean#L124-L129), generic algorithms, and security-game interfaces. The newer pin also has a [generic ideal K-PKE IND-CPA reduction](https://github.com/Verified-zkEVM/VCVio/blob/17fee88aeef82af4e59466f95ee485aa662d384d/LatticeCrypto/MLKEM/SecurityINDCPA.lean#L377); that is not an ML-KEM-1024 KEM-level ANO-CPA, ANO-CCA, or IND-CCA theorem. No such 1024 bound is imported here. Treat any proposed 1024 KEM guarantee as an explicit assumption until the exact upstream declaration, parameter instantiation, hypotheses, and game match are identified.

## Where to look in Lean

| Question | Entry point |
| --- | --- |
| Why can the CPA result be written as a CCA advantage? | `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` (`KEMProfile.lean:86`) |
| What does the scheme-3 unlinkability bound still depend on? | `scheme3_unlinkAdvantage_le_of_hybrid768` (`ANOAssumption.lean:160`) |
| What does the standalone ML-KEM result bound? | `mlkem768_unlinkAdvantage_le_three_mlwe_compressed` (`ClosedUnlinkability.lean:33`): passive, conditional, non-hybrid. The shared-secret, auxiliary-data, and primitive-idealization terms are still explicit. |
| Where is the conditional hybrid ciphertext bound? | [`HybridMLKEM.lean`](../../PqStealth/HybridMLKEM.lean), `anonAdvantage_parallel_mlkem768_le_mlwe`; the two idealization residuals are still present. |
| What is the active draft’s status? | [`cca-hybrid-statement.md`](../active-security/cca-hybrid-statement.md): the Stage 1 decapsulation-handler identity has a standalone proof script; the main inequality is unfinished and outside the compiled proof set. [`MatchOracle.lean`](../../PqStealth/MatchOracle.lean) embeds a masked match-oracle game but does not bound it. |
| What does the axiom audit establish? | [`Axioms.lean`](../../PqStealth/Axioms.lean) checks dependency lists for selected theorems. It does not show theorem hypotheses hold for a real deployment. |

## Reviewed PRs

| PR | Concrete contribution | Remaining boundary |
| --- | --- | --- |
| [#63](https://github.com/Skanislav/pq-sap/pull/63) | Generic passive hybrid theorems and VCVio game bridge. | The unlinkability interface retains separate hiding, auxiliary-data-independence, and ciphertext-anonymity terms. It is not a generic confidentiality hedge; concrete ML-KEM-768 bounds retain primitive/key idealization residuals. |
| [#60](https://github.com/Skanislav/pq-sap/pull/60) | Conditional scheme-3 model for ML-KEM-768, byte/constant layer, and reference-vector evidence. Lean V3-08 compares exact expected bytes against wire-encoder output; Python covers the published vectors and positive controls. | Not a byte-to-game or full ERC-conformance proof. Model omissions include seed-inequality checks and sender retries; scanner totality is not foreign-ciphertext rejection. Standalone bounds and SPR interface keep their stated premises. |
| [#69](https://github.com/Skanislav/pq-sap/pull/69) | DH free-rider witness, fixed-width preimage injectivity, and nonzero viewing/ephemeral scalar sampling; honest viewing public keys are proved nonidentity, with identity ciphertexts rejected. | Curve arithmetic facts (`Nat.Prime p`, `Nat.Prime n`, annihilation by `n`) remain hypotheses, not a group-cardinality proof. Tag-oracle comparison is only for the same challenge mask; proved embedding is for exact-key queries. |
| [#70](https://github.com/Skanislav/pq-sap/pull/70) | Size-restricted ML-KEM packers; conditional completeness, false-positive detection, and weak ANO-to-SPR results. | No full wire-to-game connection, concrete-to-ROM bridge, or small active-security bound. FIPS failure value and active detection assumptions remain explicit; the ciphertext-only decomposition does not cover the detection theorem's key-including SPR term. |
| [#75](https://github.com/Skanislav/pq-sap/pull/75) | Provisional active-anonymity draft with a standalone identity for the real decapsulation handler. | Outside CI. The main inequality, coefficients and joint instantiation remain unproved; the toy examples do not witness H5. |

[#76](https://github.com/Skanislav/pq-sap/pull/76) remains separate: an ML-KEM-1024 reference-profile PR based on #60, not a successor to #75 and not the ERC's ML-KEM-768 profile. It was not part of this review.
The published ERC scheme uses ML-KEM-768.
