# ERC-8441 proof handoff

**Review the passive announcement model first.** Lean proves a conditional bound on what an observer can learn from an announcement. It is not an end-to-end proof of the ERC implementation, and it does not cover an observer who can ask a scanner to process chosen ciphertexts and see the result.

## What the proof says

- **Ciphertext anonymity:** In a parallel hybrid, the ECDH ciphertext is independent of the recipient in the model. The anonymity loss then comes from the ML-KEM leg, against a specific adversary constructed by the proof. This does not imply a confidentiality guarantee for an arbitrary combiner.
- **Announcement unlinkability:** The bound still contains two shared-secret hiding terms and an auxiliary-data independence term (for the tag and address). The scheme-3 theorem fills the ciphertext-anonymity slot; it does not show all four terms are small for the deployed scheme. For the address, `AddressBlinding` reduces the auxiliary-data term, under honest spending keys (the hypothesis `hspend`), to the adversary-dependent `blindingAdvantage`, which equals the advantage of the one-sample reduction `blindReduction` in telling `(view tag, blinding scalar)` from `(view tag, uniform scalar)`. That computational term is not bounded, and with a fixed hash, no random oracle and a near-uniform view tag it is not a small statistical distance.
- **CPA vs CCA:** The announcement observer has no decapsulation oracle. The anonymity slot therefore needs only **ciphertext-only ANO-CPA**. The quantity labeled ANO-CCA in Lean is equal to that CPA quantity for the specific adversary that never queries decapsulation. The earlier EIP-8441 draft named ML-KEM-768 ANO-CCA; the current ERC assumes ML-KEM-1024 ANO-CCA, and this repository does not prove it. Active scanner behavior, hybrid ANO-CCA, and timing are outside the passive claim.
- **Active target and compatibility:** This checkout targets the schemeId-3 ML-KEM-1024 profile (ethereum/ERCs `c5fab622`, 2026-12-22). The earlier draft specified ML-KEM-768, and a same-ID suite change cannot identify historical 768 announcements: the active parser must not fall back by payload length. Historical 768 replay is separate; old announcements require the old profile implementation.
- **Proof boundary:** The pinned VCVio code supplies 1024 parameters and generic algorithms. The 1024 SPR/MLWE and parallel-hybrid capstones remain conditional on named residuals; they do not prove a KEM IND-CPA-to-MLWE bridge or concrete 1024 security/failure bound. Existing 768-only results do not transfer by parameter migration.

## Where to look in Lean

| Question | Entry point |
| --- | --- |
| Why can the CPA result be written as a CCA advantage? | `KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO` (`KEMProfile.lean:86`) |
| What does the scheme-3 unlinkability theorem cover? | `legacy768_scheme3_unlinkAdvantage_le_of_hybrid` (`ANOAssumption.lean:157`) is a conditional legacy 768 result, not the active 1024 target. There is no active 1024 closed unlinkability theorem. |
| What does the standalone ML-KEM result bound? | `mlkem768_unlinkAdvantage_le_three_mlwe_compressed` (`ClosedUnlinkability.lean:38`): passive, conditional, non-hybrid legacy 768. Shared-secret, auxiliary-data, and primitive-idealization terms remain explicit. |
| Where are the conditional hybrid ciphertext bounds? | [`HybridMLKEM.lean`](../../PqStealth/HybridMLKEM.lean), `anonAdvantage_parallel_mlkem768_le_mlwe` for legacy 768 and `anonAdvantage_parallel_mlkem1024_le_mlwe` for the active schemeId-3 target; both retain explicit idealization residuals. |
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

[#76](https://github.com/Skanislav/pq-sap/pull/76) remains separate: an ML-KEM-1024 reference-profile PR based on #60. This checkout now targets that profile, which ERC-8441 adopted in ethereum/ERCs `c5fab622`; it is not evidence of wire conformance.
