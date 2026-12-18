# PQ stealth addresses: ERC-8441 proofs

Formal security work for **ERC-8441 schemeId 3**: a hybrid ML-KEM-768 +
secp256k1 stealth-address scheme that runs on the deployed
[ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) announcer.

Repository: <https://github.com/Skanislav/pq-sap>

This repository began as a different design, a scheme-2 ML-KEM-only proposal
with a commitment meta-address. That work, and its decision log, have been
removed from the tree and remain in git history (see `c8aa14f`).

## What is here

| Path | What |
| --- | --- |
| [`lean/`](lean/) | Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development: KEM anonymity games and the reduction of ML-KEM-768 anonymity to MLWE |
| [`docs/`](docs/) | Hybrid-KEM and pairwise-mode research notes |
| [`lean/docs/`](lean/docs/) | Design notes for the proofs and the VCVio pin |

## What is proved on `main`

Every statement is checked by `lake build`; `lean/PqStealth/Axioms.lean` freezes
the axioms of the headline theorems, so a `sorry` or a new axiom fails the build.

- **KEM anonymity (CPA).** Games and advantages for ciphertext anonymity, and the
  unlinkability reduction (`Games`, `KEMAnonymity`).
- **ML-KEM-768 down to MLWE.** Shared-secret hiding is VCVio's KEM IND-CPA
  advantage (`SharedSecretHiding`). `AnonymityFromSPR`, `MLKEM` and `SPRTwoHop`
  structure the anonymity reduction with seeded-MLWE terms and named primitive
  and encoding assumptions. These are conditional statements.

## In review

Open pull requests, stacked in this order, add the rest of the ERC-8441 work:

- #63: the KEM-generic security layer and the parallel-hybrid anonymity
  theorem, down to MLWE for the concrete ML-KEM-768 hybrid.
- (#65, the random-oracle-combiner hybrid, and #66, the CCA design record, are folded into #63.)
- #60: the ERC-8441 scheme-3 model and constants, and a Python implementation
  that replays the ERC's published vectors.

## Not proved

- **Active attacks.** The unlinkability game has no decapsulation oracle, so
  its anonymity term is the CPA advantage; it is stated through the ANO-CCA game
  only because the two are equal for an adversary that never queries the oracle
  (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`). A CCA anonymity bound for
  the **hybrid** and ML-KEM **IND-CCA** are not proved. Against a match / no-match
  (plaintext-checking) oracle only the embedding into ANO-CCA is proved
  (`ANO_PCA_Advantage_eq_ANO_CCA`); the residual threat model is
  [`lean/docs/match-oracle-threat-model.md`](lean/docs/match-oracle-threat-model.md).
  advantages of named reductions (`mlkem768_ANO_CCA_Advantage_le_SPR_CCA`; Xagawa,
  ePrint 2021/1323, Theorem 2.5). The repo's ANO-CCA adversary never receives the
  challenge key, so this is Xagawa's wANON-CCA, which that proof covers a fortiori.
  SPR is reduced to MLWE for the CPA context only; the CCA-context bound is open
  (its paper form for the SXY shape FIPS 203 instantiates, up to deriving `K` and `r`
  from one hash of `m ‖ H(ek)`, is Xagawa's Theorem 4.1, in the quantum ROM). A bound
  quantified over all adversaries is vacuous for a computational assumption, even with
  a query budget, so these need a named reduction.
- **Detection soundness** is bounded only through named terms.
  `scheme3_falsePositiveRate_le` gives an SPR advantage, a smoothness (SSMT-CCA)
  advantage and an aux-collision probability. The two reductions make no decapsulation
  query, so these are CPA-context advantages (Xagawa's GOAL-CPA, Def. 2.9). The SPR term
  includes the key, so `sprAdv_le_three_mlwe_compressed`, which is ciphertext-only, does
  not cover it. None is bounded for the ML-KEM-768 hybrid.
- **Completeness.** `scheme3_completeWithin` bounds missed detections by the hybrid KEM's
  decapsulation failure `δ`. For the ECDH/ML-KEM hybrid, `δ = δ₁ + δ₂`
  (`scheme3HybridKEMOfComponents_deltaCorrect`). The ECDH leg has `δ₁ = 0`
  (`KEM.ecdhKEM_correctOnSupport` with `KEM.deltaCorrect_zero_of_correctOnSupport`).
  ML-KEM-768's `δ₂` (`2⁻¹⁶⁴·⁸`, FIPS 203 Table 1) is a hypothesis.
- **Byte layer.** The combiner packers are injective on size-correct ML-KEM values
  (`combinerPackers_injOn_witness`); that honest keys and ciphertexts are
  size-correct, the compressed-point encoding, and the step from a random oracle on
  bytes to one on tuples are not proved. SHA3-256 is modelled as a random oracle.
  No theorem links the byte layer to `Scheme3`.
- **secp256k1.** `Nat.Prime p` and the point order are explicit hypotheses.
- Timing and other side channels. No game here models them.

## Build and check

```sh
cd lean
lake exe cache get      # Mathlib oleans only; VCVio compiles from source
lake build              # a cold build takes hours
python3 scripts/check_citations.py
```

CI runs `lake build` and rejects any `sorry` or warning under `lean/PqStealth/`.
Never run `lake update` casually: the pin is reviewed, see
[`lean/docs/vcvio-pin.md`](lean/docs/vcvio-pin.md).

Contributor and agent conventions are in [`AGENTS.md`](AGENTS.md).
