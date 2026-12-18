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

Open pull requests, stacked bottom to top. Each targets the branch below it, so review in this order.
The stack stays open for external review; it is not merged into `main`.

| Order | PR | Base | What it adds | Still assumed or open |
|---|---|---|---|---|
| 1 | [#63](https://github.com/Skanislav/pq-sap/pull/63) | `main` | The KEM-generic security layer and the parallel-hybrid anonymity theorem, down to MLWE for the concrete ML-KEM-768 hybrid. Includes the match-oracle game (`MatchOracle`), the textbook DH leg (`EcdhKEM`) and the threat-model notes. Folds in the former #65 (random-oracle combiner hybrid) and #66 (CCA design record). | CCA anonymity of the hybrid (parked, not needed for unlinkability); ML-KEM IND-CCA and ANO-CCA. |
| 2 | [#60](https://github.com/Skanislav/pq-sap/pull/60) | #63 | The ERC-8441 scheme-3 model and constants, and a Python implementation that replays the ERC's published vectors. | No theorem links the byte layer to `Scheme3`; the combiner is an assumption. |
| 3 | [#69](https://github.com/Skanislav/pq-sap/pull/69) | #60 | The DH leg as a concrete first leg: generic, and over Mathlib's secp256k1 points. Combiner preimage injectivity. The PCA table check (docs). | `Nat.Prime p` and the point order are explicit hypotheses. |
| 4 | [#70](https://github.com/Skanislav/pq-sap/pull/70) | #69 | The ERC-8441 byte combiner at the type of the abstract `combine`. | Packer injectivity is unsatisfiable at the infinite ML-KEM types; the game-level random-oracle step is unproved. |
| 5 | [#72](https://github.com/Skanislav/pq-sap/pull/72) | #70 | Packer injectivity on size-correct ML-KEM values, with a witness. SPR-CCA and the named reduction of Xagawa's Theorem 2.5 (ePrint 2021/1323). Scheme-3 detection soundness through SPR-CCA, smoothness and an aux-collision term. δ-completeness. Design notes aligned with the literature. | The CCA-context SPR-CCA bound for ML-KEM (Xagawa's Theorem 4.1 shape), the smoothness and collision terms, and ML-KEM's δ are named, not bounded. No theorem links the byte layer to `Scheme3`. |

## Not proved

- **Active (CCA) anonymity** of the hybrid, and ML-KEM IND-CCA and ANO-CCA. A
  bound quantified over all adversaries is vacuous for a computational
  assumption, even with a query budget, so these need a named reduction.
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
