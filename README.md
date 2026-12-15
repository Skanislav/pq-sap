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
  the **hybrid**, ML-KEM **IND-CCA**, and a match / no-match (plaintext-checking)
  oracle are not proved; the last is the residual threat model in
  [`lean/docs/match-oracle-threat-model.md`](lean/docs/match-oracle-threat-model.md).
  For an oracle-querying adversary `SPRTwoHop` only bounds ML-KEM ANO-CCA by two SPR terms
  (wiring with no extra hypotheses); those terms are reduced to MLWE for the CPA context only,
  and their CCA refinement is open. A bound quantified over all adversaries is
  vacuous for a computational assumption, even with a query budget, so these need
  a named reduction.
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
