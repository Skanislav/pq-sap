# PQ stealth addresses: ERC-8441 proofs

Formal security work for **ERC-8441 schemeId 3**: a hybrid ML-KEM-768 +
secp256k1 stealth-address scheme that runs on the deployed
[ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) announcer.

Repository: <https://github.com/Skanislav/pq-sap>

This repository began as a different design, a scheme-2 ML-KEM-only proposal
with a commitment meta-address. That work has been removed from the tree and
remains in git history. [`docs/DECISIONS.md`](docs/DECISIONS.md) is an
append-only log and still records it; its entries up to D-040 describe the
earlier design.

## What is here

| Path | What |
| --- | --- |
| [`lean/`](lean/) | Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development: KEM anonymity games and the reduction of ML-KEM-768 anonymity to MLWE |
| [`docs/`](docs/) | The decision log and the hybrid-KEM and pairwise-mode research notes |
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
- #65: the hybrid with the combiner as a random oracle.
- #66: the design record for CCA (active) anonymity of the hybrid.
- #60: the ERC-8441 scheme-3 model and constants, and a Python implementation
  that replays the ERC's published vectors.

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
