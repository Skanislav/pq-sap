# PQ stealth addresses: ERC-8441 proofs

**Active candidate profile: Scheme 3 / ML-KEM-1024 reference profile (PR #25).**
This candidate follows the human-authored reference profile at PR #25; it is
not the currently published ERC-8441 draft, which specifies ML-KEM-768. It is
a private candidate, not a completed or deployed standard implementation.

Scheme 3 uses a hybrid ML-KEM + secp256k1 stealth-address scheme with the
deployed [ERC-5564](https://eips.ethereum.org/EIPS/eip-5564) announcer.
Announcements and registrations are public. Privacy claims assume no feedback
to a public observer and do not cover disclosure by a delegated scanner.
Spending remains secp256k1.

Repository: <https://github.com/Skanislav/pq-sap>

This repository began as a different design, a scheme-2 ML-KEM-only proposal
with a commitment meta-address. That work, and its decision log, have been
removed from the tree and remain in git history (see `c8aa14f`).

## What is here

| Path | What |
| --- | --- |
| [`lean/`](lean/) | Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development: conditional KEM/hybrid claims and the active 1024 reference-profile model |
| [`docs/`](docs/) | Hybrid-KEM and pairwise-mode research notes |
| [`lean/docs/`](lean/docs/) | Design notes for the proofs and the VCVio pin |

## Conditional claims and evidence

The Lean statements are conditional mathematical results, not unconditional
security claims. The active 1024 analysis retains named assumptions and
residuals (including shared-secret IND-CPA and SPR terms); conformance vectors
and tests check executable behavior, not those assumptions or a security proof.
Earlier ML-KEM-768 statements and vector evidence are historical and are not
reused as evidence for this 1024 profile.

The byte-layer real/ideal result is scoped to supported fixed-width queries and
transports both verdict and hit flag. Its bound retains the minimum of the two
averaged component hit bounds. This is an ideal-oracle result: it proves neither
that deployed SHA3-256 is a random oracle nor security against quantum
adversaries.

## In review

Open pull requests, stacked bottom to top. Each targets the branch below it, so review in this order.
The stack stays open for external review; it is not merged into `main`.

| Order | PR | Base | What it adds | Still assumed or open |
|---|---|---|---|---|
| 1 | [#63](https://github.com/Skanislav/pq-sap/pull/63) | `main` | The KEM-generic security layer and the parallel-hybrid anonymity theorem, down to MLWE for the concrete ML-KEM-768 hybrid. Includes the match-oracle game (`MatchOracle`), the textbook DH leg (`EcdhKEM`) and the threat-model notes. Folds in the former #65 (random-oracle combiner hybrid) and #66 (CCA design record). | CCA anonymity of the hybrid (parked, not needed for unlinkability); ML-KEM IND-CCA and ANO-CCA. |
| 2 | [#60](https://github.com/Skanislav/pq-sap/pull/60) | #63 | Historical ML-KEM-768 scheme-3 model and vector replay. | Not evidence for the active 1024 reference profile. |
| 3 | [#69](https://github.com/Skanislav/pq-sap/pull/69) | #60 | The DH leg as a concrete first leg: generic, and over Mathlib's secp256k1 points. Combiner preimage injectivity. The PCA table check (docs). | `Nat.Prime p` and the point order are explicit hypotheses. |
| 4 | [#70](https://github.com/Skanislav/pq-sap/pull/70) | #69 | Byte combiner and game-link work. | See the active candidate's explicitly supported packing and conditional real/ideal scope below. |
| 5 | [#72](https://github.com/Skanislav/pq-sap/pull/72) | #70 | Historical stack context; prior SPR-CCA/detection work is not part of this candidate's active source set. | Its historical assumptions do not establish the 1024 profile. |

## Scope and remaining gaps

The concrete secp256k1-to-byte experiment transport remains unproved. In
particular, zero scalar/identity handling and x-only point encoding collisions
(including the distinction between $P$ and $-P$) are not resolved by the
abstract byte theorem. Consequently the latter must not be presented as a
concrete scanner security theorem.

## Historical and operational limits

- The separate CCA status note is historical context only; it is not extended by
  this profile work and does not establish active-profile CCA anonymity.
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
