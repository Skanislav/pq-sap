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

The [reviewer handoff](lean/docs/review-handoff.md) summarizes the scope and
links each result to its Lean entry point.

| Order | PR | Base | What it adds | Still assumed or open |
|---|---|---|---|---|
| 1 | [#63](https://github.com/Skanislav/pq-sap/pull/63) | `main` | Generic passive hybrid anonymity, match-oracle embedding, DH leg, and a conditional ML-KEM-768 instance. | The concrete passive bound retains two idealization terms. The active simulator equivalence is not a hybrid ANO-CCA bound. |
| 2 | [#60](https://github.com/Skanislav/pq-sap/pull/60) | #63 | Conditional scheme-3 model for ML-KEM-768, exact Lean V3-08 wire check, and Python reference vectors. | No full transfer from the deployed wire format to scheme-3 unlinkability. |
| 3 | [#69](https://github.com/Skanislav/pq-sap/pull/69) | #60 | DH free-rider witness, nonzero viewing and ephemeral scalar sampling, and combiner preimage injectivity. | Primality of `p` and `n`, and annihilation by `n`, are explicit hypotheses. |
| 4 | [#70](https://github.com/Skanislav/pq-sap/pull/70) | #69 | Byte combiner, restricted packer injectivity, and conditional completeness, detection, and SPR bounds. | Byte-to-game correspondence and the concrete detection and active-security bounds remain open. |

## Not proved

- **Passive versus active anonymity.** The unlinkability adversary gets no
  decapsulation oracle. Its anonymity term needs only ciphertext-only ANO-CPA.
  The ANO-CCA expression in Lean is exactly the same advantage for the named
  adversary that never queries decapsulation
  (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`).
  This does not establish the ERC's stronger ML-KEM-768 ANO-CCA assumption or
  hybrid ANO-CCA. `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` is an active
  decomposition, not a bound on the remaining SPR-CCA terms. The
  [match-oracle model](lean/docs/match-oracle-threat-model.md) likewise gives an
  embedding, not an active security bound.
- **ML-KEM-1024.** The ERC scheme modeled here uses ML-KEM-768. The pinned VCVio
  code supplies the 1024 parameters and generic machinery, not a 1024 KEM security
  bound imported into this stack. [#76](https://github.com/Skanislav/pq-sap/pull/76)
  is a separate reference-profile PR, not the published ERC scheme.
- **Packing.** `CombinerPackers.InjOn` expresses injectivity on size-correct ML-KEM key and
  ciphertext values, and everywhere for point and ECDH packers. Concrete ML-KEM-768 packers are
  injective on their restricted domains; `combinerPackers_injOn_witness` witnesses that domain is
  inhabited. This does not establish injectivity on unrestricted query values or that honest
  outputs lie in the restricted domains. The point packers remain parameters; compressed-point
  encoding and decoding are not proved.
- **Completeness.** `scheme3_completeWithin` bounds missed detections by the hybrid decapsulation
  failure `δ`; component composition gives `δ = δ₁ + δ₂`, and the ECDH leg's `δ₁ = 0`. The
  ML-KEM-768 `δ₂ = 2⁻¹⁶⁴·⁸` value from FIPS 203 Table 1 is an explicit hypothesis, not discharged
  here.
- **Detection.** `scheme3_falsePositiveRate_le` bounds false positives by named SPR-CCA,
  SSMT-CCA smoothness, and auxiliary-collision terms. These are formal conditional bounds, not
  vacuous ones. No concrete bound for these terms is established for the ML-KEM-768 hybrid; in
  particular the existing ciphertext-only three-MLWE SPR decomposition does not cover the
  key-including term.
- **Existing SPR results.** The SPR decomposition and anonymity reductions remain conditional on
  their named primitive/encoding assumptions. For the ML-KEM-768 result, those are CPA-context,
  ciphertext-only terms. They do not prove an active concrete-to-ROM bridge or bound the
  detection theorem's key-including SPR-CCA term.
- **Byte-to-game correspondence.** The byte combiner is a deterministic SHA3-256 function. The
  proof that the preimage determines inputs on the restricted witness domain does not establish
  injectivity for all queries or a byte-to-tuple oracle game equivalence. No end-to-end
  wire-to-game transfer or live concrete-to-ROM bridge is proved.
- **secp256k1.** `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` remain explicit
  hypotheses. Key generation and encapsulation sample nonzero scalars, and decapsulation
  rejects identity ciphertexts. The proof does not implement compressed-point decoding.
- Timing and other side channels are not modeled.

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
