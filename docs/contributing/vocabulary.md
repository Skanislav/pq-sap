# Vocabulary

This page records the project terms and the wording to avoid. The entries are advice. The checker `lean/scripts/check_writing.py` reads the table under "Words to avoid" and reports those words as suggestions. The [writing guide](writing.md) explains how to use the suggestions.

## Adding a term

1. Find the term in the Lean source, in ERC-8441 or in the cited paper, and prefer the established term.
2. Record what it means in this repository and which declarations or documents use it.
3. Add the row when a contribution first needs the term, in the same commit.

## Project terms

| Term | Meaning here | Clarify when |
| --- | --- | --- |
| schemeId 3, active profile | ERC-8441 schemeId 3 with ML-KEM-1024, as in ethereum/ERCs `c5fab622` | A sentence could be read as ML-KEM-768 or as length-based dispatch |
| legacy | ML-KEM-768 results and vectors, kept as reference evidence and not the active binding. The word labels a scope, not a history. Legacy declarations and docstrings start with "Legacy ML-KEM-768" | A result mentions ML-KEM-768 without the label |
| conditional | A result that holds under named hypotheses, or leaves named terms unbounded | A statement is called secure, proved or closed without its hypotheses |
| closed | Every hypothesis of the named kind is discharged, as the `_sec2` corollaries discharge the SEC 2 facts. A bound is closed only when every term in it is bounded. Among the ML-KEM-1024 bounds only the random-oracle false-positive bound `erc8441_scheme3_rom_falsePositiveRate_le_sec2` is closed; no unlinkability or anonymity bound is | A sentence says "closed" without naming the kind of hypothesis |
| residual term, open term | A quantity that a bound leaves unbounded: the ML-KEM-1024 advantages, the idealization bounds `epsilonPrim` and `epsilonKeyIdeal`, `sharedSecretHiding`, `auxKeyIndependence`, `blindingAdvantage`, `pBad`, `γ` and `δ₂` | A bound is quoted without its open terms, or without saying whether each is believed small, unknown or argued to be large |
| capstone | The top theorem of a chain, instantiated at the ERC's choices | The theorem name is not given |
| named reduction | A definition that maps an adversary to an adversary against an assumption, such as `reductionB` or `blindReduction`. Statements use it and never an existential | A bound says "there is an adversary" |
| inhabitance witness | A theorem named `…_inhabited` or `…_hypotheses_inhabited` that supplies arguments satisfying a hypothesis bundle. It shows that the hypotheses can hold together, not that the bound is small: several witnesses here take `pBad = 1`, `γ = δ₂ = 1` or `δ = 1`, where the bound is trivial | A theorem takes a hypothesis bundle, or a witness is cited as evidence that a bound is useful |
| SEC 2 facts | The three facts about the secp256k1 constants: `hp : Nat.Prime p`, `hn : Nat.Prime n` and `hord`, the annihilation of the group by `n` | A result is called closed or conditional |
| typed model, byte layer | The Lean-typed games, such as `Scheme3`, and the ERC's `ByteArray` functions in `Scheme3Bytes` | A result is read as a statement about the wire format |
| wire conformance | Agreement of every byte-level behavior with the ERC. This repository does not establish it | A sentence suggests that a replay or byte-layer result implies it |
| replay row, fixture | A theorem that evaluates one pinned vector, named `vNNN_…`. Kernel-checked rows are covered by the axiom guard, and `native_decide` rows are not | A row is cited as evidence |
| not covered, out of scope | Two statuses of the spec map. A `not covered` row is a clause that a Lean statement could address and does not: a gap. An `out of scope` row is a passage that no Lean statement should address, with a `reason`: rationale, ecosystem policy, implementation or external assumption | A passage that Lean could state is called out of scope, or a passage outside the model is counted as a gap |
| axiom guard | A `#guard_msgs` block in `Axioms.lean`. It checks the axioms a theorem depends on and not whether a hypothesis is true | A guard is cited as a proof of non-vacuity |
| leg 1, leg 2 | The secp256k1 ECDH leg and the ML-KEM leg of the parallel hybrid | The leg is not clear from the context |
| free rider | `CiphertextFreeRider`: a leg whose ciphertext does not depend on the recipient | The predicate is used without its definition |
| ciphertext-only ANO, key-revealing ANO | The local games, where the challenge is the ciphertext alone, and VCVio's `KEMScheme.ANO_*` games, where the adversary also receives the key. `UpstreamANO` relates them | A statement says "ANO" alone |
| match oracle, scan stage, cost oracle | The oracles of the ANO-PCA, ANO-STAGE and ANO-COST games | The game is not named |
| SPR, SSMT, MLWE, UKG | SPR-CCA: Xagawa's game that compares the challenge ciphertext with one drawn from a simulator (`SPRCCA`). SSMT-CCA: the smoothness game of the same bounds. MLWE: module learning with errors. UKG: the unintended-key game. Expand each at its first use in a document | A reader may not know the abbreviation |
| `pBad`, `offsetBadRate`, fuel | The hypothesized bound on the rejection probability, the exact rate for a uniform digest, and the retry budget of the sender | The bound is quoted without saying which of the three it is |
| random-oracle model | `Scheme3ROM`: the combiner, the view-tag and offset hashes and the address hashes as one lazily sampled oracle. Say "standard model" for the concrete hashes | A bound does not say its model |

## Words to avoid

| Avoid | Use |
| --- | --- |
| "utilize", "leverage", "make use of" | use |
| "in order to" | to |
| "prior to", "subsequent to" | before, after |
| "in the event that" | if |
| "a number of", "various" | the number, or some |
| "respectively" | an explicit pairing |
| "robust", "seamless", "comprehensive", "powerful", "elegant", "crucial" | the measurement or the reason |
| "clearly", "obviously", "trivially", "basically" | the reason, or delete the word |
| "it is worth noting that", "it is important to" | delete the phrase |
| "provably secure", "fully proved" | the theorem, its model and its open terms (rule C9) |
| "now", "no longer", "previously", "formerly", "currently", "new", "used to" | in reference text, the fact about the present tree (rule C3) |

Rule W7 covers the Latin abbreviations, so the table does not list them. The checker skips "now" and "new" in the history row, because they have many correct uses. Search for them by hand in reference text that you change.
