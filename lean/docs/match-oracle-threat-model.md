# The residual active threat: a match / no-match oracle

**Status: design note.** The match-oracle game and its bridge to ANO-CCA are Lean, in
`PqStealth/MatchOracle.lean`; nothing else here is proved. It records which oracle an adversary
can plausibly get against ERC-8441 scheme 3, why the full CCA games are stronger than that, and
what the smaller game to formalise later would be. The modelling choices are the project's; the
statements about the ERC's text are the maintainers' reading, not a quotation (the ERC draft is
not in this repository).

## What the proofs already consume

The unlinkability theorem (`KEM.unlinkAdvantage_le_of_anoCca`) and the hybrid reduction
(`hybrid768_anonAdvantage_le_anoCca`) state their anonymity term through the ANO-CCA game, but for an
adversary that never queries the decapsulation oracle. That game is **equal** to the CPA game
(`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`, `simulateQ_toANO_CCA`). The adversary sees
announcements only. So the shipped chain needs ANO-CPA of the hybrid, which is reduced to leg 2
(`anonAdvantage_parallel_le_of_freeRider₁`) and then to MLWE (`SPRTwoHop`, `HybridMLKEM`).

## Who gets which signal

| Party | Signal | Model |
| --- | --- | --- |
| Outsider watching the announcer | announcements `(epk, ct, view tag, address)` | CPA; covered |
| Delegated scanning service | the viewing key itself | fully trusted for privacy; CCA is moot against it |
| Wallet that auto-sweeps, or an indexer / RPC API that reports "this announcement is mine" | one bit per adversarially crafted announcement | **the residual case** |
| Out-of-band private information retrieval | none | a design choice, not an ERC requirement |

A full decapsulation oracle returns keys. Nothing in the ERC's flow hands that to an outsider, so the
CCA games (`ANO_CCA`, `IND_CCA`) are stronger than the threat and out of scope for the headline.

## The match oracle

For a recipient `β` with secret key `sk_β`, a crafted announcement `(c, k)` (the adversary supplies
the ciphertext and a guess `k` of the shared secret, from which the view tag or address is derived)
is answered with

```
PCO(β, c, k) := [ decaps(sk_β, c) = some k ]
```

This is a **plaintext-checking oracle**, weaker than decapsulation: it reveals one bit per query and
never a key. The game ANO-PCA is the ANO-CCA game with the decapsulation oracle replaced by `PCO`
(the challenge ciphertext is masked, as in upstream's `ANO_CCA_Game`).

* `ANO-PCA ≤ ANO-CCA`: a CCA adversary answers each `PCO` query by one decapsulation query and a
  comparison, so every PCA adversary embeds in the CCA game. PCA is the smaller target, and the
  one that matches the threat. **Proved** in `PqStealth/MatchOracle.lean`:
  `ANO_PCA_Advantage_eq_ANO_CCA` (equality with the embedded adversary's ANO-CCA advantage).
* Upstream already has the matching machinery for the FO transform:
  `OW_PCVA_PcoExperiment` and the OW-PCVA bounds in
  `VCVio/CryptoFoundations/FujisakiOkamoto/` (the plaintext-checking oracle of HHK17, Figure 3), and
  VCVio #785 steps 0 and 1 are about exactly that. A leg-2 ANO-PCA bound is the natural thing for
  that work to supply. ML-KEM work happens upstream, not here.

## Which signal the game models

The deployed match bit checks `(view tag, address)`, both computable from the shared secret `k` and the
public spending key, so a full-match signal is simulated by `PCO(β, c, k)` and `ANO_PCA` covers it. A
**view-tag-only prefilter** answers `[H(k)[0] = t]` and `PCO` cannot simulate that: it is covered by
the embedding into the CCA game, not by `ANO_PCA` as defined.

## The hybrid PCA reduction: the simplification mostly does not materialise

*Conjecture, checked on paper (2026-12-15) and largely refuted.* The hope was that with a match oracle
and the combiner as a random oracle, `B_A` could answer a hybrid `PCO(β, (c₁, c₂), k)` by scanning its
own combiner table for entries with output `k` and checking each entry's `k₂` against leg 2's
`PCO(β, c₂, k₂)`, which would remove `UKG`.

* **It works for `c₂ ≠ c₂*`.** `B_A` verifies every candidate `k₂` through leg 2's match oracle. An
  adversary that never queried the combiner at the right point can hit `k` only by guessing it
  (about `1/|K|` per query).
* **It does not work for `c₂ = c₂*`.** The hybrid game masks only the *pair* `(c₁*, c₂*)`, so a query
  `PCO(β, (c₁', c₂*), k)` with `c₁' ≠ c₁*` is legal, but leg 2's game masks `c₂*` on its own oracle, so
  `B_A` can never verify a candidate `k₂` for it. For `β` the encapsulating slot the true value is
  `RO(pt(k₂*))`; for the other slot it is `RO(pt(k_o))`. An adversary that guesses `k₂'`, queries the
  combiner at `pt(k₂')`, and then asks `PCO` on the output learns whether `k₂' = k_o`: a guessing
  oracle for the unintended key, exactly the `UKG` list-of-guesses ability.
* **`UKG` remains** (still a new assumption). The other two CCA terms look different under PCA, **to be
  verified with the row-by-row table** (pre or post, `β = b` or `¬b`, `c₂ = c₂*` or not; real game vs
  `B_A`) before they are relied on:
  * the pre-challenge ciphertext-guessing term `qDpre·γ` should disappear: it came from the
    decapsulation oracle handing back the challenge key `K*`, and an `ANO_PCA_Adversary` never sees
    `K*`; `B_A` can answer pre-challenge queries exactly with leg 2's unmasked match oracle and cache
    each verified `(β, c₂, k₂)` for the post-phase;
  * the `k₂*`-hit term is an "output `k₂*` given `c₂*`" event, so leg-2 OW-PCA, not IND-CCA, should
    pay for it.
  PCA also buys the weaker adversary (one bit per query, no keys) and a smaller leg-2 assumption
  (ANO-PCA instead of ANO-CCA).
* **Design consequence.** If a wallet or indexer refused any match query whose leg-2 ciphertext equals
  an announced ciphertext's, the `c₂*`-sharing queries would disappear and `UKG` with them. That is a
  deployment choice, not something the proofs can assume.

## Modelling choices to carry into that milestone

These come from the review of the CCA statement and apply unchanged:

* leg 2 is a `ProbComp` KEM (`h₂ := []ₒ`), which matches `mlkem768KEM`; a stateful `h₂` oracle
  makes the statement false;
* leg-2 decapsulation is a deterministic function;
* a leg-2 correctness term `δ₂` (ML-KEM is not perfectly correct);
* a `Pr[hybrid keys collide]` term, since the two recipients' public keys could coincide;
* the combiner is a random oracle on the six-field tuple, faithful because the byte encoding is
  injective (`cca-hybrid-statement.md`, "Combiner domain");
* the adversary is named and the bound is `Adv ≤ Adv (reduction adv)`, never `∀ adv, Adv adv ≤ ε`.

## Out of scope

Side channels (timing of a sweep or a scan), the privacy of the delegated service, network-layer
anonymity and PIR are not modelled by any game here.
