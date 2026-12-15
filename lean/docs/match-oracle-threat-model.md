# The residual active threat: a match / no-match oracle

**Status: design note, no Lean.** Nothing here is proved. It records which oracle an adversary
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
  one that matches the threat.
* Upstream already has the matching machinery for the FO transform:
  `OW_PCVA_PcoExperiment` and the OW-PCVA bounds in
  `VCVio/CryptoFoundations/FujisakiOkamoto/` (the plaintext-checking oracle of HHK17, Figure 3), and
  VCVio #785 steps 0 and 1 are about exactly that. A leg-2 ANO-PCA bound is the natural thing for
  that work to supply. ML-KEM work happens upstream, not here.

## Conjecture: the hybrid PCA reduction is simpler than the CCA one

In the CCA reduction (`cca-hybrid-statement.md`) the simulator `B_A` cannot answer a hybrid
decapsulation on `(c₁', c₂*)`: it does not know leg 2's key for `c₂*`. That forced a fresh-answer
simulation and two extra terms, the unintended-key game `UKG` (a **new assumption**) and the
pre-challenge ciphertext-guessing term.

With a match oracle and the combiner as a random oracle, `B_A` could instead answer a hybrid
`PCO(β, (c₁, c₂), k)` by scanning its own lazy combiner table for an entry whose output is `k`,
and checking that entry's `k₂` against leg 2's `PCO(β, c₂, k₂)`. An adversary that never queried
the combiner at the right point can only hit `k` by guessing it (probability about `1/|K|` per
query). If this goes through, the hybrid PCA bound would be leg-2 ANO-PCA plus a guessing term,
with no `UKG`. **This is a conjecture** to check when the milestone is started, not a result.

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
