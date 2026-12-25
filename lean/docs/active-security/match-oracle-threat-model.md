# The residual active threat: a match / no-match oracle

**Status: design note with a proved bound.** The match-oracle game and its bridge to ANO-CCA
are Lean, in `PqStealth/KEM/MatchOracle.lean`, and the hybrid's ANO-PCA advantage is bounded through
that bridge (`hybrid_ANO_PCA_Advantage_le`, `mlkem1024_hybrid_ANO_PCA_Advantage_le`; see "The
proved bound" below). The note records which oracle an adversary can plausibly get against
ERC-8441 scheme 3, why the full CCA games are stronger than that, and what a tighter PCA-specific
reduction would look like. The modelling choices are the project's; the statements about the
ERC's text are the maintainers' reading, not a quotation (the ERC draft is not in this
repository).

The 768-specific examples below refer to the earlier draft's legacy 768
profile; they do not model or establish security for this checkout's active
ML-KEM-1024 target.

## What the proofs already consume

The generic unlinkability theorem and the legacy 768 hybrid reduction
(`hybrid768_anonAdvantage_le_anoCca`) state their anonymity term through the
ANO-CCA game, but for an adversary that never queries the decapsulation oracle.
That game is **equal** to the CPA game
(`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`, `simulateQ_toANO_CCA`).
The historical 768 chain therefore needs ANO-CPA of the hybrid, which is
reduced to leg 2 (`anonAdvantage_parallel_le_of_freeRider₁`) and then to MLWE
(`SPRTwoHop`, `HybridMLKEM`); this is not an active 1024 security result.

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
(the challenge ciphertext is masked after the challenge and answered before it, as in upstream's `ANO_CCA_postChallengeImpl` (`VCVio/CryptoFoundations/KeyEncapMech/ANO.lean:122-126`)).

* `ANO-PCA ≤ ANO-CCA`: a CCA adversary answers each `PCO` query by one decapsulation query and a
  comparison, so every PCA adversary embeds in the CCA game. PCA is the smaller target, and the
  one that matches the threat. **Proved** in `PqStealth/KEM/MatchOracle.lean`:
  `ANO_PCA_Advantage_eq_ANO_CCA` (equality with the embedded adversary's ANO-CCA advantage).
* Upstream already has the matching machinery for the FO transform:
  `OW_PCVA_PcoExperiment` and the OW-PCVA bounds in
  `VCVio/CryptoFoundations/FujisakiOkamoto/` (the plaintext-checking oracle of HHK17, Figure 3), and
  VCVio #785 steps 0 and 1 are about exactly that. A leg-2 ANO-PCA bound is the natural thing for
  that work to supply. ML-KEM work happens upstream, not here.

## Which signal the game models

The deployed match bit checks `(view tag, address)`, both computable from the shared secret `k` and the
public spending key, so a full-match signal is simulated by `PCO(β, c, k)` and `ANO_PCA` covers it. A
**view-tag-only prefilter** instead answers `[H(k)[0] = t]`. For an oracle with
the same challenge mask as the ANO-CCA game, that tag comparison could be
computed from a decapsulation answer. This is an informal comparison, not the
proved embedding of exact-key queries and not a bound for a deployed tag oracle.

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
* **`UKG` remains** (still a new assumption).
* **The other two CCA terms, checked row by row (on paper, 2026-12-15; not machine-checked; revised
  after advisor review).** Notation: `PCO(β, (c₁, c₂), k)`, with `c ≠ c*` after the challenge;
  `k₂*` and `k_o` are the leg-2 keys that slots `b` and `¬b` decapsulate `c₂*` to; `pt(x)` is the
  combiner table entry for the query's prefix with leg-2 key `x`. `B_A` scans its own table for
  entries with value `k` and verifies each `x` through leg 2's match oracle; with no such entry it
  answers `false`. `ANO_PCA_Game` hands the adversary the challenge ciphertext only, never `K*`.

  | phase | query | real answer | `B_A` | covered by |
  |---|---|---|---|---|
  | pre | `c₂ ≠ c₂*` | `[pt(k₂) = k]` | scan, verify with unmasked leg-2 `PCO` | exact, except `1/|K|` per query (an unqueried entry is uniform) |
  | pre | `c₂ = c₂*` (a guess), `c₁ ≠ c₁*` | `[pt(k₂*) = k]` or `[pt(k_o) = k]` | same; leg 2's pre-challenge oracle is unmasked, so exact | `true` needs `A` to have queried the combiner at `k₂*` (or `k_o`), the bad event below, or a `1/|K|` guess |
  | pre | `c = c*` (a guess) | `[pt(c*, k₁*, k₂*) = k]` | same | as the row above (no `K*` exists before the challenge) |
  | post | `c = c*` | `false` (masked) | `false` | exact |
  | post | leg 1 rejects `c₁` | `false` | `false` (leg 1 runs first) | exact |
  | post | `c₂ ≠ c₂*` | `[pt(k₂) = k]` | scan, verify | `1/|K|` per query |
  | post | `c₂ = c₂*`, `c₁ ≠ c₁*`, `β = b` | `[pt(k₂*) = k]` | `false` (cannot verify) | bad event: `A` queried the combiner at `k₂*` (pre or post) |
  | post | `c₂ = c₂*`, `c₁ ≠ c₁*`, `β ≠ b` | `[pt(k_o) = k]` | `false` | bad event: `A` queried at `k_o` (`UKG`) |
  | post | direct combiner query at `(c*, k₁*, k₂*)` | `pt(c*, k₁*, k₂*)` | fresh | same bad event as slot `b` (and a guess of `k₁*`) |

  Findings:
  * **`qDpre·γ` should disappear.** The CCA term came from an inconsistency: a pre-challenge
    decapsulation returned `pt(k₂*)` with no combiner query, while `B_A` answered the same query
    `fresh` after the challenge. Under PCA, leg 2's pre-challenge oracle is unmasked, so `B_A`'s
    pre-challenge answers are exact, and a `true` answer on a `c₂*` query already requires the bad
    event. A pre-challenge hit adds nothing the bad event does not count. The earlier hypothesis
    holds on this point.
  * **The `k₂*` term is leg-2 OW-PCA, tight, with a plaintext-checking oracle that is not masked on
    the challenge.** Upstream's plaintext-checking oracle, the checking half of `OW_PCVA_queryImpl` (`VCVio/CryptoFoundations/FujisakiOkamoto/Defs.lean:318-329`; HHK17 Definition 2.1), answers every ciphertext including the challenge; its validity half refuses the challenge. The reduction receives `c₂*` up front, runs `A`, and tests
    each combiner query `x` made with prefix `c₂*` through `PCO(c₂*, x)`, outputting the one that
    passes: `qH` oracle calls, no loss in advantage. Caveat: this assumption is stated with an
    unmasked oracle, so it is not the same game as the masked leg-2 oracle inside `ANO_PCA`; a
    statement must say which one it assumes.
  * **`UKG` remains** for the `k_o` slot (the unintended key), as before.
  * **A match query with `c₂ = c₂*` reveals nothing the bad events do not already count.** It answers
    `[x = k₂]` only for an `x` that `A` has queried the combiner at.
  * **New small term:** `≤ q/|K|` over match queries, from entries `A` never queried.
  PCA still buys the weaker adversary (one bit per query, no keys) and a smaller leg-2 assumption
  (ANO-PCA plus OW-PCA instead of ANO-CCA plus IND-CCA).
* **Design consequence.** If a wallet or indexer refused any match query whose leg-2 ciphertext equals
  an announced ciphertext's, the `c₂*`-sharing queries would disappear and `UKG` with them. That is a
  deployment choice, not something the proofs can assume.

## The proved bound

The PCA-specific reduction above is not formalised. What is proved goes through the embedding:
`hybrid_ANO_PCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:76`) rewrites the ANO-PCA advantage as
the ANO-CCA advantage of `adv.toANO_CCA` (`ANO_PCA_Advantage_eq_ANO_CCA`, `KEM/MatchOracle.lean:157`),
embeds that ciphertext-only adversary upstream (`ANO_CCA_Advantage_eq_upstream`,
`KEM/UpstreamANO.lean:82`), and applies the hybrid CCA bound `hybrid_ANO_CCA_Advantage_le`
(`Hybrid/CCAHybridTableBound.lean:382`):

```
ofReal (ANO_PCA(hybrid, adv)) ≤ ANO_CCA(leg 2, B_A)
    + 2 · ( keyCollisionProb + qDpre · γ + δ₂
          + IND_CCA(leg 2, C_A) + (qPre + qPost) / |K₂| + UKG(leg 2, D_A, qPre + qPost) )
    where A = adv.toANO_CCA.toUpstream (hybridRO …)
```

The query-bound hypothesis is stated on `A`: each match query is one decapsulation query, so
`qDpre` counts `adv`'s pre-challenge match queries. The ERC-8441 schemeId-3 instance is
`mlkem1024_hybrid_ANO_PCA_Advantage_le` (`Erc8441/CCAHybridMLKEM1024.lean:274`). The bound keeps the CCA
terms (`qDpre · γ`, leg-2 ANO-CCA and IND-CCA); the paper analysis above says a direct PCA
reduction would drop `qDpre · γ` and use ANO-PCA plus OW-PCA instead, which remains unproved.

## Modelling choices carried into the proved bound

These came from the review of the CCA statement; the proved bound uses each of them:

* leg 2 is a `ProbComp` KEM, which matches `mlkem1024KEM`; a stateful leg-2 oracle makes the
  statement false;
* both decapsulations are deterministic functions (`DecapsFn`);
* a leg-2 correctness term `δ₂` (`CorrectnessError`; ML-KEM is not perfectly correct);
* a key-collision term `keyCollisionProb`, since the two recipients' public keys could coincide;
* the combiner is a random oracle on the six-field tuple; the byte combiner is not identified
  with it (`cca-hybrid-statement.md`, "Scope");
* the adversary is named and the bound is `Adv ≤ Adv (reduction adv)`, never `∀ adv, Adv adv ≤ ε`.

## Out of scope

Side channels (timing of a sweep or a scan), the privacy of the delegated service, network-layer
anonymity and PIR are not modelled by any game here.
