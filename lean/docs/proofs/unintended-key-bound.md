# The unintended-key (`badOther`) bound for ML-KEM

Status: the reduction is proved (`UKG_Advantage_le_jpred`, `PqStealth/MLKEM/UnintendedKeyMLKEM.lean`).
Two terms of it are assumptions, listed under "What is assumed".

## What has to be bounded

`UKG_Advantage kem runtime q adv` (`PqStealth/KEM/UnintendedKey.lean`): the adversary has both
decapsulation oracles, the hidden bit `b` picks the key that encapsulates the challenge `c*`, and
it wins if a list of at most `q` guesses contains `decaps sk_{1-b} c*`, the *other* key's answer.
This is the `badOther` term of `cca-hybrid-anonymity.md`.

## Why it cannot be proved outright

For `MLKEM.asKEMScheme`, `decaps sk c = pure (some (decapsInternal … sk c))` and

```
decapsInternal dk c = if c = Enc(dk.ekPKE, m', r') then k' else jReject dk.z c.u c.v
                      where m' = Dec(dk.dkPKE, c), (k', r') = G(m', dk.ekHash)
```

`jReject : Seed32 → EncodedU → EncodedV → SharedSecret` is an abstract field of `Primitives`, not
SHAKE256, so no number for it is provable. The bound is a reduction to named terms, as AGENTS.md
requires: `UKG_Advantage ≤ term (reduction adv)`, never a hypothesis over all adversaries.

## The theorem

```
UKG_Advantage (asKEMScheme …) probComp q adv
    ≤ JPred_Advantage (rejFn encoding prims) q (ukgToJPred ring encoding prims adv)
      + (Pr[ unintended key accepts c* on re-encryption ]).toReal
```

On every run the unintended key's answer to `c*` is `k'` if its re-encryption check accepts `c*`
(event `uAcc`) and `jReject z_{1-b} c*` otherwise (`uWin_imp`). A win therefore implies `uAcc` or a
hit on the rejection value (`uHit`), and the union bound (`prEvent_or_le`) splits them.

* `JPred_Game J q adv`: the **two-key J-prediction game**. Two independent seeds `z₀, z₁` are drawn;
  the adversary queries `J (z b) ·` under either key, returns for each bit a sampler of the
  challenge input, a hidden bit `b` selects the sampler, the game draws `c*` from it, the oracle is
  masked at `c*`, and the adversary wins if its at most `q` guesses contain `J (z (!b)) c*`.
* `ukgToJPred adv`: the named reduction. It draws both K-PKE seeds itself, builds both keys with no
  `z` (a placeholder never read), and answers every rejection value from the oracle. Everything
  else in `decapsInternal` uses `dkPKE`, `ekPKE`, `ekHash`, which it holds. `prEvent_uHit_eq` shows
  the `uHit` probability of the real game equals `JPred_Advantage` of this reduction, exactly.

## Design choices

* **Two keys, not one.** A one-key game forces the reduction to embed its challenge `z` into key
  `1-b` before `b` is known, but `UKG_Game` samples `b` after the pre-phase; that needs an
  independent-sample reorder across the adversary. With both keys behind the oracle, the game
  samples `b` at the same point as `UKG_Game`, the identity is syntactic apart from the order of
  four seed draws (`evalDist_perm₄`), and there is no factor-2 loss. The one-key game follows from
  it only by guessing `b`, which costs a factor 2; that step is not proved here.
* **The game draws `c*`.** The adversary supplies a sampler, not the point. So a pre-challenge
  query that happens to hit `c*` is part of `JPred_Advantage`, not a separate term, and no query
  log or query-count machinery is needed. For a random oracle `J` the game's advantage is
  `q / 2^256` plus the probability that the sampler's output was queried beforehand.

## What is assumed

|Term|Status|
|---|---|
|`UKG ≤ JPred + Pr[uAcc]`|Proved|
|`JPred_Advantage (rejFn …) q (ukgToJPred adv)`|Assumption on `J`, for this named reduction. Not for all adversaries: an adversary whose sampler is a point mass wins by querying it|
|`Pr[uAcc]`|Not bounded. It is the probability that an encryption under key `b` is also the re-encryption under key `1-b`, a K-PKE collision-style event|

The hybrid ANO-CCA bound (`CCAHybridBound`) uses `UKG_Advantage` for its `hitOther` event:
`prEvent_hitOther_eq` equals that event's probability to the unintended-key advantage of the named
reduction `reductionD`. Citing `UKG_Advantage_le_jpred` there leaves it conditional on the two
terms above. No unconditional number for `badOther` exists at this level of abstraction.

## Not done

* A bound on `Pr[uAcc]`, and a model of `jReject` (for example, as a random function) to evaluate
  `JPred_Advantage`.
* A corollary composing `UKG_Advantage_le_jpred` (generic in the ML-KEM parameters) with
  `mlkem1024_hybrid_ANO_CCA_Advantage_le`; the hybrid bound keeps `UKG_Advantage` as a term.
