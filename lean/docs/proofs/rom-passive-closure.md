# Scheme 3 with random-oracle hashes: unlinkability, detection and key collision

**Status.** Three results are proved and in the build: an unlinkability bound for the scheme-3
sender with every ERC-8441 hash modelled as a random oracle, a false-positive bound for honest
announcements in the same model, and the key-collision term of the hybrid ANO-CCA bound made
explicit. The ML-KEM-1024 terms of the unlinkability bound stay open, and no statement relates
the random oracles to SHA3-256, SHA-256 or keccak256.

## The model (`Scheme3ROM`)

`Erc8441/Scheme3ROM.lean:115 romHashSpec` carries the three ERC hashes as one oracle interface, run by a
lazily sampled random oracle from the empty cache:

* the combiner (SHA3-256), typed on its six inputs `(viewing_pk_ec, ek, epk, ct, ss_ec, ss_pq)`;
* the view tag and the offset digest (two domain-separated SHA-256 calls on the shared secret) as
  one oracle with range `Fin 256 × Fin (2 ^ 256)`;
* the address map (keccak256 of the stealth point) as an oracle to 20 bytes.

`Erc8441/Scheme3ROM.lean:214 romAnnounce` is the sender with at most `fuel + 1` attempts: it encapsulates
on both legs, queries the combiner and the tag/offset oracle, retries while the offset digest is
`0` or `≥ n` (`Erc8441/Scheme3ROM.lean:139 offsetOfDigest`), publishes the last attempt at offset `0`, and
queries the address oracle at the stealth point. `Erc8441/Scheme3ROM.lean:236 romScan` is the ERC scanner:
decapsulate both legs, query the combiner with the recipient's own public keys, compare the tag,
skip an invalid offset, compare the address.

This is the random-oracle heuristic for SHA3-256, SHA-256 and keccak256. No statement relates the
oracles to the concrete hashes, and the model is classical (no QROM statement). The sender is
fuel-truncated; the law of the ERC's unbounded rejection sampler is not formalised here
(`OffsetSampler` has it in the standard model).

## Unlinkability (`Scheme3ROMUnlink`)

`Erc8441/Scheme3ROM.lean:279 romUnlinkExp` is the hidden-bit game: two honest recipients, an
announcement to the selected one, and the adversary's guess, sender and adversary sharing one
fresh oracle. `Erc8441/Scheme3ROMUnlink.lean:927 erc8441_scheme3_rom_unlinkAdvantage_le`: for an
adversary making at most `qC` combiner queries and at most `qA` view-tag/offset queries on every
path, at every retry budget `fuel`,

```
romUnlinkAdvantage ≤ mlkem1024SprBound (romReducedAdv …) true  + mlkem1024SprBound (romReducedAdv …) false
                     + IND_CPA (romOwReduction … true) + IND_CPA (romOwReduction … false)
                     + 2·qC/2²⁵⁶ + 2·qA/2²⁵⁶ + 6·offsetBadRate
```

`Erc8441/Scheme3ROMUnlink.lean:1042 erc8441_scheme3_rom_unlinkAdvantage_le_sec2` is the same with
the SEC 2 facts supplied, and `Erc8441/Scheme3ROMUnlink.lean:994
erc8441_scheme3_rom_hypotheses_inhabited` witnesses the hypothesis bundle (the honest spending-key
generator, an adversary at `qC = qA = 0`, each residual at its maximum over the hidden bit).

Both reductions are named functions, not existentials:
`Erc8441/Scheme3ROMUnlink.lean:429 romOwReduction` is an ML-KEM-1024 IND-CPA adversary that places
the challenge key as recipient `b`'s encapsulation key, generates everything else itself, runs the
sender's tail and the adversary against a fresh oracle, and reports whether the combiner was
queried at the challenge input; `Erc8441/Scheme3ROMUnlink.lean:455 romReducedAdv` is the
ciphertext-only adversary `Erc8441/Scheme3ROMUnlink.lean:384 romCipherAdv` pushed through the
scheme-3 and parallel-hybrid reductions.

The proof is a chain of games over the same key setup, each hop a lemma:

| Hop | Statement | Cost per branch |
| --- | --- | --- |
| R | `Erc8441/Scheme3ROMUnlink.lean:289 measureETVDist_romUnlinkBranch_le` | `offsetBadRate` |
| H1 | `Erc8441/Scheme3ROMUnlink.lean:480 prEvent_romG0Exp_le` | combiner-hit probability |
| H2 | `Erc8441/Scheme3ROMUnlink.lean:509 prEvent_romG1Exp_le` | aux-hit probability |
| H3 | `Erc8441/Scheme3ROMUnlink.lean:560 measureETVDist_romG2Exp_le` | `2 · offsetBadRate` |
| H4 | `Erc8441/Scheme3ROMUnlink.lean:581 romG3Exp_evalDistEq_romG4Exp` | none (equal laws) |
| H5 | `Erc8441/Scheme3ROMUnlink.lean:611 romG4Exp_eq_anonBranch` | none (same game) |

* **R** truncates the retry to one attempt: the two senders agree unless the first attempt's
  digest is unusable, and that digest is a fresh oracle answer, so the disagreement has
  probability exactly `offsetBadRate` (`Erc8441/Scheme3ROMUnlink.lean:259
  prEvent_romAttempt_offsetBad`).
* **H1** answers the sender's combiner query with an independent uniform shared secret. The runs
  agree until the combiner is queried at the challenge input; that event is the reduction's
  IND-CPA experiment with the real key (`Erc8441/Scheme3ROMUnlink.lean:718
  evalDist_romH1HitExp_eq_indCpaReal`), and with an independent uniform key the input is uniform
  in its last component, so a run making at most `qC` combiner queries caches it with probability
  at most `qC/2²⁵⁶` (`Erc8441/Scheme3ROMUnlink.lean:795 prEvent_romH1HitExp_le`).
* **H2** answers the view-tag/offset query at that fresh secret with an independent uniform pair.
  The secret is then independent of the run, so the same union bound gives `qA/2²⁵⁶`
  (`Erc8441/Scheme3ROMUnlink.lean:831 prEvent_romH2HitExp_le`).
* **H3** replaces the offset of a uniform digest by a uniform scalar: they agree below `n`, and
  the cast of a uniform 256-bit value is within the exact modular-reduction distance of uniform.
* **H4** uses translation invariance: with an honest spending key `s · G`, the stealth point
  `s · G + x · G` of a uniform `x` is the point of the uniform scalar `s + x`, so the spending key
  drops out of the law.
* **H5** leaves a game that depends on the hidden bit only through `(epk, ct)`: the anonymity game
  of the scheme-3 hybrid for `romCipherAdv`, which simulates the view tag, the offset and the
  address oracle itself. `scheme3HybridKEM_anonAdvantage_reduce` and
  `anonAdvantage_parallel_mlkem1024_le_mlwe` then give the two ML-KEM-1024 SPR bounds.

The coefficient of `offsetBadRate` is `6`: one per branch for the retry and two per branch for the
digest cast.

What the bound does not say: the ML-KEM-1024 SPR and IND-CPA terms are not estimated here (they
are the excluded VCVio work); the sender is fuel-truncated, so the law of the ERC's unbounded
rejection sampler is not covered; the adversary is classical and passive, with no decapsulation or
scanning oracle; and the random oracles are not related to the concrete hashes.

## False positives on honest announcements (`Scheme3ROMDetection`)

`Erc8441/Scheme3ROM.lean:299 romFalsePositiveExp` generates two honest recipients, announces to the second
and scans with the first's tracking key, sender and scanner sharing one fresh oracle.

`Erc8441/Scheme3ROMDetection.lean:563 erc8441_scheme3_rom_falsePositiveRate_le`: at every fuel,

```
romFalsePositiveRate ≤ keyCollisionProb (secp256k1KEM …) mlkem1024KEM
                       + 2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)
```

(`Erc8441/Scheme3ROMDetection.lean:537 prEvent_romFalsePositiveExp_le` is the same bound in `ℝ≥0∞`.)
Unless both of the scanner's public keys equal the addressee's, the scanner's combiner input is
uncached and its shared secret is a fresh uniform value. That value is the sender's published
tag/offset point with probability `2⁻²⁵⁶`. At the point of a rejected attempt the scanner skips,
so rejected attempts cost nothing. At an uncached point the one-byte tag matches with probability
`2⁻⁸`, and the address then agrees only if the scanner's stealth point is the sender's (`2⁻²⁵⁶`,
one digest value) or a fresh 20-byte address equals the announced one (`2⁻¹⁶⁰`). The proof tracks
what the sender caches through `Erc8441/Scheme3ROMDetection.lean:400 romAnnounce_run_support`.

The bound needs no SPR-CCA or SSMT-CCA term. It covers an announcement made by the honest sender
to another honest recipient. It does not cover announcements crafted by an active sender, and it
is not a standard-model bound.

## The identity stealth point

`Erc8441/Scheme3ROMDetection.lean:592 romStealthPoint_eq_zero_prob_le`: in one sender attempt, the event
"the offset digest is valid and `P + off • G` is the identity" has probability at most `2⁻²⁵⁶`.
`Erc8441/Scheme3ROMDetection.lean:617 romStealthPoint_offsetTotal_eq_zero_prob_le` is the same for the
total offset (offset `0` on an invalid digest) under `m.spendingPub ≠ 0`; without that hypothesis
every invalid digest gives the identity, which has probability `offsetBadRate`.

## Key collision (`Secp256k1KeyCollision`)

`Erc8441/Secp256k1KeyCollision.lean:132 secp256k1KEM_keygen_pk_eq_le`: two independent key generations of
`secp256k1KEM` give equal public keys with probability at most `1 / (n - 1)`; the scalar is
uniform on the `n - 1` nonzero values and `r ↦ r • G` is injective.

`Erc8441/Secp256k1KeyCollision.lean:50 keyCollisionProb_eq_mul`: the key-collision probability of a
two-leg hybrid is the product of the two legs' public-key collision probabilities. So
`Erc8441/Secp256k1KeyCollision.lean:149 secp256k1KEM_keyCollisionProb_le` bounds
`keyCollisionProb (secp256k1KEM …) kem₂` by `1 / (n - 1)` for every second leg, and
`Erc8441/Secp256k1KeyCollision.lean:159 secp256k1KEM_keyCollisionProb_le_mul` keeps the second factor,
which is not evaluated for ML-KEM-1024.

`Erc8441/Secp256k1KeyCollision.lean:193 mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision` is
`mlkem1024_hybrid_ANO_CCA_Advantage_le` with the `keyCollisionProb` term replaced by
`1 / (n - 1)`. `erc8441_scheme3_rom_falsePositiveRate_le_sec2` does the same for the
false-positive bound above and supplies the SEC 2 facts, so every term of
`1/(n-1) + 2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)` is a number.

## What remains open

* The ML-KEM-1024 terms of the unlinkability bound: the two SPR bounds and the two IND-CPA
  advantages of the named reductions. They are standard-model quantities of a `ProbComp` KEM.
* The ROM law of the ERC's unbounded rejection sampler; the capstone covers the fuel-truncated
  sender at every fuel.
* False positives for announcements made by an active sender.
* Any relation between the random oracles and the concrete hash functions.
