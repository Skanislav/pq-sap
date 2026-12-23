# Scheme 3 with random-oracle hashes: detection and key collision

**Status.** Two results are proved and in the build: a false-positive bound for honest
announcements with every ERC-8441 hash modelled as a random oracle, and the key-collision term of
the hybrid ANO-CCA bound made explicit. The random-oracle unlinkability bound is **not** proved:
`Scheme3ROM` states the game (`Erc8441/Scheme3ROM.lean:264 romUnlinkExp`), and no theorem bounds it. The
residual terms of the standard-model capstone (`sharedSecretHiding`, `blindingAdvantage`, `pBad`)
therefore stay open.

## The model (`Scheme3ROM`)

`Erc8441/Scheme3ROM.lean:100 romHashSpec` carries the three ERC hashes as one oracle interface, run by a
lazily sampled random oracle from the empty cache:

* the combiner (SHA3-256), typed on its six inputs `(viewing_pk_ec, ek, epk, ct, ss_ec, ss_pq)`;
* the view tag and the offset digest (two domain-separated SHA-256 calls on the shared secret) as
  one oracle with range `Fin 256 × Fin (2 ^ 256)`;
* the address map (keccak256 of the stealth point) as an oracle to 20 bytes.

`Erc8441/Scheme3ROM.lean:199 romAnnounce` is the sender with at most `fuel + 1` attempts: it encapsulates
on both legs, queries the combiner and the tag/offset oracle, retries while the offset digest is
`0` or `≥ n` (`Erc8441/Scheme3ROM.lean:124 offsetOfDigest`), publishes the last attempt at offset `0`, and
queries the address oracle at the stealth point. `Erc8441/Scheme3ROM.lean:221 romScan` is the ERC scanner:
decapsulate both legs, query the combiner with the recipient's own public keys, compare the tag,
skip an invalid offset, compare the address.

This is the random-oracle heuristic for SHA3-256, SHA-256 and keccak256. No statement relates the
oracles to the concrete hashes, and the model is classical (no QROM statement). The sender is
fuel-truncated; the law of the ERC's unbounded rejection sampler is not formalised here
(`OffsetSampler` has it in the standard model).

## False positives on honest announcements (`Scheme3ROMDetection`)

`Erc8441/Scheme3ROM.lean:284 romFalsePositiveExp` generates two honest recipients, announces to the second
and scans with the first's tracking key, sender and scanner sharing one fresh oracle.

`Erc8441/Scheme3ROMDetection.lean:546 erc8441_scheme3_rom_falsePositiveRate_le`: at every fuel,

```
romFalsePositiveRate ≤ keyCollisionProb (secp256k1KEM …) mlkem1024KEM
                       + 2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)
```

(`Erc8441/Scheme3ROMDetection.lean:520 prEvent_romFalsePositiveExp_le` is the same bound in `ℝ≥0∞`.)
Unless both of the scanner's public keys equal the addressee's, the scanner's combiner input is
uncached and its shared secret is a fresh uniform value. That value is the sender's published
tag/offset point with probability `2⁻²⁵⁶`. At the point of a rejected attempt the scanner skips,
so rejected attempts cost nothing. At an uncached point the one-byte tag matches with probability
`2⁻⁸`, and the address then agrees only if the scanner's stealth point is the sender's (`2⁻²⁵⁶`,
one digest value) or a fresh 20-byte address equals the announced one (`2⁻¹⁶⁰`). The proof tracks
what the sender caches through `Erc8441/Scheme3ROMDetection.lean:383 romAnnounce_run_support`.

The bound needs no SPR-CCA or SSMT-CCA term. It covers an announcement made by the honest sender
to another honest recipient. It does not cover announcements crafted by an active sender, and it
is not a standard-model bound.

## The identity stealth point

`Erc8441/Scheme3ROMDetection.lean:575 romStealthPoint_eq_zero_prob_le`: in one sender attempt, the event
"the offset digest is valid and `P + off • G` is the identity" has probability at most `2⁻²⁵⁶`.
`Erc8441/Scheme3ROMDetection.lean:600 romStealthPoint_offsetTotal_eq_zero_prob_le` is the same for the
total offset (offset `0` on an invalid digest) under `m.spendingPub ≠ 0`; without that hypothesis
every invalid digest gives the identity, which has probability `offsetBadRate`.

## Key collision (`Secp256k1KeyCollision`)

`Erc8441/Secp256k1KeyCollision.lean:124 secp256k1KEM_keygen_pk_eq_le`: two independent key generations of
`secp256k1KEM` give equal public keys with probability at most `1 / (n - 1)`; the scalar is
uniform on the `n - 1` nonzero values and `r ↦ r • G` is injective.

`Erc8441/Secp256k1KeyCollision.lean:42 keyCollisionProb_eq_mul`: the key-collision probability of a
two-leg hybrid is the product of the two legs' public-key collision probabilities. So
`Erc8441/Secp256k1KeyCollision.lean:141 secp256k1KEM_keyCollisionProb_le` bounds
`keyCollisionProb (secp256k1KEM …) kem₂` by `1 / (n - 1)` for every second leg, and
`Erc8441/Secp256k1KeyCollision.lean:151 secp256k1KEM_keyCollisionProb_le_mul` keeps the second factor,
which is not evaluated for ML-KEM-1024.

`Erc8441/Secp256k1KeyCollision.lean:185 mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision` is
`mlkem1024_hybrid_ANO_CCA_Advantage_le` with the `keyCollisionProb` term replaced by
`1 / (n - 1)`. `erc8441_scheme3_rom_falsePositiveRate_le_sec2` does the same for the
false-positive bound above and supplies the SEC 2 facts, so every term of
`1/(n-1) + 2⁻²⁵⁶ + 2⁻⁸ · (2⁻²⁵⁶ + 2⁻¹⁶⁰)` is a number.

## What remains open

* A bound on `romUnlinkAdvantage`. The intended argument replaces the sender's combiner answer by
  a fresh value (paying an ML-KEM-1024 IND-CPA term and `qC / 2²⁵⁶`), then the tag/offset answer
  (`qA / 2²⁵⁶`), then uses translation invariance to remove the spending key, and ends at the
  ML-KEM-1024 ciphertext-anonymity bound. None of these steps is proved.
* False positives for announcements made by an active sender.
* Any relation between the random oracles and the concrete hash functions.
