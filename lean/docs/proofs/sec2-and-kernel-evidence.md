# SEC 2 facts and kernel-checked replay evidence

The secp256k1 development used to take three facts about the SEC 2 constants as hypotheses:
`hp : Nat.Prime p`, `hord : PointOrderDividesN hp` (every point is killed by `n`) and
`hn : Nat.Prime n`. They are now proved in `Secp256k1Sec2`. The byte-level replay rows that
could be moved from `native_decide` to the kernel have been moved. This note records what is
proved, how, and which rows still rest on `native_decide`.

## Primality

`Secp256k1.p_prime` (`Erc8441/Secp256k1Sec2.lean:35 p_prime`) and `Secp256k1.n_prime`
(`Erc8441/Secp256k1Sec2.lean:62 n_prime`) are Lucas (Pratt) certificates checked by Mathlib's
`primality` tactic. A certificate for `q` gives a primitive root `a` and the prime factors of
`q - 1`. The kernel evaluates Mathlib's `lucasCheck`: `a^((q-1)/2) ≡ -1`, `a^((q-1)/f) ≢ 1 (mod q)`
for each odd prime factor `f`, and the factors multiply to `q - 1`.
Every prime factor `≥ 2¹⁰` needs its own certificate, so the certificates form a tree. Each tree
has 22 nodes.

The witnesses were generated offline and are not trusted by the proof:

- Factorizations came from python-flint (`fmpz.factor`) and PARI/GP (`factor`). The hardest node
  was the 62-digit cofactor of `q₁ - 1`, where `q₁` is the 237-bit factor of `p - 1`:
  `132896956044521568488119 · 255515944373312847190720520512484175977`.
- The root is the least `a ≥ 2` that passes the Lucas test.
- Before going into Lean, every node was cross-checked in Python: each factor is prime, the
  factors multiply out to `q - 1`, and the Lucas conditions hold.

## Point count and `PointOrderDividesN`

All of the following are in `Erc8441/Secp256k1Sec2.lean`.

- `secp256k1_finite_points` (`Erc8441/Secp256k1Sec2.lean:91`): the points inject into
  `Option (𝔽_p × 𝔽_p)` by `toXY`.
- `secp256k1_natCard_le` (`Erc8441/Secp256k1Sec2.lean:115`) shows `#E ≤ 2p + 1`. It uses the injection
  `xParity` (`Erc8441/Secp256k1Sec2.lean:96`) into `Option (𝔽_p × Fin 2)`, which sends a point to `x` and
  the parity of `y`. Injectivity (`xParity_injective`, `Erc8441/Secp256k1Sec2.lean:101`) is
  `eq_of_sq_eq_of_val_mod_two`: the two square roots of `x³ + 7` have opposite parities because
  `p` is odd.
- `generator_nsmul_n` (`Erc8441/Secp256k1Sec2.lean:125`) proves `n • G = 0`. The kernel evaluates
  `mulC_n_generator` (`Erc8441/Secp256k1Sec2.lean:121`), i.e. `mulC n (toXY G) = none`, on the coordinate
  arithmetic of `Secp256k1ScalarMul`. `toXY_nsmul` carries the result to Mathlib's `•`.
- `addOrderOf_generator` (`Erc8441/Secp256k1Sec2.lean:134`): `G ≠ 0` and `n` is prime, so `G` has order
  `n`.
- `secp256k1_natCard_points` (`Erc8441/Secp256k1Sec2.lean:207`) proves `#E = n`, i.e. cofactor 1.
  1. `n ∣ #E`, and `#E ≤ 2p + 1 < 3n`, so `#E` is `n` or `2n`.
  2. Rule out `2n`: by Cauchy's theorem it would give a point of order 2. Such a point has
     `P = -P`, so `y = -y` and `y = 0` (`addOrderOf_ne_two`, `Erc8441/Secp256k1Sec2.lean:172`).
  3. Then `x³ = -7`. That is impossible because `-7` is not a cube in `𝔽_p`
     (`cube_ne_neg_seven`, `Erc8441/Secp256k1Sec2.lean:154`): `3 ∣ p - 1`, and
     `(-7)^((p-1)/3) ≠ 1` is kernel-evaluated by `powMod` in `powMod_neg_seven_ne_one`
     (`Erc8441/Secp256k1Sec2.lean:142`).
- `secp256k1_pointOrderDividesN` (`Erc8441/Secp256k1Sec2.lean:230`): `#E • P = 0` for every `P`
  (`card_nsmul_eq_zero'`).

None of these proofs uses `native_decide`.

## Closed statements

- **Codec vectors.** The Mathlib-level rows of `Secp256k1CodecVectors` (`v316_stealth_pk`,
  `v316_key_pairs`, `v304_ecdh`, `v316_erc8441StealthAddress`, `v304_xCoordBytes`) no longer take
  `hp`/`hord`; they use the proved facts.
- **Capstone.** `Erc8441Sec2Closed` restates the capstone with `hp hord hn` instantiated:
  - `erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` (`Erc8441/Erc8441Sec2Closed.lean:27`);
  - `erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2` (`Erc8441/Erc8441Sec2Closed.lean:96`).

  All other binders and every residual term are unchanged. The parameterised originals in
  `Scheme3Secp256k1Concrete` stay as the general statements.

## Kernel conversion of replay rows

The 22 `native_decide` rows were attempted with `decide +kernel` one module at a time. Each
module had a budget of `timeout 1500`. The table gives kernel type-checking time per row, from
`set_option profiler true` deltas measured during the conversion. The module figure is the
whole module's build wall time.

| Module | Row | Tactic | Kernel time |
| --- | --- | --- | --- |
| `Crypto/KAT` | `sha256_empty`, `sha256_abc`, `sha256_erc_v101_base` | `decide +kernel` | 2.4 s, 1.6 s, 1.8 s |
| `Crypto/KAT` | `sha3_empty`, `sha3_abc`, `sha3_erc_v305`, `keccak256_abc` | `decide +kernel` | 13.6 s, 7.7 s, 6.4 s, 7.4 s |
| `Crypto/KAT` | module | | 41 s |
| `Erc8441VectorReplay` | `v101_offset_eq_base`, `v102_offset_big_endian`, `v107_view_tag` | `decide +kernel` | 4.8 s, 2.6 s, 3.5 s |
| `Erc8441VectorReplay` | `legacy768_v305_ikm_and_combiner`, `legacy768_v306_combiner_parts`, `legacy768_v306b_viewing_pk_bound`, `legacy768_v307_epk_bound`, `legacy768_v308_wire_shape` | `native_decide` | kernel fails, see below |
| `Erc8441VectorReplay` | module | | 36 s |
| `MLKEM1024ReferenceChecks` | `v306_mlkem1024Reference_combiner`, `v308_mlkem1024Reference_epkCt_packing` | `native_decide` | kernel fails, see below |
| `MLKEM1024ReferenceChecks` | module | | 9 s |
| `Secp256k1CodecVectors` | `v313_address` (keccak over 64 B) | `decide +kernel` | 27.5 s |
| `Secp256k1CodecVectors` | `v316_offset_and_address` | `decide +kernel` | 22 s |
| `Secp256k1CodecVectors` | `v316_stealth_pk_coords` (one 256-bit `mulC`) | `decide +kernel` | 56 s |
| `Secp256k1CodecVectors` | `v316_key_pairs_coords` (three `mulC`) | `decide +kernel` | 102 s |
| `Secp256k1CodecVectors` | `v304_ecdh_coords` (one `mulC`) | `decide +kernel` | 35 s |
| `Secp256k1CodecVectors` | module | | 270 s |
| `Secp256k1Sec2` | two Pratt certificates, `mulC_n_generator`, the point count | `primality`, `decide +kernel` | module 50 s |

Fifteen of the 22 rows are now kernel-checked. The other seven hash or pack 2430-, 3294- or
1601-byte inputs and keep `native_decide`; they are listed in the `Axioms.lean` note. Two things
stop them, measured on this pin with scratch files (not in the build):

- **The literal.** The inputs are single hex string literals (`hexBA "…"`). On the 3136-digit
  literal of the V3-06 ciphertext alone, with no hashing, the kernel fails with
  `(kernel) deep recursion detected`. The same bytes as one numeral decode in 0.2 s, and as an
  array literal in 0.6 s, so the literal is not the real obstacle.
- **Kernel memory.** With the bytes transported as an array, `v306_mlkem1024Reference_combiner`
  (SHA3-256 over 3294 bytes), `v308_mlkem1024Reference_epkCt_packing` (no hash) and
  `legacy768_v306_combiner_parts` (SHA3-256 over 2430 bytes) each passed 11 GB of kernel memory
  within three minutes and were stopped. SHA3-256 alone on an array input costs 1.6 GB and 6.5 s
  for one block and 9.8 GB and 130 s for five; a 3294-byte input is 25 blocks.

Getting these rows into the kernel needs a kernel-efficient form of the hash and of `ByteArray`
`++`/`extract` with an equality proof, which is not attempted here.
`Axioms.lean` guards the 15 converted rows, the five closed codec-vector theorems and every
theorem in this note.
