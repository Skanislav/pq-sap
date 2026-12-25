# SEC 2 facts and kernel-checked replay evidence

`Secp256k1Sec2` restates EthLib's proofs of three facts about the SEC 2 constants that the secp256k1 development takes
as hypotheses: `hp : Nat.Prime p`, `hord : PointOrderDividesN hp` (every point is killed by `n`)
and `hn : Nat.Prime n`. Every byte-level replay row that the kernel can check is `decide +kernel`;
the others rest on `native_decide`. This note records what is proved, how, and which rows rest on
`native_decide`.

## Primality

`Secp256k1.p_prime` and `Secp256k1.n_prime` (in `Erc8441/Secp256k1Sec2.lean`) are EthLib's
`Fp.modulus_prime` and `Fn.modulus_prime`, from the module
`EthLib.Cryptography.Proofs.Secp256k1.Field` (pinned; see
[`ethlib-pin.md`](../maintenance/ethlib-pin.md)). EthLib's moduli are the same numerals as
`Secp256k1.p` and `Secp256k1.n`.

Both are Lucas (Pratt) certificates checked by `EthLib.Cryptography.Pratt.prime_of_lucas`. A
certificate for `q` gives a primitive root `a` and the prime factors of `q - 1`. Each node is
checked with `decide` and `norm_num`, and every large prime factor has its own certificate.

## Point count and `PointOrderDividesN`

EthLib's `card_point`, in the module `EthLib.Cryptography.Proofs.Secp256k1.Order`, proves that
secp256k1 has exactly `n` points (cofactor 1):

1. `G` has order `n`: the kernel evaluates `mulNat n G` in Jacobian coordinates, and `n` is prime.
2. There are at most `2p + 1` points: a point is fixed by `x` and the parity of `y`.
3. No point has order 2, because such a point has `y = 0` and `x³ = -7`, and `-7` is not a cube in
   `𝔽_p`.

EthLib's `curve` is `secp256k1Curve`, so `secp256k1_natCard_points` is that theorem. Then, in
`Erc8441/Secp256k1Sec2.lean`:

- `secp256k1_pointOrderDividesN`: `n • P = 0` for every `P` (`card_nsmul_eq_zero'`).
- `generator_nsmul_n`: `n • G = 0`.
- `addOrderOf_generator`: `G ≠ 0` and `n` is prime, so `G` has order `n`.
- `mulC_n_generator`: `toXY_nsmul` carries `n • G = 0` to `mulC n (toXY G) = none`. This module
  runs no kernel evaluation of its own.

None of these proofs uses `native_decide`.

## Closed statements

- **Codec vectors.** The Mathlib-level rows of `Secp256k1CodecVectors` (`v316_stealth_pk`,
  `v316_key_pairs`, `v304_ecdh`, `v316_erc8441StealthAddress`, `v304_xCoordBytes`) do not take
  `hp`/`hord`; they use the proved facts.
- **Capstone.** `Erc8441Sec2Closed` restates the capstone with `hp hord hn` instantiated:
  - `erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` (`Erc8441/Erc8441Sec2Closed.lean:39`);
  - `erc8441_scheme3_mlkem1024_hypotheses_inhabited_sec2` (`Erc8441/Erc8441Sec2Closed.lean:108`).

  All other binders and every residual term are unchanged. The parameterised originals in
  `Scheme3Secp256k1Concrete` stay as the general statements.

## Kernel conversion of replay rows

The 22 `native_decide` rows were attempted with `decide +kernel` one module at a time. Each
module had a budget of `timeout 1500`. The table gives kernel type-checking time per row, from
`set_option profiler true` deltas measured during the conversion. The module figure is the
whole module's build wall time.

| Module | Row | Tactic | Kernel time |
| --- | --- | --- | --- |
| `Crypto/KAT` | `sha256_empty`, `sha256_abc`, `sha256_erc_v101_base` | `decide +kernel` | not re-measured (EthLib `Hash.sha256`) |
| `Crypto/KAT` | `sha3_empty`, `sha3_abc`, `sha3_erc_v305`, `keccak256_abc` | `decide +kernel` | 13.6 s, 7.7 s, 6.4 s, 7.4 s |
| `Crypto/KAT` | module | | 40 s |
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
| `Secp256k1Sec2` | restates EthLib; no kernel evaluation | — | module 3 s |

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
