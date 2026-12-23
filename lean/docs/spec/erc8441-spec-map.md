# ERC-8441 clause by clause, against the Lean development

Spec: ERC-8441 at ethereum/ERCs
[`c5fab622`](https://github.com/ethereum/ERCs/blob/c5fab622/ERCS/erc-8441.md) (2026-12-22), the
revision this checkout targets. Lean: `lean/PqStealth/`. The active binding is schemeId 3 =
secp256k1 ECDH ‖ ML-KEM-1024; ML-KEM-768 material is legacy evidence and is not cited here.

Every section quotes the normative text and maps it to the Lean declarations that bear on it. The
point of the document is to make the gap visible: most clauses are implemented and some are
proved, several hold only in the typed probabilistic model, a few are checked on the pinned test
vectors alone, and a number have no Lean counterpart at all. **Nothing here claims wire
conformance.**

How to read the tables:

- A citation is `path:line name`, the path relative to `lean/PqStealth/` and the line on which
  the declaration starts.
- **proved**: a theorem about the byte-level function (or the constant) states the clause.
  **definitional**: the Lean definition is written to do what the clause says, and no theorem
  says more. **modelled**: a definition or theorem of the typed probabilistic model
  (`ProbComp` programs over Mathlib points and VCVio's ML-KEM types), not of the bytes.
  **fixture**: a theorem evaluates the Lean function on one pinned vector of
  `python/erc8441_ref/data/1024/`. **not covered**: no Lean statement.
- A fixture row marked "native" is closed by `native_decide`: compiled evaluation with a
  per-theorem axiom that `Axioms.lean` does not guard. Rows marked "kernel", or unmarked, are
  `decide +kernel`. A fixture replay is not a conformance proof.
- ML-KEM-1024 key generation, encapsulation and decapsulation are not executable in Lean (the
  pinned hashes are FFI `opaque`). Every row that needs one of them is **modelled** or
  **not covered**, never proved and never a fixture; every scanner fixture row supplies the
  vector's `ss_pq` in place of decapsulation.
- Several theorems take `hp : Nat.Prime Secp256k1.p`, `hord : PointOrderDividesN hp` or
  `hn : Nat.Prime Secp256k1.n` as binders. These are not open assumptions: all three are proved
  (`Erc8441/Secp256k1Sec2.lean:35 Secp256k1.p_prime`,
  `Erc8441/Secp256k1Sec2.lean:62 Secp256k1.n_prime`,
  `Erc8441/Secp256k1Sec2.lean:230 secp256k1_pointOrderDividesN`), and `_sec2` corollaries
  discharge them; see [`../proofs/sec2-and-kernel-evidence.md`](../proofs/sec2-and-kernel-evidence.md).
- Lean docstrings sometimes carry the section numbers of an earlier ERC revision
  (`Scheme3Bytes` calls the announcement codec §2.3; `Erc8441Concrete` says §1.2 and §1.3 for the
  combiner and the offset). This map uses the numbering of `c5fab622`.

The limits quoted under each table come from the repository [`README.md`](../../../README.md)
("Remaining", "Not proved") and from
[`../proofs/erc8441-byte-layer-link.md`](../proofs/erc8441-byte-layer-link.md),
[`../proofs/erc-sender-scanner-timing.md`](../proofs/erc-sender-scanner-timing.md),
[`../proofs/rom-passive-closure.md`](../proofs/rom-passive-closure.md),
[`../proofs/sec2-and-kernel-evidence.md`](../proofs/sec2-and-kernel-evidence.md) and
[`../active-security/cca-hybrid-statement.md`](../active-security/cca-hybrid-statement.md), which
state them in full.

## §1 Common definitions
### 1a. Notation, scalars, points, ECDH, hashes, domain separators

> - `a || b` is byte concatenation, and `x[i..j]` is bytes `i` (inclusive) to `j` (exclusive) of `x`.
> - `u256be(b)` reads 32 bytes as an unsigned integer, most significant byte first.
> - `n` is the order of the secp256k1 group and `G` is its generator.
> A valid scalar is an integer `k` with `0 < k < n`.
> A secp256k1 private scalar MUST be encoded as a 32-byte big-endian integer in this range.
> - Points use the compressed encoding of Standards for Efficient Cryptography 1 (SEC1): 33 bytes with tag `0x02` or `0x03`,
> whereas `uncompressed(P)` is the 65-byte SEC1 form `0x04 || x || y`.
> - `ECDH(k, P).x` is the 32-byte big-endian x-coordinate of `k·P`.
> - `SHA256` is SHA-256 as specified in Federal Information Processing Standard (FIPS) 180-4,
> and `SHA3-256` is SHA3-256 (FIPS 202)
> while `keccak256` is Ethereum's original Keccak-256.
> - Domain separators are ASCII strings used as written, with no length prefix and no terminator.

| Spec clause | Lean | Status |
| --- | --- | --- |
| `u256be(b)`: bytes read as an unsigned integer, most significant first | `Erc8441/Erc8441Concrete.lean:82 natOfBE` | definitional |
| `u256be` inverts the 32-byte big-endian rendering of every `x < 2^256`; the rendering has the requested width | `Erc8441/Erc8441Concrete.lean:333 natOfBE_bytesBE_32`; `Erc8441/Secp256k1Codec.lean:22 bytesBE_size` | proved |
| byte order on V1-02 (the offset is the big-endian reading of the digest) | `Erc8441/Erc8441VectorReplay.lean:71 v102_offset_big_endian` | fixture |
| the constants `n` and `G` | `Erc8441/Erc8441Concrete.lean:44 Secp256k1.n`; `Erc8441/Secp256k1KEM.lean:76 generator` | definitional |
| `G` is on the curve; `n` is prime; `G` has order `n`; the group has exactly `n` points | `Erc8441/Secp256k1KEM.lean:62 generator_equation`; `Erc8441/Secp256k1Sec2.lean:62 Secp256k1.n_prime`; `Erc8441/Secp256k1Sec2.lean:134 addOrderOf_generator`; `Erc8441/Secp256k1Sec2.lean:207 secp256k1_natCard_points` | proved |
| a valid scalar is `0 < k < n` (range check on a big-endian byte string) | `Erc8441/Scheme3Bytes.lean:353 offsetOfBase` | definitional |
| a scalar that passes the check is positive (and below `n` by its type `Scalar`) | `Erc8441/Scheme3Bytes.lean:362 offsetOfBase_pos`; `Erc8441/Erc8441Concrete.lean:51 Scalar` | proved |
| range check on V1-03 (`0` rejected), V1-04 (`n` rejected), V1-05 (`n − 1` accepted), and on the seed scalars of V3-10 | `Erc8441/Erc8441WireVectors.lean:76 v103_base_zero_rejected`; `Erc8441/Erc8441WireVectors.lean:80 v104_base_n_rejected`; `Erc8441/Erc8441WireVectors.lean:84 v105_base_n_minus_one_accepted`; `Erc8441/Erc8441WireVectors.lean:115 v310_scalar_ranges` | fixture |
| a private scalar is encoded as a 32-byte big-endian integer | `Erc8441/Erc8441Concrete.lean:75 bytesBE` | definitional |
| SEC1 compressed encoding: tag byte, then the 32-byte `x` | `Erc8441/Secp256k1Codec.lean:155 compressBytes`; `Erc8441/Secp256k1Codec.lean:141 tagByte` | definitional |
| the compressed encoding has 33 bytes; its tag is `2 + (y mod 2)` | `Erc8441/Secp256k1Codec.lean:159 compressBytes_size`; `Erc8441/Secp256k1Codec.lean:143 tagByte_toNat` | proved |
| the compressed encoding is injective (under `hp`) | `Erc8441/Secp256k1Codec.lean:239 compressPoint_injective` | proved |
| the decoder accepts exactly the compressed encodings of non-identity curve points (under `hp`) | `Erc8441/Secp256k1Codec.lean:376 decompressPoint_eq_some_iff` | proved |
| point codec on V3-13 (decode, `x ‖ y`, re-encode) and on the invalid points of V3-03, V3-12, V3-18 (tags `0x05`, `0x04`, `0x00`; `x = 5`; `x = p + 1`) | `Erc8441/Secp256k1CodecVectors.lean:101 v313_decode_uncompressed`; `Erc8441/Secp256k1CodecVectors.lean:70 v303_points`; `Erc8441/Secp256k1CodecVectors.lean:58 v312_nonpoint_rejected`; `Erc8441/Secp256k1CodecVectors.lean:80 v318_epk` | fixture |
| `uncompressed(P)` as the 65-byte string `0x04 ‖ x ‖ y` | — | not covered |
| `uncompressed(P)[1..65]` is `x ‖ y`, 32 bytes each (the string the address hashes) | `Erc8441/Secp256k1Codec.lean:54 ethAddress` | definitional |
| `ECDH(k, P).x`: the 32-byte big-endian `x` of `k·P` | `Erc8441/Scheme3Secp256k1Concrete.lean:40 xCoordBytes`; `Erc8441/Scheme3Bytes.lean:512 xCoordBytesC` | definitional |
| the coordinate arithmetic the byte scanner evaluates agrees with Mathlib's group law for `k·P` and its `x` bytes (under `hp`, `hord`) | `Erc8441/Scheme3Bytes.lean:526 xCoordBytesC_toXY`; `Erc8441/Scheme3BytesGame.lean:127 toXY_zmod_smul`; `Erc8441/Secp256k1ScalarMul.lean:138 toXY_nsmul` | proved |
| `ECDH(esk, viewing_pk_ec).x` on V3-04 | `Erc8441/Secp256k1CodecVectors.lean:217 v304_ecdh`; `Erc8441/Secp256k1CodecVectors.lean:279 v304_xCoordBytes` | fixture |
| SHA-256, SHA3-256 and keccak256 as executable functions | `Crypto/Sha256.lean:105 sha256`; `Crypto/Keccak.lean:101 sha3_256`; `Crypto/Keccak.lean:98 keccak256` | definitional |
| each digest has 32 bytes | `Erc8441/Erc8441Concrete.lean:426 sha256_length`; `Erc8441/Erc8441Concrete.lean:391 sha3_256_length`; `Erc8441/Secp256k1Codec.lean:45 keccak256_length` | proved |
| SHA-256 on the input of V1-01 gives V1-01's `base` | `Crypto/KAT.lean:38 sha256_erc_v101_base` | fixture |
| the three hashes on standard known-answer inputs (empty string, `abc`; NIST/FIPS inputs, not ERC vectors) | `Crypto/KAT.lean:26 sha256_empty`; `Crypto/KAT.lean:32 sha256_abc`; `Crypto/KAT.lean:44 sha3_empty`; `Crypto/KAT.lean:50 sha3_abc`; `Crypto/KAT.lean:62 keccak256_abc` | fixture |
| the three domain separators, as written | `Erc8441/Erc8441Concrete.lean:56 domainSeparator`; `Erc8441/Erc8441Concrete.lean:59 offsetDomain`; `Erc8441/Erc8441Concrete.lean:62 viewTagDomain` | definitional |
| no length prefix and no terminator (the string's bytes and nothing else) | `Erc8441/Erc8441Concrete.lean:65 asciiBytes` | definitional |
| the combiner's separator is 28 bytes | `Erc8441/Erc8441Concrete.lean:68 domainSeparator_bytes_length` | proved |

The strongest statements here are the SEC 2 facts and the exact acceptance set of the point
decoder. They do not say that the Lean `sha256`, `sha3_256` and `keccak256` are the functions of
FIPS 180-4, FIPS 202 and Ethereum: those are standalone executable copies, tied to the standards
by the seven known-answer rows of `Crypto/KAT.lean` and by the hash rows of the ERC vectors, and
no theorem relates them to a specification. (The seventh row, `sha3_erc_v305`, hashes the
combiner separator followed by 32 counting bytes; its digest is in no pinned vector file, so it
is not a replay of V3-05.) No theorem is worded "the tag is `0x02` or `0x03`": that is a consequence of
`decompressPoint_eq_some_iff` and `tagByte_toNat`, and the fixture rows check three bad tags.
`natOfBE_bytesBE_32` is one direction only (read after write); that a 32-byte string is the
rendering of its value, i.e. that scalar encodings are canonical, is not stated. `bytesBE` is
applied to scalars at width 32 only inside fixture rows; no key-export function exists. There is
no 65-byte uncompressed encoder. The identity, which has no SEC1 encoding, is mapped to zero
bytes by `compressBytes`, `xCoordBytes` and `ethAddress`; that convention is the repository's,
not the ERC's. `a || b` and `x[i..j]` are Lean's `ByteArray` `++` and `extract`.

### 1b. ML-KEM-1024 as used

> - Key generation starts from the 64-byte seed `(d, z)`: `(ek, dk) = ML-KEM.KeyGen_internal(d, z)` (FIPS 203 Algorithm 16).
> The seed can be stored in place of the decapsulation key and only expanded when needed.
> - Encapsulation is FIPS 203 `ML-KEM.Encaps(ek)` (Algorithm 20).
> We use the deterministic `ML-KEM.Encaps_internal(ek, m)` (Algorithm 17) only in the test vectors (Test Cases).
> - Decapsulation is FIPS 203 `ML-KEM.Decaps(dk, ct)`,
> or `ML-KEM.Decaps_internal` on a `dk` expanded from `(d, z)`.
> Note that ML-KEM rejects implicitly:
> a well-formed ciphertext that was not intended for `dk` decapsulates to a pseudorandom value, not to an error.

| Spec clause | Lean | Status |
| --- | --- | --- |
| key generation is `KeyGen_internal(d, z)` on a 64-byte seed | `MLKEM/MLKEM.lean:239 mlkem1024KEM` | modelled |
| a generated key is size-correct (`t̂` of 1536 bytes) and passes the encapsulation-key check | `Erc8441/HybridCombineLink.lean:279 keygenInternal_mlkem1024_mem`; `Erc8441/Scheme3Bytes.lean:344 ekCheck_keygenInternal` | modelled |
| the seed may be stored in place of the decapsulation key | — | not covered |
| encapsulation is `ML-KEM.Encaps(ek)` | `MLKEM/MLKEM.lean:239 mlkem1024KEM` | modelled |
| a generated ciphertext is size-correct (`u` 1408 bytes, `v` 160 bytes) | `Erc8441/HybridCombineLink.lean:286 encapsInternal_mlkem1024_mem` | modelled |
| `Encaps_internal(ek, m)` is used only in the test vectors | — | not covered |
| decapsulation is `ML-KEM.Decaps(dk, ct)` or `Decaps_internal` | `MLKEM/MLKEM.lean:239 mlkem1024KEM` | modelled |
| implicit rejection: decapsulation returns a secret for every ciphertext, never an error | `MLKEM/MLKEM.lean:358 mlkem1024_decaps_total` | modelled |
| ML-KEM values of the vectors (`ek` of V3-09, `ct` and `ss_pq` of V3-06, all of V3-20) | — | not covered |

`mlkem1024KEM` is VCVio's `MLKEM.asKEMScheme` at the ML-KEM-1024 parameters with the pinned
primitives, whose hashes are FFI `opaque`. No row here is more than a statement about that typed
model: nothing in Lean runs ML-KEM, no ACVP vector is replayed through it, and no theorem
identifies it with FIPS 203. `mlkem1024_decaps_total` says the model's interface is total; it is
not a correctness bound, and the ML-KEM-1024 failure probability stays a hypothesis everywhere.
The model's encapsulation does not apply the encapsulation-key check (§2.2 below), and its
decapsulation key is the expanded key, not a stored `(d, z)` seed.

### 1c. Offset and view tag

> ```
> base = SHA256("pq-stealth/offset/v1" || ss)
> if 0 < u256be(base) < n:  H(ss) = u256be(base)
> else:                     fail
>
> view_tag(ss) = SHA256("pq-stealth/view-tag/v1" || ss)[0..1]                   1 B
> ```
>
> Sender and recipient MUST both run exactly this procedure.
> An implementation MUST NOT reduce `base` mod `n` or derive another candidate.
> On failure, the sender discards the announcement's randomness and draws again (Section 2.4),
> and a scanner skips the announcement (Section 2.7).
> As `base` is out of range with probability below 2^-127,
> test vectors reach the failure by supplying `base` directly (Test Cases).

| Spec clause | Lean | Status |
| --- | --- | --- |
| `H(ss)`: SHA-256 under `"pq-stealth/offset/v1"`, read big-endian, a value in `(0, n)` or a failure | `Erc8441/Erc8441Concrete.lean:464 offsetScalar` | definitional |
| `H(ss)` is the range check applied to the SHA-256 base | `Erc8441/Scheme3Bytes.lean:358 offsetScalar_eq_offsetOfBase` | proved |
| a returned offset is positive (and below `n` by type) | `Erc8441/Scheme3Bytes.lean:362 offsetOfBase_pos` | proved |
| V1-01 (`H(ss)` equals `base`) and V1-02 (big-endian reading) | `Erc8441/Erc8441VectorReplay.lean:66 v101_offset_eq_base`; `Erc8441/Erc8441VectorReplay.lean:71 v102_offset_big_endian` | fixture |
| V1-03 (`base = 0` fails), V1-04 (`base = n` fails), V1-05 (`base = n − 1` is the offset) | `Erc8441/Erc8441WireVectors.lean:76 v103_base_zero_rejected`; `Erc8441/Erc8441WireVectors.lean:80 v104_base_n_rejected`; `Erc8441/Erc8441WireVectors.lean:84 v105_base_n_minus_one_accepted` | fixture |
| MUST NOT reduce `base` mod `n` or derive another candidate (the function returns `none`; it has no reduction and no second candidate) | `Erc8441/Erc8441Concrete.lean:464 offsetScalar` | definitional |
| `view_tag(ss)`: first byte of SHA-256 under `"pq-stealth/view-tag/v1"` | `Erc8441/Erc8441Concrete.lean:447 viewTag` | definitional |
| the view tag is one byte | `Erc8441/Erc8441Concrete.lean:451 viewTag_length` | proved |
| V1-07 (view tag `fe`) | `Erc8441/Erc8441VectorReplay.lean:76 v107_view_tag` | fixture |
| the recipient runs this procedure: the byte scanner calls `viewTag` and `offsetScalar` | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` | definitional |
| the sender runs this procedure: the model's validity test is "`offsetScalar` succeeds", and its total offset equals `offsetScalar`'s value whenever that succeeds | `Erc8441/OffsetRetry.lean:337 offsetValid_iff`; `Erc8441/OffsetRetry.lean:332 offsetTotal_of_offsetScalar_eq_some` | proved |
| on failure the sender discards the randomness and draws again | `Erc8441/OffsetRetry.lean:80 KEM.withRetry`; `Erc8441/OffsetSampler.lean:125 ercEncapsMeasure` | modelled |
| the redrawing sender never outputs a secret whose offset fails | `Erc8441/OffsetSampler.lean:131 ercEncapsMeasure_invalid` | modelled |
| on failure a scanner skips the announcement (`skipOffset`) | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` | definitional |
| the byte scanner reports a match only when the offset derivation succeeds (under `hp`, `hord`) | `Erc8441/Scheme3BytesGame.lean:153 scanFromSecret_eq_matched_iff` | proved |
| a uniformly random 256-bit digest is out of range with probability exactly `(2^256 − n + 1) / 2^256` | `Erc8441/OffsetDigest.lean:89 prEvent_uniform_offsetBad`; `Erc8441/OffsetDigest.lean:85 offsetBadRate` | proved |
| `base` (SHA-256 of an honest `ss`) is out of range with probability below 2^-127 | — | not covered |
| test vectors reach the failure by supplying `base` directly | `Erc8441/Scheme3Bytes.lean:353 offsetOfBase` | definitional |

`offsetScalar` and `viewTag` are the ERC's functions by definition; their agreement with the
text rests on reading them and on the six section-1 rows. `offsetScalar_eq_offsetOfBase` is
`rfl`. "MUST NOT reduce" is the shape of one definition plus V1-04, not a statement about
implementations. The count in `OffsetDigest` is for a uniform digest: the numeral inequality
`offsetBadRate < 2^-127` is not stated, and for SHA-256 on honest secrets the rejection
probability is the hypothesis `pBad` (`hbad`), proved only at `pBad = 1`
(`Erc8441/OffsetRetry.lean:90 rejectBound_one`). The typed sender computes the address with
`Erc8441/OffsetRetry.lean:327 offsetTotal`, which is `0` where the ERC fails; the fuel-bounded
retry publishes that value when every attempt fails, which the ERC never does. The retry and
sampler theorems charge the difference to `pBad`; the random-oracle capstone replaces it by
`6 · offsetBadRate`, for the fuel-bounded sender only
(`lean/docs/proofs/erc-sender-scanner-timing.md`, `lean/docs/proofs/rom-passive-closure.md`).

### 1d. Stealth key pair and address

> ```
> stealth_pk          = spending_pk + H(ss)·G
> stealth_sk          = (spending_sk + H(ss)) mod n
> address(stealth_pk) = keccak256(uncompressed(stealth_pk)[1..65])[12..32]
> ```
>
> These derivations differ from ERC-5564's `schemeId` 1 in four ways:

| Spec clause | Lean | Status |
| --- | --- | --- |
| `stealth_pk = spending_pk + H(ss)·G`, as the byte scanner computes it on coordinates | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret`; `Erc8441/Secp256k1ScalarMul.lean:73 addC`; `Erc8441/Secp256k1ScalarMul.lean:105 mulC` | definitional |
| that coordinate computation is the group element `S + t • G` (under `hp`, `hord`) | `Erc8441/Scheme3BytesGame.lean:139 addC_mulC_generator`; `Erc8441/Secp256k1ScalarMul.lean:81 toXY_add`; `Erc8441/Secp256k1ScalarMul.lean:138 toXY_nsmul` | proved |
| `stealth_pk` and its address in the typed sender: the address of `P + h(ss) • G` with the total offset | `Erc8441/AddressBlinding.lean:252 secp256k1StealthAddress`; `Erc8441/Scheme3Secp256k1Concrete.lean:71 erc8441StealthAddress` | modelled |
| `stealth_pk` on V3-16 | `Erc8441/Secp256k1CodecVectors.lean:182 v316_stealth_pk`; `Erc8441/Secp256k1CodecVectors.lean:146 v316_stealth_pk_coords` | fixture |
| `stealth_sk = (spending_sk + H(ss)) mod n`, and `stealth_sk·G = stealth_pk`, on V3-16 (main and `near_n` keys) | `Erc8441/Secp256k1CodecVectors.lean:153 v316_key_pairs_coords`; `Erc8441/Secp256k1CodecVectors.lean:199 v316_key_pairs` | fixture |
| `address(stealth_pk) = keccak256(x ‖ y)[12..32]` | `Erc8441/Secp256k1Codec.lean:54 ethAddress` | definitional |
| the address has 20 bytes | `Erc8441/Secp256k1Codec.lean:58 ethAddress_size` | proved |
| the address on V3-13 and V3-16, the latter also through the typed sender's own `erc8441StealthAddress` | `Erc8441/Secp256k1CodecVectors.lean:114 v313_address`; `Erc8441/Secp256k1CodecVectors.lean:121 v316_offset_and_address`; `Erc8441/Secp256k1CodecVectors.lean:237 v316_erc8441StealthAddress` | fixture |
| the four differences from ERC-5564 `schemeId` 1 | — | not covered |

No theorem states that the recipient's `stealth_sk` is the secret key of the sender's
`stealth_pk` for the ERC's functions: the identity `(s + t) • G = s • G + t • G` is used inside
`Erc8441/AddressBlinding.lean:307 secp256k1_blinding_hides_spendingKey` and is otherwise checked
on V3-16 only. The recipient's derivation has no Lean function at all. The four differences are
visible in the definitions (the hybrid `ss` is hashed, SHA-256 under a domain separator, a
separate view-tag digest, a range check), but `schemeId` 1 is not modelled, so nothing compares
the two. When `spending_pk + H(ss)·G` is the identity the byte scanner skips (`skipAddress`) and
`ethAddress` returns 20 zero bytes; the standard-model theorems do not bound that event, and in
the random-oracle model one attempt hits it with probability at most `2^-256`
(`Erc8441/Scheme3ROMDetection.lean:575 romStealthPoint_eq_zero_prob_le`).

## §1.1 The hybrid combiner
> ```
> hybrid_combine(DS, ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek)
>     = SHA3-256(DS || ss_ec || ss_pq || epk || ct || viewing_pk_ec || ek)               32 B
> ```
>
> `schemeId` 3 uses `DS = "pq-stealth/hybrid-payment/v1"` (28 bytes) and output `ss` (Section 2.4).
>
> 1. `ss_ec` MUST be the 32-byte x-coordinate alone.
> 2. `epk` and `viewing_pk_ec` MUST be their 33-byte compressed encodings.
> `ct` MUST be the 1568-byte ML-KEM ciphertext as announced,
> and `ek` the 1568-byte encapsulation key as registered.
> 3. The input order MUST be exactly as shown,
> with `DS` first,
> and the output MUST be the full 32-byte digest.
>
> Every field has a fixed length, so plain concatenation encodes the inputs unambiguously.

| Spec clause | Lean | Status |
| --- | --- | --- |
| `hybrid_combine` is SHA3-256 of the seven fields in the order shown, `DS` first | `Erc8441/Erc8441Concrete.lean:348 hybridCombine` | definitional |
| the typed combiner of the model is SHA3-256 of the same seven-field string | `Erc8441/HybridCombineLink.lean:106 concreteCombine_eq`; `Erc8441/HybridCombineLink.lean:88 combineInput` | proved |
| `DS = "pq-stealth/hybrid-payment/v1"`, 28 bytes | `Erc8441/Erc8441Concrete.lean:68 domainSeparator_bytes_length`; `Erc8441/Scheme3Secp256k1Concrete.lean:64 erc8441Ds` | proved |
| `ss_ec` is the 32-byte x-coordinate alone | `Erc8441/Scheme3Secp256k1Concrete.lean:46 secp256k1Packers1024`; `Erc8441/Scheme3Secp256k1Concrete.lean:40 xCoordBytes` | definitional |
| `epk` and `viewing_pk_ec` enter as 33-byte compressed encodings | `Erc8441/Scheme3Secp256k1Concrete.lean:46 secp256k1Packers1024`; `Erc8441/Secp256k1Codec.lean:169 compressPoint` | definitional |
| `ct` and `ek` enter as 1568 bytes each (fixed-width packers) | `Erc8441/HybridCombineLink.lean:223 mlkem1024CtPacker`; `Erc8441/HybridCombineLink.lean:217 mlkem1024EkPacker` | definitional |
| on size-correct values the packed bytes are the wire bytes `u ‖ v` and `t̂ ‖ ρ`, 1568 bytes each | `Erc8441/Scheme3Bytes.lean:228 vecToByteArray_mlkem1024CtPacker`; `Erc8441/Scheme3Bytes.lean:215 vecToByteArray_mlkem1024EkPacker`; `Erc8441/Scheme3Bytes.lean:137 ctBytes_size`; `Erc8441/Scheme3Bytes.lean:133 ekBytes_size` | proved |
| `ct` as announced, `ek` as registered: the byte scanner hashes the raw `epk` and `ct` bytes of the announcement and the recipient's own `viewing_pk_ec` and `ek` | `Erc8441/Scheme3Bytes.lean:543 scanSecret` | definitional |
| what the byte scanner hashes is the typed combiner's input for the decoded values (under `hp`, `hord`; size-correct `ek`, `ct`) | `Erc8441/Scheme3BytesGame.lean:196 scanSecret_eq_concreteCombine` | proved |
| the output is the full 32-byte digest | `Erc8441/Erc8441Concrete.lean:440 hybridCombine_length` | proved |
| plain concatenation is unambiguous: with the first six fields of fixed length, the string determines all seven | `Erc8441/HybridCombineInj.lean:28 hybridCombine_preimage_injective` | proved |
| the same for the typed inputs, on size-correct ML-KEM values (under `hp`) | `Erc8441/HybridCombineLink.lean:112 combineInput_injective`; `Erc8441/Scheme3Secp256k1Concrete.lean:54 secp256k1Packers1024_injOn`; `Erc8441/Scheme3BytesGame.lean:553 erc8441CombinerPreimage_injOn`; `Erc8441/Scheme3BytesGame.lean:241 decoded_combineInput_injective` | proved |
| V3-05 (the six parts in order after `DS`) (native) | `Erc8441/Erc8441WireVectors.lean:194 v305_domain_separator_first` | fixture |
| V3-06 (the combiner on the row's values; generation of `ct` and `ss_pq` excluded) (native) | `Erc8441/MLKEM1024ReferenceChecks.lean:46 v306_mlkem1024Reference_combiner` | fixture |
| V3-06a (`ct` bound), V3-06b (`viewing_pk_ec` bound), V3-07 (`epk` bound, same `x`) (native) | `Erc8441/Erc8441WireVectors.lean:202 v306a_ct_bound`; `Erc8441/Erc8441WireVectors.lean:211 v306b_viewing_pk_bound`; `Erc8441/Erc8441WireVectors.lean:220 v307_epk_bound` | fixture |
| the SP 800-227 `KeyCombineCCA_H` mapping and the three departures from it | — | not covered |
| with the hash a random oracle, the hybrid is IND-CCA if either component KEM is | — | not covered |
| the six inputs are bound when the combiner is a random oracle on typed six-tuples: two distinct tuples collide with probability at most `(q + 2)² / (2·\|K\|)` | `Hybrid/CombinerCollision.lean:267 combiner_collision_le` | modelled |
| SHA3-256 as one random oracle on bytes gives the same output distribution as the typed combiner oracle, for computations whose typed queries are size-correct (under `hp`) | `Erc8441/Scheme3BytesGame.lean:700 erc8441_combiner_bytesRO_evalDistEq_typedRO` | modelled |

`hybridCombine_preimage_injective` is the ERC's unambiguity claim for a caller that supplies
fields of the fixed lengths; `hybridCombine` itself takes arbitrary byte arrays and checks no
length. The lengths come from the packers' vector types and from the scanner's entry checks. The
ML-KEM packers pad and truncate to 1568 bytes, so the typed statement holds on size-correct keys
and ciphertexts only: every combiner preimage is also the preimage of a size-correct query
(`Erc8441/Scheme3BytesGame.lean:531 exists_mem_erc8441CombinerDomain_preimage_eq`), so a typed
query of another size collides with one. Injectivity of the preimage says nothing about
collisions of SHA3-256, and nothing shows SHA3-256 is a random oracle. The IND-CCA sentence is
not formalised; the active-security result that exists is hybrid ANO-CCA with a random-oracle
combiner on typed tuples (`Hybrid/CCAHybridBound.lean:1880 hybrid_ANO_CCA_Advantage_le`,
`lean/docs/active-security/cca-hybrid-statement.md`), conditional on unbounded ML-KEM-1024
terms. The standard-model unlinkability theorems hold for every `combine` and use no property
of this one. All five combiner fixture rows are `native_decide`.

## §2.1 Keys and seeds
> Key generation takes a 128-byte seed and MUST be deterministic:
> i.e., the same seed MUST produce the same three outputs.
>
> ```
> seed     = spending_seed(32) || viewing_ec_seed(32) || kem_seed(64)
> kem_seed = d(32) || z(32)
> ```
>
> An implementation MUST reject a seed of any other length rather than pad or truncate it.

> It MUST be a valid scalar, and key generation MUST fail otherwise.

> The three components MUST be generated independently of one another.

> In particular, a wallet MUST NOT use the spending key as the viewing key.

> Key generation MUST fail if `spending_seed` equals `viewing_ec_seed`, `d`, or `z`.

> | output | contents | size | disposition |
> |---|---|---|---|
> | meta-address | `spending_pk || viewing_pk_ec || ek` | 1634 B | published via ERC-6538 (Section 2.2) |
> | master key | `spending_sk` | 32 B | never leaves the owner |
> | tracking key | `viewing_ec || d || z` | 96 B | MAY be delegated to a scanning service |
>
> Here `spending_pk = spending_sk·G` and `viewing_pk_ec = viewing_ec·G`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the seed is `spending_seed(32) ‖ viewing_ec_seed(32) ‖ d(32) ‖ z(32)` | `Erc8441/Scheme3Bytes.lean:400 seedSplit`; `Erc8441/Scheme3Bytes.lean:382 Scheme3Seeds` | definitional |
| key generation is deterministic (the seed split is a function; the map from a seed to the three outputs is not defined) | `Erc8441/Scheme3Bytes.lean:400 seedSplit` | definitional |
| MUST reject a seed of any length other than 128: an accepted seed has 128 bytes | `Erc8441/Scheme3Bytes.lean:418 seedSplit_eq_ok` | proved |
| V3-01 (128 bytes accepted; 96 and 127 bytes rejected) | `Erc8441/Erc8441WireVectors.lean:92 v301_seed_length` | fixture |
| `spending_seed` and `viewing_ec_seed` MUST be valid scalars: an accepted seed has both in `[1, n − 1]` | `Erc8441/Scheme3Bytes.lean:418 seedSplit_eq_ok` | proved |
| V3-10 (`spending_seed` `0` and `n`, `viewing_ec_seed` `0` rejected; `n − 1` accepted) | `Erc8441/Erc8441WireVectors.lean:115 v310_scalar_ranges` | fixture |
| `kem_seed = d ‖ z`, returned as the two 32-byte ML-KEM seeds | `Erc8441/Scheme3Bytes.lean:400 seedSplit` | definitional |
| `(ek, dk) = ML-KEM.KeyGen_internal(d, z)` | `MLKEM/MLKEM.lean:239 mlkem1024KEM` | modelled |
| the three components are generated independently | `Scheme/Scheme3.lean:92 scheme3HybridKEM`; `Hybrid/HybridKEM/Parallel.lean:82 KEM.parallel`; `Erc8441/Secp256k1KEM.lean:141 secp256k1KEM` | modelled |
| each component comes from a CSPRNG or from a PRF with independent outputs | — | not covered |
| MUST NOT use the spending key as the viewing key; MUST fail if `spending_seed` equals `viewing_ec_seed`, `d` or `z` | `Erc8441/Scheme3Bytes.lean:400 seedSplit` | definitional |
| V3-02 (each of the three equalities rejected) and V3-02a (no equal component: accepted) | `Erc8441/Erc8441WireVectors.lean:99 v302_equal_component`; `Erc8441/Erc8441WireVectors.lean:109 v302a_accepted` | fixture |
| the meta-address is `spending_pk ‖ viewing_pk_ec ‖ ek`, 1634 bytes for a size-correct `ek` | `Erc8441/Scheme3Bytes.lean:243 encodeMetaAddress`; `Erc8441/Scheme3Bytes.lean:305 encodeMetaAddress_size` | proved |
| key generation of the model yields a meta-address whose encoding decodes back (hence 1634 bytes) | `Erc8441/Scheme3BytesGame.lean:382 decodeMetaAddress_keygen_erc8441` | modelled |
| the master key (32 bytes), the tracking key `viewing_ec ‖ d ‖ z` (96 bytes), `spending_pk` and `viewing_pk_ec`, on V3-09 (secp256k1 parts) | `Erc8441/Erc8441WireVectors.lean:125 v309_secp256k1_keys` | fixture |
| `ek` of V3-09 and the ML-KEM parts of V3-01 and V3-02a | — | not covered |
| the tracking key carries no spending secret | `Scheme/Scheme3.lean:41 Scheme3TrackingKey` | definitional |
| `spending_pk = spending_sk·G` and `viewing_pk_ec = viewing_ec·G` | `Erc8441/Secp256k1KEM.lean:141 secp256k1KEM`; `Erc8441/AddressBlinding.lean:278 spendingPubOfScalar` | modelled |
| `spending_sk·G = spending_pk` on V3-16 | `Erc8441/Secp256k1CodecVectors.lean:199 v316_key_pairs` | fixture |
| dispositions (published via ERC-6538; never leaves the owner; MAY be delegated) | — | not covered |

No Lean function maps a 128-byte seed to the three outputs. `seedSplit` stops at four typed
components; ML-KEM key generation is not executable; the two points are computed from a seed
only inside the V3-09 row. `seedSplit_eq_ok` gives the length and the two scalar ranges. That an
accepted seed has pairwise distinct components as §2.1 requires is not a theorem: the equality
rejection is read off the definition and checked on V3-02. `seedSplit` tests equality before the
scalar ranges, the reference implementation's order, which the ERC does not fix. The model's key
generation draws the spending public key from a generator, then a uniform nonzero viewing scalar
and uniform ML-KEM seeds, each independently of the others, so independence is a property of the
model, not a check on a wallet. Nothing links `seedSplit` to that key generation: the
standard-model capstones take the spending-key generator as a parameter with the hypothesis
`Erc8441/AddressBlinding.lean:271 HonestSpendingKeys`, and the public-key maps of both legs as
parameters. The model's tracking key holds the expanded ML-KEM decapsulation key, not `d ‖ z`.

## §2.2 Meta-address encoding
> ```
> meta = spending_pk(33) || viewing_pk_ec(33) || ek(1568)                       1634 B
> ```
>
> A decoder MUST reject any length other than 1634 bytes.
> In ERC-5564's text form, a meta-address is `st:eth:0x` followed by the 3268 hex digits of `meta`.
> The string does not carry the `schemeId`, so a parser MUST NOT read it as two `schemeId` 1 keys;
> its length tells the two forms apart.
>
> Before the meta-address is used for anything,
> the decoder MUST check that both 33-byte fields carry tag `0x02` or `0x03`
> and decode to points on secp256k1.
> It MUST NOT accept other SEC1 forms.
> `ek` MUST pass FIPS 203's encapsulation input check (§7.2) before its first use.

| Spec clause | Lean | Status |
| --- | --- | --- |
| layout `spending_pk(33) ‖ viewing_pk_ec(33) ‖ ek(1568)` | `Erc8441/Scheme3Bytes.lean:243 encodeMetaAddress`; `Erc8441/Scheme3Bytes.lean:249 decodeMetaAddress` | definitional |
| a decoder MUST reject any length other than 1634 bytes | `Erc8441/Scheme3Bytes.lean:299 decodeMetaAddress_size` | proved |
| V3-11 (1633 and 1635 bytes rejected; 1634 bytes decode, split 33 / 33 / 1568 and re-encode) (native) | `Erc8441/Erc8441WireVectors.lean:146 v311_meta_length` | fixture |
| the text form `st:eth:0x` followed by 3268 hex digits | — | not covered |
| a parser MUST NOT read the string as two `schemeId` 1 keys; the length tells the forms apart | — | not covered |
| both 33-byte fields carry tag `0x02` or `0x03` and decode to curve points; no other SEC1 form is accepted: the decoder accepts exactly the encodings of two non-identity points and a size-correct key (under `hp`) | `Erc8441/Scheme3Bytes.lean:327 decodeMetaAddress_eq_some_iff`; `Erc8441/Scheme3Bytes.lean:99 decodePoint_eq_some_iff` | proved |
| whatever the decoder accepts re-encodes to the input (no hypothesis) | `Erc8441/Scheme3Bytes.lean:294 encodeMetaAddress_of_decode`; `Erc8441/Scheme3Bytes.lean:273 decodeMetaAddress_sound` | proved |
| V3-03 (a `0x05` tag is rejected) | `Erc8441/Erc8441WireVectors.lean:140 v303_meta_rejected`; `Erc8441/Secp256k1CodecVectors.lean:70 v303_points` | fixture |
| V3-12 (a 33-byte non-point is rejected; the valid key is accepted) (native for the meta-address row) | `Erc8441/Erc8441WireVectors.lean:159 v312_meta_point`; `Erc8441/Secp256k1CodecVectors.lean:58 v312_nonpoint_rejected`; `Erc8441/Secp256k1CodecVectors.lean:64 v312_valid_accepted` | fixture |
| the checks run before the meta-address is used: the byte-game sender announces only to bytes that decode | `Erc8441/Scheme3BytesGame.lean:342 StealthScheme.onBytes` | modelled |
| the FIPS 203 §7.2 check on `ek`, as a function (its length part is the decoder's 1568-byte split) | `Erc8441/Scheme3Bytes.lean:341 ekCheck` | definitional |
| a key from key generation passes the check | `Erc8441/Scheme3Bytes.lean:344 ekCheck_keygenInternal` | modelled |
| V3-19 (the `ek` of ACVP tcId 156 fails the check, that of tcId 158 passes) (native) | `Erc8441/Erc8441WireVectors.lean:166 v319_ek_check` | fixture |
| `ek` MUST pass the check before its first use | — | not covered |

`decodeMetaAddress_eq_some_iff` gives the accepted set exactly, and its condition on `ek` is a
size only (`t̂` of 1536 bytes). The decoder does not run `ekCheck`, and nothing else in Lean
applies it before use: not `decodeMetaAddress`, not the `onBytes` sender, not the model's
ML-KEM encapsulation. A decoded key can fail the check (V3-19's first key decodes and fails it),
so "MUST pass before its first use" is not enforced anywhere; this is the README's
"the byte sender does not apply `ekCheck`". `ekCheck` is VCVio's canonical-encoding test on
`t̂`; that it is the §7.2 modulus check rests on reading it and on V3-19's two values, and the
fixture's stated reason for the failure is not replayed. "Tag `0x02` or `0x03`" is a consequence
of the acceptance set, not a separately worded theorem. The typed meta-address can hold the
identity as a point; only decoded values are known not to. The text form and the comparison
with a `schemeId` 1 meta-address have no Lean counterpart.

## §2.3 Registration and scheme selection
> A recipient MUST register the encoded meta-address with ERC-6538 `registerKeys(3, meta)`.
>
> A recipient MAY register under several `schemeId`s.
> A scanner MUST process each announcement only under the rules of the `schemeId` it carries,
> with the recipient's keys for that `schemeId`.
> A recipient who clears a `schemeId` (below) SHOULD keep scanning it for payments made before the change.
>
> A sender that implements `schemeId` 3 and finds the recipient registered under it
> MUST use `schemeId` 3, even if the recipient is also registered under another scheme such as `schemeId` 1.
> A recipient who wants post-quantum announcement privacy SHOULD register only `schemeId` 3.
> They SHOULD clear an existing `schemeId` 1 entry by registering an empty value under it,
> and a sender MUST treat an empty entry as unregistered.

| Spec clause | Lean | Status |
| --- | --- | --- |
| a recipient MUST register with ERC-6538 `registerKeys(3, meta)` | — | not covered |
| a recipient MAY register under several `schemeId`s | — | not covered |
| a scanner processes an announcement only under the rules of the `schemeId` it carries: the scheme-3 scanner returns `notScheme3` for every other `schemeId`, whatever the bytes | `Erc8441/Scheme3Bytes.lean:588 scanBytes_of_schemeId_ne` | proved |
| an announcement that decodes as scheme 3 carries `schemeId` 3 | `Erc8441/Scheme3BytesGame.lean:220 decodeAnnouncement_sound` | proved |
| with the recipient's keys for that `schemeId` (the scanner takes the scheme-3 meta-address and tracking secrets as arguments) | `Erc8441/Scheme3Bytes.lean:570 scanBytes` | definitional |
| a recipient who clears a `schemeId` SHOULD keep scanning it | — | not covered |
| a sender that finds the recipient registered under `schemeId` 3 MUST use it | — | not covered |
| SHOULD register only `schemeId` 3; SHOULD clear a `schemeId` 1 entry with an empty value | — | not covered |
| a sender MUST treat an empty entry as unregistered | — | not covered |

There is no registry, no `schemeId` 1 and no choice between schemes in Lean.
`scanBytes_of_schemeId_ne` says the scheme-3 scanner does nothing with another scheme's
announcement and never infers the scheme from a length; it does not say that some other scanner
handles that announcement or that a wallet runs one scanner per registered scheme. The Lean
sender always writes `schemeId` 3 (`Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement`), which is
not the selection rule. The nearest fact to "empty means unregistered" is about scheme 3's own
entry: an empty value does not decode (`decodeMetaAddress_size`) and the byte-game sender makes
no announcement to bytes that do not decode. Downgrade to `schemeId` 1 is outside every
statement.

## §2.4 Sender
> Each announcement needs a fresh ephemeral scalar `esk` and fresh encapsulation randomness.

> A sender MUST draw this randomness from a cryptographically secure random number generator.
> For `esk` it draws 32 bytes, and if they are not a valid scalar, discards them and draws again.
> For the encapsulation it calls `ML-KEM.Encaps(ek)`,
> whose randomness FIPS 203 §3.3 requires to come from an approved random bit generator (RBG)
> with a security strength of at least 256 bits for ML-KEM-1024.
> If `H(ss)` below fails (Section 1), the sender discards both and draws again.
>
> The sender then computes:
>
> ```
> epk         = SEC1-compressed(esk·G)                                          33 B
> ss_ec       = ECDH(esk, viewing_pk_ec).x                                      32 B
> (ct, ss_pq) = ML-KEM-1024.Encaps(ek)                                 1568 B / 32 B
> ss          = hybrid_combine("pq-stealth/hybrid-payment/v1",
>                              ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek)        32 B
> stealth_pk  = spending_pk + H(ss)·G                                    (Section 1)
> address     = keccak256(uncompressed(stealth_pk)[1..65])[12..32]              20 B
> ```
>
> It calls ERC-5564 `announce(3, address, epk || ct, view_tag(ss))` (Section 3)
> and pays `address`.
> The `stealthAddress` argument MUST be `address`,
> because scanners compare against it.
> The sender MAY append ERC-5564's token metadata after the view tag.
> The sender learns `stealth_pk` but not `stealth_sk`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| a fresh `esk` per announcement: every encapsulation samples a new uniform nonzero scalar | `Erc8441/Secp256k1KEM.lean:141 secp256k1KEM`; `Erc8441/Secp256k1KEM.lean:108 nonzeroScalar`; `Erc8441/Secp256k1KEM.lean:115 nonzeroScalar_ne_zero` | modelled |
| fresh encapsulation randomness per announcement: every encapsulation samples a new uniform message | `MLKEM/MLKEM.lean:239 mlkem1024KEM` | modelled |
| consequences of reuse (a repeated `epk` links announcements; a repeated `ss` merges payments) | — | not covered |
| randomness MUST come from a CSPRNG; the RBG strength FIPS 203 §3.3 requires | — | not covered |
| `esk`: draw 32 bytes, discard them unless a valid scalar, draw again (the model has the loop's output law, uniform on nonzero scalars, not the loop) | `Erc8441/Secp256k1KEM.lean:108 nonzeroScalar` | modelled |
| if `H(ss)` fails the sender discards both and draws again: retry of the whole hybrid encapsulation, at most `fuel + 1` attempts | `Erc8441/OffsetRetry.lean:73 retryEncaps`; `Erc8441/OffsetRetry.lean:80 KEM.withRetry` | modelled |
| the same as an unbounded redraw: one encapsulation conditioned on a valid offset; it never outputs an invalid one; the bounded retry converges to it | `Erc8441/OffsetSampler.lean:125 ercEncapsMeasure`; `Erc8441/OffsetSampler.lean:131 ercEncapsMeasure_invalid`; `Erc8441/OffsetSampler.lean:271 retry_tendsto_erc` | modelled |
| the same with every hash a random oracle | `Erc8441/Scheme3ROM.lean:199 romAnnounce` | modelled |
| `epk = SEC1-compressed(esk·G)`, 33 bytes | `Erc8441/Secp256k1KEM.lean:141 secp256k1KEM`; `Erc8441/Scheme3Bytes.lean:440 encodeEphemeralPubKey` | modelled |
| `epk` is never the identity | `Erc8441/Secp256k1KEM.lean:127 smul_generator_ne_zero` | modelled |
| `ss_ec = ECDH(esk, viewing_pk_ec).x`, 32 bytes | `Erc8441/Scheme3Secp256k1Concrete.lean:84 erc8441Hybrid1024`; `Erc8441/Scheme3Secp256k1Concrete.lean:40 xCoordBytes` | modelled |
| the recipient's `ECDH(viewing_ec, epk).x` is the sender's `ss_ec` | `Erc8441/Secp256k1KEM.lean:178 secp256k1KEM_correctOnSupport` | modelled |
| `ss_ec` on V3-04, through the model's own `xCoordBytes` | `Erc8441/Secp256k1CodecVectors.lean:279 v304_xCoordBytes` | fixture |
| `(ct, ss_pq) = ML-KEM-1024.Encaps(ek)`, with `ct` size-correct | `MLKEM/MLKEM.lean:239 mlkem1024KEM`; `Erc8441/HybridCombineLink.lean:286 encapsInternal_mlkem1024_mem` | modelled |
| `ss = hybrid_combine(DS, ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek)` | `Erc8441/Scheme3Secp256k1Concrete.lean:84 erc8441Hybrid1024`; `Erc8441/HybridCombineLink.lean:94 concreteCombine` | modelled |
| `stealth_pk` and `address` (with the total offset, `0` where `H(ss)` fails) | `Erc8441/Scheme3Secp256k1Concrete.lean:71 erc8441StealthAddress` | modelled |
| `address` on V3-16, through the model's own `erc8441StealthAddress` | `Erc8441/Secp256k1CodecVectors.lean:237 v316_erc8441StealthAddress` | fixture |
| the announcement is `(epk, ct)`, `view_tag(ss)` and `address` | `Scheme/Scheme3.lean:430 StealthScheme.scheme3`; `Scheme/Scheme3.lean:81 scheme3Aux`; `KEM/KEMAnonymity/StealthScheme.lean:57 StealthScheme.ofKEMFull` | modelled |
| it goes on the wire as `announce(3, address, epk ‖ ct, view_tag(ss))` | `Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement`; `Erc8441/Scheme3BytesGame.lean:342 StealthScheme.onBytes` | modelled |
| the wire form of an announcement decodes back to it (non-identity `epk`, size-correct `ct`, one-byte tag, 20-byte address; under `hp`) | `Erc8441/Scheme3Bytes.lean:481 decodeAnnouncement_encodeAnnouncement` | proved |
| the `stealthAddress` argument MUST be `address` | `Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement` | definitional |
| the sender MAY append token metadata after the view tag | — | not covered |
| the sender learns `stealth_pk` but not `stealth_sk` | — | not covered |

The sender exists only as a typed probabilistic program (`StealthScheme.scheme3` over
`erc8441Hybrid1024`, with the retry) and its wire wrapper `onBytes`. ML-KEM encapsulation is not
executable, so there is no byte-level sender to run, no sender row is proved at the byte level,
and the only sender-side fixtures are the secp256k1 and address components (V3-04, V3-16). The
strongest statements about this sender are conditional unlinkability bounds
(`Erc8441/Scheme3Secp256k1Concrete.lean:105 erc8441_scheme3_mlkem1024_unlinkAdvantage_le`,
`Erc8441/Scheme3BytesGame.lean:408 erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le`,
`Erc8441/OffsetSampler.lean:581 erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le`): they
leave two `sharedSecretHiding` terms, two `blindingAdvantage` terms, the ML-KEM idealization
hypotheses and `2 · pBad` unbounded. The random-oracle bound
(`Erc8441/Scheme3ROMUnlink.lean:901 erc8441_scheme3_rom_unlinkAdvantage_le`) is for a different
game in a different model and keeps ML-KEM-1024 terms open. None of them says anything about
reused randomness or a weak generator: the model's randomness is ideal uniform sampling, and
freshness is how the program is written, not a theorem. The bounded retry publishes its last
attempt at offset `0` when every attempt fails, which the ERC never does; the sampler is a
measure, not a program; the attempt count is modelled
(`Erc8441/OffsetSampler.lean:434 retryEncapsCount`) and the time one attempt takes is not. The
`onBytes` sender does not apply `ekCheck` and never appends token metadata.

## §2.5 Scanner
> ```
> epk   <- ephemeralPubKey[0..33]
> ct    <- ephemeralPubKey[33..1601]
> ss_ec <- ECDH(viewing_ec, epk).x
> ss_pq <- ML-KEM-1024.Decaps(dk, ct)                       dk expanded from (d, z)
> ss    <- hybrid_combine("pq-stealth/hybrid-payment/v1",
>                         ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek)
> if view_tag(ss) != metadata[0]:                 skip
> stealth_pk <- spending_pk + H(ss)·G
> if address(stealth_pk) != stealthAddress:       skip
> match (stealthAddress, ss)
> ```

> The combiner takes `viewing_pk_ec` and `ek` from the registered meta-address.
> Before scanning, a scanner SHOULD recompute `viewing_ec·G` and `ek` from the tracking key
> and compare them with the registered values.

> The `dk` MUST correspond to the full pair `(d, z)`, since `ek` alone does not bind `z`.

> The address comparison decides correctness of matching.
> The one-byte view tag only lets a scanner skip the offset,
> the point arithmetic and the address hash for 255 of 256 foreign announcements.
> For well-formed inputs, decapsulation returns a 32-byte value even for an unintended ciphertext,
> so a scanner MUST NOT treat that output alone as a match.

> Every `schemeId` 3 announcement therefore costs a scanner
> at least one ECDH and one ML-KEM-1024 decapsulation,
> and there is no cheaper prefilter (see also Rationale).

> `announce()` is permissionless, so anyone can replay a real announcement.
> A scanner SHOULD deduplicate matches by stealth address.

| Spec clause | Lean | Status |
| --- | --- | --- |
| `epk <- ephemeralPubKey[0..33]`, `ct <- ephemeralPubKey[33..1601]` | `Erc8441/Scheme3Bytes.lean:570 scanBytes` (extracts `0 33` and `33 1601`) | definitional |
| the split inverts the sender's `epk ‖ ct` for an affine `epk` and a size-correct ciphertext | `Erc8441/Scheme3Bytes.lean:472 extract_ephemeralPubKey`; `Erc8441/Scheme3Bytes.lean:481 decodeAnnouncement_encodeAnnouncement`; `Erc8441/Scheme3BytesGame.lean:220 decodeAnnouncement_sound` | proved |
| `ss_ec <- ECDH(viewing_ec, epk).x`: the scanner's coordinate arithmetic is the 32-byte `x` of `viewing_ec • epk` in Mathlib's group | `Erc8441/Scheme3Bytes.lean:543 scanSecret`; `Erc8441/Scheme3BytesGame.lean:127 toXY_zmod_smul`; `Erc8441/Scheme3BytesGame.lean:196 scanSecret_eq_concreteCombine` | proved |
| `ss_ec` on V3-04 | `Erc8441/Secp256k1CodecVectors.lean:217 v304_ecdh`; `Erc8441/Secp256k1CodecVectors.lean:279 v304_xCoordBytes` (kernel) | fixture |
| `ss_pq <- ML-KEM-1024.Decaps(dk, ct)`, `dk` expanded from `(d, z)` | parameter `decapsPq` of `Erc8441/Scheme3Bytes.lean:570 scanBytes`; instantiated by `Erc8441/Scheme3BytesGame.lean:55 mlkem1024DecapsInternal` in the bridge | modelled |
| `ss <- hybrid_combine(DS, ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek)` over the raw `epk` and `ct` bytes: the hashed bytes are the typed combiner's preimage | `Erc8441/Scheme3BytesGame.lean:196 scanSecret_eq_concreteCombine` | proved |
| the combiner takes `viewing_pk_ec` and `ek` from the registered meta-address | `Erc8441/Scheme3Bytes.lean:543 scanSecret` (reads `metaAddr.viewingPub`, `metaAddr.encapsulationKey`); typed model `Erc8441/Scheme3ROM.lean:221 romScan` | definitional |
| replacing `viewing_pk_ec` changes `ss` (V3-06b) | `Erc8441/Erc8441WireVectors.lean:211 v306b_viewing_pk_bound` (native) | fixture |
| scanner SHOULD recompute `viewing_ec·G` and `ek` from the tracking key and compare | — | not covered |
| scanner MAY reuse `viewing_pk_ec`, `ek` and the expanded `dk` | — | not covered |
| `ek` alone does not bind `z` | `MLKEM/UnintendedKeyMLKEM.lean:375 keygenInternal_fst_congr` | proved |
| `dk` MUST correspond to the full pair `(d, z)` | — | not covered |
| `if view_tag(ss) != metadata[0]: skip` | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` (outcome `.skipTag`) | definitional |
| only `metadata[0]` is read | `Erc8441/Scheme3Bytes.lean:631 scanBytes_metadata_congr` | proved |
| `stealth_pk <- spending_pk + H(ss)·G`: the scanner's coordinate sum is Mathlib's `S + t • G` | `Erc8441/Scheme3BytesGame.lean:139 addC_mulC_generator` | proved |
| `if address(stealth_pk) != stealthAddress: skip` | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` (outcome `.skipAddress`) | definitional |
| the address comparison decides: after the entry checks the outcome is `matched` exactly when the tag is the derived one, `H(ss)` is valid, the stealth point is not the identity and its address is the announced one | `Erc8441/Scheme3BytesGame.lean:153 scanFromSecret_eq_matched_iff` | proved |
| byte scanner against the typed model: on the wire encoding of a typed announcement, `matched` iff the typed scheme-3 scan finds `k` with the announced tag and address, the offset of `k` is valid and the stealth point is not the identity | `Erc8441/Scheme3BytesGame.lean:269 scanBytes_encodeAnnouncement_eq_matched_iff` | proved |
| typed ERC scanner (skips invalid offsets) at the ERC byte functions; its verdict is "the stage is `matched`" | `Erc8441/ScannerErc.lean:399 erc8441Scheme3Erc`; `Erc8441/ScannerTiming.lean:613 scan_erc8441Scheme3Erc_eq_stage` | modelled |
| `match (stealthAddress, ss)`: the scanner returns `ss` | — | not covered |
| the view tag passes for 1 of 256 foreign announcements | `Erc8441/Scheme3ROMDetection.lean:155 prEvent_tag_eq`, used by `Erc8441/Scheme3ROMDetection.lean:416 prEvent_romScan_le` | modelled |
| decapsulation returns a value even for an unintended ciphertext (implicit rejection) | `MLKEM/MLKEM.lean:358 mlkem1024_decaps_total`; `Erc8441/CCAHybridMLKEM1024.lean:173 mlkem1024KEM_decapsFn` | modelled |
| a decapsulation output alone is not a match: whatever `decapsPq` returns, `matched` needs the tag, the offset and the address | `Erc8441/Scheme3BytesGame.lean:153 scanFromSecret_eq_matched_iff` | proved |
| V3-14: an implicit-rejection `ss_pq` with a wrong tag is `skipTag`; with the derived tag `matched` | `Erc8441/Erc8441WireVectors.lean:263 v314_tag_mismatch_is_skip` (native; `ss_pq` supplied) | fixture |
| V3-17: with the tag matching, the honest address is `matched`, another `skipAddress` | `Erc8441/Erc8441WireVectors.lean:275 v317_address_decides` (native; `ss_pq` supplied) | fixture |
| a foreign honest announcement is accepted with small probability (random-oracle hashes) | `Erc8441/Scheme3ROMDetection.lean:546 erc8441_scheme3_rom_falsePositiveRate_le`; `Erc8441/Secp256k1KeyCollision.lean:164 erc8441_scheme3_rom_falsePositiveRate_le_sec2` | modelled |
| the same with the concrete hashes: bounded by unestimated SPR-CCA, SSMT-CCA and auxiliary-collision terms | `Scheme/DetectionSoundness.lean:257 scheme3_falsePositiveRate_le`; `Erc8441/ScannerErc.lean:415 falsePositiveRate_erc8441Scheme3Erc_le` | modelled |
| FIPS 203 mismatch estimate `2^(-174.8)` | — (see 5.6) | not covered |
| ECDH and decapsulation come before the tag test | order of `Erc8441/Scheme3Bytes.lean:570 scanBytes` (`scanSecret`, then `scanFromSecret`); typed stages `Erc8441/ScannerTiming.lean:68 ScanStage`, `Erc8441/ScannerTiming.lean:105 scheme3ScanStageComp` | definitional |
| "at least" one ECDH and one decapsulation; no cheaper prefilter | — | not covered |
| replayed announcements; SHOULD deduplicate matches by stealth address | — | not covered |

The strongest statement is `scanBytes_encodeAnnouncement_eq_matched_iff`. It covers the wire
encoding of a typed announcement only, not arbitrary bytes, and it assumes that the registered
`viewing_pk_ec` and `ek` are those of the tracking key (`hview`, `hek`); no theorem derives these
from honest key generation, which is exactly the comparison the ERC asks the scanner to make and
Lean does not. Decapsulation in it is VCVio's `Decaps_internal` on a typed key: it is never run,
and no step expands `dk` from `(d, z)`. The fixture rows V3-14 and V3-17 supply `ss_pq`, are
`native_decide`, and do not replay that the scanner derives the fixture's `expect.ss`. The byte
scanner returns an outcome and no `ss`; `skipAddress` merges an identity stealth point with an
address mismatch; the typed ERC scanner `erc8441Scheme3Erc` has no identity-point skip. A zero
`viewingSk` is accepted and hashes 32 zero bytes where the reference raises. The "255 of 256"
figure and the false-positive bound hold with every hash a random oracle and for an honest
announcement to another honest recipient; nothing bounds announcements crafted by an active
sender without the SPR-CCA and SSMT-CCA terms. The cost claim is reflected only in the order of
the definition; there is no lower bound and no deduplication. Details:
`lean/docs/proofs/erc8441-byte-layer-link.md`, `lean/docs/proofs/erc-sender-scanner-timing.md`,
`lean/docs/proofs/rom-passive-closure.md`.

## §2.6 Recipient
> ```
> stealth_sk = (spending_sk + H(ss)) mod n
> ```
>
> Before using or returning the key, the recipient MUST check that
> `address(stealth_sk·G)` equals the announced `stealthAddress`.

> A one-time key and its `ss` together give the master spending key:
> `spending_sk = (stealth_sk - H(ss)) mod n`.
> Implementations MUST NOT disclose both for the same payment.

| Spec clause | Lean | Status |
| --- | --- | --- |
| `stealth_sk = (spending_sk + H(ss)) mod n` as a function of the recipient | — | not covered |
| on V3-16, `(spending_sk + H(ss)) mod n` is the fixture's `stealth_sk` and `stealth_sk·G` has the coordinates of `stealth_pk`, for the main and the `near_n` key | `Erc8441/Secp256k1CodecVectors.lean:153 v316_key_pairs_coords` (kernel) | fixture |
| on V3-16, `stealth_sk·G = stealth_pk` and `spending_sk·G = spending_pk` in Mathlib's group law | `Erc8441/Secp256k1CodecVectors.lean:199 v316_key_pairs` | fixture |
| on V3-16, `spending_pk + H(ss)·G = stealth_pk` | `Erc8441/Secp256k1CodecVectors.lean:182 v316_stealth_pk` | fixture |
| on V3-13 and V3-16, that `stealth_pk` has the fixture's address, also through the capstone's own address function | `Erc8441/Secp256k1CodecVectors.lean:114 v313_address`; `Erc8441/Secp256k1CodecVectors.lean:237 v316_erc8441StealthAddress` | fixture |
| recipient MUST check `address(stealth_sk·G) = stealthAddress` before using or returning the key | — | not covered |
| `spending_sk = (stealth_sk - H(ss)) mod n` | — | not covered |
| implementations MUST NOT disclose a one-time key and its `ss` for the same payment | — | not covered |
| the scanner's inputs carry no spending secret | signature of `Erc8441/Scheme3Bytes.lean:570 scanBytes`; `Scheme/Scheme3.lean:41 Scheme3TrackingKey` | definitional |

The strongest statements are the kernel-checked V3-16 rows: one vector, two key pairs. There is no
Lean definition of the stealth secret key and no general theorem that
`(spending_sk + H(ss))·G = spending_pk + H(ss)·G` is the recipient's key pair; that identity is
used only inside the unlinkability proofs (`Erc8441/AddressBlinding.lean:307
secp256k1_blinding_hides_spendingKey`), not stated for the recipient. No declaration performs the
address check, and no game gives an adversary a one-time key, an `ss`, or both, so the
"never disclose both" rule and the delegated-scanner consequence have no Lean counterpart.

## §2.7 Errors and skips
> | condition | behaviour |
> |---|---|
> | `schemeId` other than 3 | not processed under this scheme's rules (Section 2.3) |
> | `ephemeralPubKey` not 1601 bytes, or `metadata` empty | skip |
> | `epk` not a valid compressed point | skip |
> | view tag mismatch | skip |
> | `H(ss)` fails its range check (Section 1) | skip |
> | announced `stealthAddress` differs from the derived address | skip |
> | keygen seed not 128 bytes | error, at key generation |
> | `spending_seed` or `viewing_ec_seed` not a valid scalar | error, at key generation |
> | `spending_seed` equal to `viewing_ec_seed`, `d` or `z` | error, at key generation |
> | meta-address not 1634 bytes, or either point invalid | error, at decoding |
> | `ek` fails FIPS 203's encapsulation input check | error, at encapsulation |
> | `viewingKey`, `spendingPubKey` or `spendingKey` malformed (Section 2.8) | error |

The scanner outcomes are the constructors of `Erc8441/Scheme3Bytes.lean:496 ScanOutcome`
(`notScheme3`, `skipEntry`, `skipTag`, `skipOffset`, `skipAddress`, `matched`); the key-generation
errors are those of `Erc8441/Scheme3Bytes.lean:370 KeygenError`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| 1. `schemeId` other than 3: not processed, whatever the bytes | `Erc8441/Scheme3Bytes.lean:588 scanBytes_of_schemeId_ne` (outcome `notScheme3`, before any parsing) | proved |
| 2. `ephemeralPubKey` not 1601 bytes, or `metadata` empty: skip | `Erc8441/Scheme3Bytes.lean:613 scanBytes_eq_skipEntry_iff` with `Erc8441/Scheme3Bytes.lean:596 entryOk` | proved |
| 2, on V3-15 (33, 1600, 1602 bytes; empty metadata; 1 and 57 metadata bytes pass), for every recipient | `Erc8441/Erc8441WireVectors.lean:295 v315_entry_checks` (kernel); `Erc8441/Erc8441WireVectors.lean:306 v315_skip_at_entry` | fixture |
| 3. `epk` not a valid compressed point: skip | `Erc8441/Scheme3Bytes.lean:613 scanBytes_eq_skipEntry_iff`; acceptance set of the point decoder `Erc8441/Scheme3Bytes.lean:99 decodePoint_eq_some_iff` | proved |
| 3, on V3-18 (tags `0x05`, `0x04`, `0x00`; `x = 5`; `x = p + 1`), for every recipient | `Erc8441/Erc8441WireVectors.lean:325 v318_entry_checks` (kernel); `Erc8441/Erc8441WireVectors.lean:337 v318_skip_at_entry`; `Erc8441/Secp256k1CodecVectors.lean:80 v318_epk` | fixture |
| 4. view tag mismatch: skip | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` (outcome `skipTag`); typed stage `tagMismatch` of `Erc8441/ScannerTiming.lean:94 scheme3ScanStage` | definitional |
| 4, on V3-14 | `Erc8441/Erc8441WireVectors.lean:263 v314_tag_mismatch_is_skip` (native; `ss_pq` supplied) | fixture |
| 5. `H(ss)` fails its range check: skip | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` (outcome `skipOffset`, from `Erc8441/Erc8441Concrete.lean:464 offsetScalar`) | definitional |
| 5, in the typed model: the ERC scanner rejects a secret whose offset is invalid | `Erc8441/ScannerErc.lean:301 StealthScheme.scheme3Erc`; `Erc8441/ScannerErc.lean:399 erc8441Scheme3Erc` (`valid := offsetValid vecToByteArray`); `Erc8441/Scheme3ROM.lean:221 romScan` | modelled |
| 6. announced `stealthAddress` differs from the derived address: skip | `Erc8441/Scheme3Bytes.lean:552 scanFromSecret` (outcome `skipAddress`) | definitional |
| 6, on V3-17 | `Erc8441/Erc8441WireVectors.lean:275 v317_address_decides` (native; `ss_pq` supplied) | fixture |
| 4–6 together: none of the three skips applies exactly when the outcome is `matched` | `Erc8441/Scheme3BytesGame.lean:153 scanFromSecret_eq_matched_iff`; `Erc8441/Scheme3Bytes.lean:601 scanFromSecret_ne_skipEntry` | proved |
| 7. keygen seed not 128 bytes: error | `Erc8441/Scheme3Bytes.lean:400 seedSplit` (error `seedLength`); accepted seeds have 128 bytes: `Erc8441/Scheme3Bytes.lean:418 seedSplit_eq_ok` | proved |
| 7, on V3-01 (96 and 127 bytes rejected, 128 accepted) | `Erc8441/Erc8441WireVectors.lean:92 v301_seed_length` (kernel) | fixture |
| 8. `spending_seed` or `viewing_ec_seed` not a valid scalar: error | `Erc8441/Scheme3Bytes.lean:400 seedSplit` (errors `spendingScalar`, `viewingScalar`, through `Erc8441/Scheme3Bytes.lean:353 offsetOfBase`); accepted secrets are positive and below `n`: `Erc8441/Scheme3Bytes.lean:418 seedSplit_eq_ok` | proved |
| 8, on V3-10 (`0` and `n` rejected, `n - 1` accepted) | `Erc8441/Erc8441WireVectors.lean:115 v310_scalar_ranges` (kernel) | fixture |
| 9. `spending_seed` equal to `viewing_ec_seed`, `d` or `z`: error | `Erc8441/Scheme3Bytes.lean:400 seedSplit` (error `equalComponent`) | definitional |
| 9, on V3-02 and V3-02a | `Erc8441/Erc8441WireVectors.lean:99 v302_equal_component`; `Erc8441/Erc8441WireVectors.lean:109 v302a_accepted` (kernel) | fixture |
| 10. meta-address not 1634 bytes, or either point invalid: rejected at decoding | `Erc8441/Scheme3Bytes.lean:249 decodeMetaAddress`; `Erc8441/Scheme3Bytes.lean:299 decodeMetaAddress_size`; exact acceptance set `Erc8441/Scheme3Bytes.lean:327 decodeMetaAddress_eq_some_iff` | proved |
| 10, on V3-03, V3-11, V3-12 | `Erc8441/Erc8441WireVectors.lean:140 v303_meta_rejected` (kernel); `Erc8441/Erc8441WireVectors.lean:146 v311_meta_length` (native); `Erc8441/Erc8441WireVectors.lean:159 v312_meta_point` (native) | fixture |
| 11. the FIPS 203 §7.2 check on `ek` as a function | `Erc8441/Scheme3Bytes.lean:341 ekCheck` | definitional |
| 11, honestly generated keys pass | `Erc8441/Scheme3Bytes.lean:344 ekCheck_keygenInternal` | proved |
| 11, on V3-19 (`false` on ACVP tcId 156, `true` on tcId 158) | `Erc8441/Erc8441WireVectors.lean:166 v319_ek_check` (native) | fixture |
| 11, a failing `ek` is an error at encapsulation | — | not covered |
| 12. `viewingKey`, `spendingPubKey` or `spendingKey` malformed: error | — | not covered |

The strongest statements are the three characterisations `scanBytes_eq_skipEntry_iff`,
`scanFromSecret_eq_matched_iff` and `decodeMetaAddress_eq_some_iff`. They do not say which skip a
given announcement gets beyond the entry stage: `skipTag`, `skipOffset` and `skipAddress` are fixed
by the definition and have no theorem of their own, and no fixture reaches `skipOffset` (no `ss`
with an out-of-range digest is known; V1-03 and V1-04 exercise `offsetOfBase` alone). Outcomes are
per stage, not per cause: rows 2 and 3 are both `skipEntry`, and `skipAddress` also covers an
identity stealth point. The entry check additionally requires a 20-byte `stealthAddress`, which is
not a row of the ERC table. For row 9 no theorem states that an accepted seed has a
`spending_seed` different from the other three components. `seedSplit` only splits the seed: it
does not run `ML-KEM.KeyGen_internal(d, z)`, and it tests equal components before scalar ranges,
as the reference implementation does. `decodeMetaAddress` returns `none` without a cause and does
not apply `ekCheck`; nothing else applies it either (the byte sender
`Erc8441/Scheme3BytesGame.lean:342 StealthScheme.onBytes` decodes the meta-address and
encapsulates), so row 11's error behaviour is absent. The ERC's "skip, not error" distinction is
met only in the sense that `scanBytes` is a total function. The native rows (V3-11, V3-12, V3-14,
V3-17, V3-19) are among the `native_decide` rows the README lists under "Evidence limits".

## §2.8 ERC-5564 methods
> - `generateStealthAddress(stealthMetaAddress)` implements Section 2.4 and returns `address`,
>   `epk || ct` as `ephemeralPubKey`, and `view_tag(ss)` as `viewTag`.
>   `stealthMetaAddress` is the 1634-byte `meta` of Section 2.2.
> - `checkStealthAddress(stealthAddress, ephemeralPubKey, viewingKey, spendingPubKey)` derives the payment secret
>   and compares the derived address with `stealthAddress` (Section 2.5).
>   For well-formed caller keys, it returns `false` for malformed `ephemeralPubKey`,
>   an invalid offset or stealth public key, or an address mismatch.
>   It receives neither `schemeId` nor `metadata`; a scanner checks those separately.
> - `computeStealthKey(stealthAddress, ephemeralPubKey, viewingKey, spendingKey)` implements Section 2.6.
> - `viewingKey` is the 96-byte tracking key, from which `viewing_pk_ec` and `ek` are recomputed.

> `checkStealthAddress` and `computeStealthKey` fail, rather than return `false`,
> when `viewingKey` is not 96 bytes or its `viewing_ec` is not a valid scalar,
> when `spendingPubKey` is not a valid compressed point (Section 2.2),
> or when `spendingKey` is not a valid scalar.

> `computeStealthKey` MUST fail rather than return a key
> when `ephemeralPubKey` is malformed
> or when `address(stealth_sk·G)` differs from `stealthAddress`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the three methods with ERC-5564's signatures | — | not covered |
| `generateStealthAddress`: from the 1634-byte `meta`, an announcement carrying `address`, `epk ‖ ct` and the view tag | byte sender of `Erc8441/Scheme3BytesGame.lean:342 StealthScheme.onBytes` (decode, typed `announce`, `Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement`); typed sender `Scheme/Scheme3.lean:451 scheme3_announce` | modelled |
| `stealthMetaAddress` is the 1634-byte `meta`: honestly generated meta-addresses decode back from their bytes, for a spending-key generator that avoids the identity | `Erc8441/Scheme3BytesGame.lean:382 decodeMetaAddress_keygen_erc8441`; `Erc8441/Scheme3Bytes.lean:299 decodeMetaAddress_size` | proved |
| `ct` is carried in `ephemeralPubKey` | `Erc8441/Scheme3Bytes.lean:440 encodeEphemeralPubKey`; `Erc8441/Scheme3Bytes.lean:468 encodeEphemeralPubKey_size`; `Erc8441/Scheme3Bytes.lean:472 extract_ephemeralPubKey` | proved |
| `checkStealthAddress` as a method: no `schemeId`, no `metadata`, no view-tag test | — | not covered |
| the conditions under which it returns `false` (malformed `ephemeralPubKey`, invalid offset, invalid stealth public key, address mismatch), as they appear in the scanner, which also tests `schemeId` and the tag | `Erc8441/Scheme3Bytes.lean:613 scanBytes_eq_skipEntry_iff`; `Erc8441/Scheme3BytesGame.lean:153 scanFromSecret_eq_matched_iff` | proved |
| `computeStealthKey` implements Section 2.6 | — (V3-16 arithmetic only, see part 2) | not covered |
| `viewingKey` is `viewing_ec ‖ d ‖ z` and `viewing_pk_ec = viewing_ec·G`: on V3-09, from the 128-byte seed | `Erc8441/Erc8441WireVectors.lean:125 v309_secp256k1_keys` (kernel) | fixture |
| a 96-byte `viewingKey` decoder; `ek` recomputed from `(d, z)` | — | not covered |
| the two methods fail, rather than return `false`, on a malformed `viewingKey`, `spendingPubKey` or `spendingKey` | — | not covered |
| `computeStealthKey` MUST fail on a malformed `ephemeralPubKey` or when `address(stealth_sk·G)` differs from `stealthAddress` | — | not covered |
| the wallet SHOULD compare the recomputed `viewing_pk_ec` and `ek` with the registered values before scanning | — | not covered |

Lean has no declaration with the shape of an ERC-5564 method. The nearest object to
`generateStealthAddress` is the byte sender of `StealthScheme.onBytes`, which exists to state the
unlinkability game on bytes (`Erc8441/Scheme3BytesGame.lean:363 unlinkAdvantage_onBytes_eq`): its
ML-KEM encapsulation is a distribution in the model, it does not apply `ekCheck`, and with the
fuel sender it publishes a last attempt at offset `0` where the ERC redraws. The nearest object to
`checkStealthAddress` is `scanBytes`, which takes a typed viewing scalar, a typed decapsulation
key and a decoded meta-address, not the 96-byte `viewingKey` and `spendingPubKey`, and which also
compares the view tag; so the "proved" row is a statement about the scanner, not about the
method. Nothing distinguishes "fail" from "return `false`" for the caller's own keys, and
`scanBytes` accepts a zero viewing scalar. `ek` recomputation needs ML-KEM key generation, which
Lean cannot execute.

## §3 Wire format
> Announcements use ERC-5564's `announce(schemeId, stealthAddress, ephemeralPubKey, metadata)` unchanged:
>
> | argument | value | length |
> |---|---|---|
> | `schemeId` | 3 | |
> | `stealthAddress` | `address` from Section 2.4 | 20 B |
> | `ephemeralPubKey` | `epk || ct` | exactly 1601 B |
> | `metadata` | `view_tag`, then optional ERC-5564 token metadata | at least 1 B |
>
> 1. `ephemeralPubKey` MUST be exactly `epk || ct`, in that order: `epk` in bytes 0 to 32 and
>    `ct` in bytes 33 to 1600.
> 2. The view tag MUST be the first byte of `metadata`, as ERC-5564 requires.
> 3. A sender MAY follow the view tag with the 56 bytes of token metadata ERC-5564 recommends.
>    `schemeId` 3 gives no meaning to any byte after the first.
>    A scanner MUST read only `metadata[0]`,
>    and MUST NOT skip an announcement because `metadata` is longer than one byte.
>    These bytes are not bound into `ss`,
>    so, as under `schemeId` 1, they are the sender's unauthenticated claim.
>
> A scanner MUST skip a `schemeId` 3 announcement whose `ephemeralPubKey` is not 1601 bytes
> or whose `metadata` is empty (Section 2.7).
> Meta-addresses are registered with ERC-6538 `registerKeys(3, meta)` (Section 2.3).

| Spec clause | Lean | Status |
| --- | --- | --- |
| the four arguments `schemeId`, `stealthAddress`, `ephemeralPubKey`, `metadata` | `Erc8441/Scheme3Bytes.lean:444 WireAnnouncement`; `Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement` | definitional |
| `schemeId` is 3: an announcement that decodes carries it | `Erc8441/Scheme3BytesGame.lean:220 decodeAnnouncement_sound` | proved |
| `stealthAddress` is the 20-byte `address` | `Erc8441/Secp256k1Codec.lean:58 ethAddress_size` | proved |
| `ephemeralPubKey` is `epk ‖ ct`: `epk` in bytes 0 to 32, `ct` in bytes 33 to 1600 (size-correct `ct`) | `Erc8441/Scheme3Bytes.lean:440 encodeEphemeralPubKey`; `Erc8441/Scheme3Bytes.lean:472 extract_ephemeralPubKey` | proved |
| `ephemeralPubKey` has exactly 1601 bytes (size-correct `ct`) | `Erc8441/Scheme3Bytes.lean:468 encodeEphemeralPubKey_size` | proved |
| a decoded announcement has a non-identity `epk`, a size-correct `ct`, and re-encodes to the wire `ephemeralPubKey` | `Erc8441/Scheme3BytesGame.lean:220 decodeAnnouncement_sound` | proved |
| V3-08: `epk ‖ ct` is the row's `ephemeralPubKey` (native; run through the generic fixed-width packer `scheme3EphemeralPubKeyEncode`, not `encodeEphemeralPubKey`) | `Erc8441/MLKEM1024ReferenceChecks.lean:63 v308_mlkem1024Reference_epkCt_packing` | fixture |
| the view tag is the first byte of `metadata` (the encoder writes it there; decoder and scanner read `metadata[0..1]`) | `Erc8441/Scheme3Bytes.lean:456 encodeAnnouncement`; `Erc8441/Scheme3Bytes.lean:461 decodeAnnouncement`; `Erc8441/Scheme3Bytes.lean:570 scanBytes` | definitional |
| a sender MAY follow the view tag with 56 bytes of token metadata | — | not covered |
| a scanner MUST read only `metadata[0]` and MUST NOT skip because `metadata` is longer: two nonempty `metadata` values with the same first byte give the same outcome | `Erc8441/Scheme3Bytes.lean:631 scanBytes_metadata_congr` | proved |
| V3-08a: the one-byte `metadata` and the 57-byte one give the same outcome for every recipient (the outcome itself is excluded) | `Erc8441/Erc8441WireVectors.lean:368 v308a_metadata_same_outcome`; `Erc8441/Erc8441WireVectors.lean:357 v308a_metadata_heads` | fixture |
| the later bytes are not bound into `ss` (the scanner's secret takes no `metadata`) | `Erc8441/Scheme3Bytes.lean:543 scanSecret` | definitional |
| a scanner MUST skip when `ephemeralPubKey` is not 1601 bytes or `metadata` is empty: the scan is `skipEntry` exactly when the entry checks fail | `Erc8441/Scheme3Bytes.lean:613 scanBytes_eq_skipEntry_iff`; `Erc8441/Scheme3Bytes.lean:596 entryOk` | proved |
| V3-15: 33, 1600 and 1602 bytes and empty `metadata` are skips for every recipient; 1601 bytes with 1 or 57 `metadata` bytes pass the entry stage | `Erc8441/Erc8441WireVectors.lean:306 v315_skip_at_entry`; `Erc8441/Erc8441WireVectors.lean:295 v315_entry_checks` | fixture |
| meta-addresses are registered with `registerKeys(3, meta)` | — | not covered |

`scanBytes_metadata_congr` holds for every `schemeId`, recipient and decapsulation function; it
says the outcome depends on `metadata` through its first byte only, not what the outcome is, and
V3-08a's outcome is excluded because the fixture does not give its decapsulation.
`scanBytes_eq_skipEntry_iff` characterises the skip by the whole entry test: besides the two
conditions of §3 it also fires on a `stealthAddress` that is not 20 bytes and on an `epk` that
is not a valid point, with the same outcome for all of them. The two size theorems assume a
size-correct ciphertext; for a generated one that is a fact of the model
(`encapsInternal_mlkem1024_mem`). The Lean encoder never emits bytes after the view tag, so the
sender's MAY is not exercised. The ABI encoding of the call, the `Announcement` event and the
ERC-5564 contract are not modelled, and the README states that full wire conformance is not
claimed.

## The security claims of the Abstract, Motivation and Rationale
In this part "modelled" means: the cited theorem is proved, and what it proves is a bound in the
typed probabilistic model with the terms named in the row left open. The authorities on those
terms are the README sections "Remaining" and "Not proved",
`lean/docs/proofs/rom-passive-closure.md` and `lean/docs/active-security/cca-hybrid-statement.md`.

### The observer of the announcement log cannot tell the recipient

> As long as ML-KEM-1024 holds, an adversary who later gains access to a quantum computer still cannot tell from the public announcement log who was the receiver.

| Spec clause | Lean | Status |
| --- | --- | --- |
| passive observer, every ERC hash a random oracle: the unlinkability advantage is at most two ML-KEM-1024 SPR bounds, two ML-KEM-1024 IND-CPA advantages of named reductions, `2·qC/2^256 + 2·qA/2^256` and `6·offsetBadRate` | `Erc8441/Scheme3ROMUnlink.lean:901 erc8441_scheme3_rom_unlinkAdvantage_le`; `Erc8441/Scheme3ROMUnlink.lean:1016 erc8441_scheme3_rom_unlinkAdvantage_le_sec2` | modelled |
| the game and its named reductions | `Erc8441/Scheme3ROM.lean:264 romUnlinkExp`; `Erc8441/Scheme3ROMUnlink.lean:403 romOwReduction`; `Erc8441/Scheme3ROMUnlink.lean:429 romReducedAdv` | definitional |
| the hypotheses of that bound hold together | `Erc8441/Scheme3ROMUnlink.lean:968 erc8441_scheme3_rom_hypotheses_inhabited` | proved |
| passive observer, concrete SHA3-256, SHA-256 and keccak256: bound with two `sharedSecretHiding` terms, two `blindingAdvantage` terms, the two SPR bounds and `2·pBad` | `Erc8441/Scheme3Secp256k1Concrete.lean:105 erc8441_scheme3_mlkem1024_unlinkAdvantage_le`; `Erc8441/Erc8441Sec2Closed.lean:27 erc8441_scheme3_mlkem1024_unlinkAdvantage_le_sec2` | modelled |
| the same bound when the observer sees only bytes (1634-byte meta-addresses, the wire announcement) | `Erc8441/Scheme3BytesGame.lean:408 erc8441_scheme3_mlkem1024_byteUnlinkAdvantage_le` | modelled |
| the same bound for the ERC's unbounded redraw | `Erc8441/OffsetSampler.lean:581 erc8441_scheme3_mlkem1024_ercSampler_unlinkAdvantage_le` | modelled |
| what "ML-KEM-1024 holds" is in these bounds: MLWE advantages of named reductions plus two idealization hypotheses | `Hybrid/HybridMLKEM.lean:102 mlkem1024SprBound`; `Hybrid/HybridMLKEM.lean:123 anonAdvantage_parallel_mlkem1024_le_mlwe` | modelled |
| no secp256k1 hardness term: `epk` does not depend on the recipient | `Erc8441/Secp256k1KEM.lean:169 secp256k1KEM_freeRider` | modelled |
| observer with a decapsulation oracle on the hybrid ciphertext (random-oracle combiner) | `Erc8441/CCAHybridMLKEM1024.lean:216 mlkem1024_hybrid_ANO_CCA_Advantage_le`; `Erc8441/CCAHybridMLKEM1024.lean:339 mlkem1024_hybrid_ANO_CCA_Advantage_le_sec2`; `Erc8441/Secp256k1KeyCollision.lean:185 mlkem1024_hybrid_ANO_CCA_Advantage_le_keyCollision` | modelled |
| observer with a match oracle, or with a scan-stage (timing) oracle | `Erc8441/CCAHybridMLKEM1024.lean:249 mlkem1024_hybrid_ANO_PCA_Advantage_le`; `Erc8441/CCAHybridMLKEM1024.lean:281 mlkem1024_hybrid_ANO_STAGE_Advantage_le` | modelled |
| a quantum adversary, or a quantum random oracle | — | not covered |

Closest statement: `erc8441_scheme3_rom_unlinkAdvantage_le_sec2`. It is weaker than the ERC's
sentence in four ways. Conditional terms: the ML-KEM-1024 SPR bounds (MLWE advantages and the
hypotheses `epsilonPrim`, `epsilonKeyIdeal`) and the IND-CPA advantages of `romOwReduction` are
named and not estimated; there is no KEM IND-CPA-to-MLWE bridge. Model: SHA3-256, SHA-256 and
keccak256 are one lazily sampled classical random oracle and nothing relates it to the concrete
hashes; with the concrete hashes the capstone leaves `sharedSecretHiding`, `blindingAdvantage` and
`pBad` unbounded; ML-KEM is VCVio's semantic model, not byte-exact FIPS 203. Adversary class: a
classical program with query budgets `qC`, `qA`, shown two honest meta-addresses and one
announcement, with no decapsulation or scanning oracle; not the whole registry and log, and not a
quantum computer. The only trace of the ERC's quantum argument is that the right-hand side has no
secp256k1 term. Sender: fuel-truncated in the random-oracle theorem (the unbounded sampler's law
is formalised with the concrete hashes only). The active bounds are about the ciphertext
`(epk, ct)` with the real hybrid secret revealed after the challenge; their ANO-CCA, IND-CCA and
unintended-key terms, `δ₂` and `γ` are open, and the stage oracle answers nothing about the
challenge ciphertext.

### The combiner yields an IND-CCA KEM if either component is IND-CCA

> Note that security is still kept: i.e.,
> with the hash modelled as a random oracle,
> hashing both shared secrets together with both ciphertexts yields a KEM that is indistinguishable under adaptive chosen-ciphertext attack (IND-CCA) if either component KEM is IND-CCA.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the hybrid with a random-oracle combiner over `(pk₁, pk₂, c₁, c₂, k₁, k₂)` | `Hybrid/CCAHybridSim.lean:35 hybridRO` | definitional |
| its ANO-CCA advantage is at most leg 2's ANO-CCA advantage of `reductionB` plus twice (`keyCollisionProb` + `qDpre·γ` + `δ₂` + leg 2's IND-CCA advantage of `reductionC` + `(qPre+qPost)/card K₂` + leg 2's unintended-key advantage of `reductionD`) | `Hybrid/CCAHybridBound.lean:1880 hybrid_ANO_CCA_Advantage_le`; `Hybrid/CCAHybridBound.lean:968 reductionB`; `Hybrid/CCAHybridBound.lean:1615 reductionC`; `Hybrid/CCAHybridBound.lean:976 reductionD` | modelled |
| the schemeId-3 instance, with the key-collision term at most `1/(n-1)` | `Erc8441/CCAHybridMLKEM1024.lean:216 mlkem1024_hybrid_ANO_CCA_Advantage_le`; `Erc8441/Secp256k1KeyCollision.lean:141 secp256k1KEM_keyCollisionProb_le` | modelled |
| passive: hiding of `ss` with a random-oracle combiner reduces to ML-KEM-1024 IND-CPA plus `qC/2^256` | `Erc8441/Scheme3ROMUnlink.lean:403 romOwReduction`; `Erc8441/Scheme3ROMUnlink.lean:769 prEvent_romH1HitExp_le` | modelled |
| passive, concrete SHA3-256: each `sharedSecretHiding` term is an IND-CPA advantage of the whole hybrid, not reduced further | `KEM/SharedSecretHiding.lean:190 sharedSecretHiding_eq_indCpaAdvantage` | modelled |
| a byte-level combiner oracle and the typed one give equal output distributions for size-correct typed queries | `Erc8441/Scheme3BytesGame.lean:700 erc8441_combiner_bytesRO_evalDistEq_typedRO` | proved |
| IND-CCA of the hybrid KEM | — | not covered |
| the "either" direction: security from the ECDH leg when the ML-KEM leg fails | — | not covered |

Closest statement: `hybrid_ANO_CCA_Advantage_le`. It is a theorem about anonymity of the hybrid
under chosen-ciphertext attack, not about its IND-CCA security, and no Lean theorem states that
the hybrid is IND-CCA. It uses leg 2's IND-CCA advantage as one term among several (leg 2's
ANO-CCA and unintended-key advantages, `δ₂`, `γ`), all open for ML-KEM-1024, so it is a reduction
to the ML-KEM leg only. Nothing in the repository reduces to ECDH hardness: the secp256k1 leg
enters as a ciphertext free rider, so the ERC's "either component" is covered in one direction at
most. The combiner is a classical random oracle on typed tuples; leg 2 is a standard-model
`ProbComp` KEM running its concrete hashes, so a random-oracle proof for ML-KEM cannot be
substituted; the byte combiner is related to the typed oracle only for size-correct queries; there
is no QROM statement.

### The view tag reveals nothing about `H(ss)`

> Here the tag comes from its own digest and says nothing about `H(ss)`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the tag and the offset are two digests under two domain separators | `Erc8441/Erc8441Concrete.lean:447 viewTag`; `Erc8441/Erc8441Concrete.lean:464 offsetScalar` | definitional |
| random-oracle model: a fresh tag/offset answer is an independent uniform tag and a uniform 256-bit digest | `Erc8441/Scheme3ROM.lean:100 romHashSpec` (one oracle with range `Fin 256 × Fin (2 ^ 256)`); `Erc8441/Scheme3ROMDetection.lean:122 uniformSample_auxRange` | modelled |
| random-oracle model: replacing the tag and offset of the challenge by fresh uniform values costs the observer's chance of querying that oracle at `ss`, at most `qA/2^256` | `Erc8441/Scheme3ROMUnlink.lean:483 prEvent_romG1Exp_le`; `Erc8441/Scheme3ROMUnlink.lean:805 prEvent_romH2HitExp_le` | modelled |
| concrete SHA-256: telling `(view_tag(ss), H(ss))` from `(view_tag(ss), uniform)` is the term `blindingAdvantage`, unbounded | `Erc8441/AddressBlinding.lean:102 blindingAdvantage`; `Erc8441/AddressBlinding.lean:367 secp256k1_scheme3_auxKeyIndependence_le` | modelled |
| the tag as a statement about SHA-256 | — | not covered |

Closest statement: the pair `uniformSample_auxRange` and hop H2 of the random-oracle bound. There
the independence of the tag from the offset digest is a property of the model (one oracle whose
range is a product), not a consequence of domain separation in SHA-256. With the concrete hash
the claim is exactly the open term `blindingAdvantage`; the README records that no statistical
argument can bound it for a fixed hash. Nothing states the ERC's comparison with schemeId 1 (the
tag "does not shorten the offset digest") as a bit count.

### Why the view tag comes after the KEM

> A view tag derived from `ss_ec` alone would let scanners skip the decapsulation for 255 of 256 announcements.
> But a quantum adversary can compute `ss_ec` for every registered viewing key,
> so such a tag would let it rule out about 255 of 256 candidate recipients for each announcement,
> which is enough to deanonymise.
> A tag derived from `ss` is visible only to someone who can decapsulate.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the tag is a function of the hybrid `ss`, computed after both legs | `Erc8441/Scheme3Secp256k1Concrete.lean:67 erc8441ViewTag`; `Scheme/Scheme3.lean:81 scheme3Aux`; stage order `Erc8441/ScannerTiming.lean:94 scheme3ScanStage` | definitional |
| with the tag derived from `ss`, the passive bound has ML-KEM-1024 terms and no secp256k1 term | `Erc8441/Scheme3ROMUnlink.lean:901 erc8441_scheme3_rom_unlinkAdvantage_le` | modelled |
| what the stage a scan stops at reveals is bounded by ANO-CCA of a named embedding | `Erc8441/ScannerTiming.lean:338 ANO_STAGE_Advantage_eq_ANO_CCA`; `Erc8441/CCAHybridMLKEM1024.lean:281 mlkem1024_hybrid_ANO_STAGE_Advantage_le` | modelled |
| a tag derived from `ss_ec` alone is linkable by an adversary who computes `ss_ec` | — | not covered |

Closest statement: the random-oracle unlinkability bound, read as "the observer learns the tag
only through ML-KEM-1024 terms". The ERC's argument is a comparison with a design that Lean does
not model, against an adversary (one that computes discrete logarithms) that Lean does not model.
The support is indirect: no term of the bound depends on secp256k1, in a classical random-oracle
model, for a passive observer. The stage-oracle result is under data-independent primitives and
masks every query on the challenge ciphertext
(`lean/docs/proofs/erc-sender-scanner-timing.md`).

### The offset is uniform

> Failing instead avoids this and keeps the offset uniform.
> Upon failure, the sender can draw fresh randomness and gets a new `ss`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| a range check, never a reduction mod `n` | `Erc8441/Erc8441Concrete.lean:464 offsetScalar`; `Erc8441/Scheme3Bytes.lean:353 offsetOfBase` | definitional |
| `offsetScalar` is that range check on the SHA-256 base | `Erc8441/Scheme3Bytes.lean:358 offsetScalar_eq_offsetOfBase` | proved |
| on V1-03, V1-04, V1-05: bases `0` and `n` fail, `n - 1` is accepted | `Erc8441/Erc8441WireVectors.lean:76 v103_base_zero_rejected`; `Erc8441/Erc8441WireVectors.lean:80 v104_base_n_rejected`; `Erc8441/Erc8441WireVectors.lean:84 v105_base_n_minus_one_accepted` (kernel) | fixture |
| a uniform 256-bit digest fails with probability exactly `(2^256 - n + 1)/2^256` | `Erc8441/OffsetDigest.lean:89 prEvent_uniform_offsetBad`; `Erc8441/OffsetDigest.lean:85 offsetBadRate` | proved |
| random-oracle model: one sender attempt fails with exactly that probability | `Erc8441/Scheme3ROMUnlink.lean:233 prEvent_romAttempt_offsetBad` | modelled |
| random-oracle model: the offset of a uniform digest (with `0` on failure) is within `2·offsetBadRate` of a uniform scalar | `Erc8441/Scheme3ROMUnlink.lean:534 measureETVDist_romG2Exp_le` | modelled |
| a uniform offset hides the spending key (translation invariance) | `Erc8441/AddressBlinding.lean:307 secp256k1_blinding_hides_spendingKey`; `Erc8441/Scheme3ROMUnlink.lean:555 romG3Exp_evalDistEq_romG4Exp` | modelled |
| random-oracle model: one attempt's stealth point is the identity with probability at most `2^-256` | `Erc8441/Scheme3ROMDetection.lean:575 romStealthPoint_eq_zero_prob_le` | modelled |
| concrete SHA-256: the failure probability is a hypothesis `pBad`; retrying costs `2·pBad` | `Erc8441/OffsetRetry.lean:268 unlinkAdvantage_withRetry_le`; `Erc8441/OffsetRetry.lean:90 rejectBound_one` | modelled |
| uniformity of `H(ss)` for SHA-256 on honest secrets | — | not covered |

Closest statement: hop H3, `measureETVDist_romG2Exp_le`. It is a distance to the uniform scalar on
all of `ZMod n` for a digest that is a random-oracle answer, at cost `2·offsetBadRate` per branch;
it is not the statement "an accepted offset is uniform on `[1, n-1]`", and it says nothing about
SHA-256. With the concrete hash the only proved value of `pBad` is `1`, where the bound is
trivial. The model's fuel-truncated sender publishes its last attempt at offset `0` when every
attempt fails, which is the linking announcement the ERC's rule exists to prevent; the bound
charges for it, and the ERC scanner model rejects it. `offsetBadRate` is exact, but no theorem
compares it with the ERC's "below 2^-127".

### FIPS 203's mismatch estimate

> For honestly generated keys and ciphertexts,
> FIPS 203, Section 3.2, Table 1,
> estimates ML-KEM-1024's shared-secret mismatch probability at `2^(-174.8)`.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the value `2^(-174.8)` | — | not covered |
| the failure probability as a hypothesis `δ₂` of the active bound | `Hybrid/CCAHybridSim.lean:65 CorrectnessError`, consumed by `Erc8441/CCAHybridMLKEM1024.lean:216 mlkem1024_hybrid_ANO_CCA_Advantage_le` | modelled |
| the failure probability as a hypothesis `δ` of completeness: a recipient misses its own announcement with probability at most `δ` (model scanner) or `δ + pBad` (ERC scanner) | `Hybrid/DeltaCompleteness.lean:33 DeltaCorrect`; `Scheme/Scheme3.lean:471 scheme3_completeWithin`; `Erc8441/ScannerErc.lean:457 erc8441Scheme3Erc_completeWithin`; `Erc8441/MLKEM1024ReferenceChecks.lean:25 completeWithin_of_mlkem1024Reference` | modelled |
| the hybrid fails with probability at most `δ₁ + δ₂`, and the ECDH leg never fails | `Hybrid/DeltaCompleteness.lean:317 parallel_deltaCorrect`; `Erc8441/Secp256k1KEM.lean:178 secp256k1KEM_correctOnSupport` | modelled |
| these hypotheses are satisfiable, at the value `1` | `Hybrid/DeltaCompleteness.lean:37 deltaCorrect_one`; `Erc8441/ScannerErc.lean:182 deltaCorrect_rejectBound_inhabited`; `Erc8441/CCAHybridMLKEM1024.lean:325 mlkem1024_hybrid_ANO_CCA_hypotheses_inhabited` | proved |

The FIPS figure appears nowhere in Lean. ML-KEM-1024's failure probability is a hypothesis
(`DeltaCorrect δ`, `CorrectnessError δ₂`) of every theorem that needs it, and the only value at
which those hypotheses are shown to hold is `1`, where each conclusion is trivial. The README row
"ML-KEM-1024 failure" states the same: no concrete decapsulation-failure value.

### Other claims in the same passages

> The ECDH half yields no protection against a quantum adversary
> but a hedge for the extreme case
> where ML-KEM-1024, or an implementation of it, is broken classically.
> In such case, the payment secret still has the protection `schemeId` 1 has today.

> Combining it with ECDH means that recovering `ss` needs both secrets,
> so `ss` is at least as hard to recover as the harder of the two.

| Spec clause | Lean | Status |
| --- | --- | --- |
| the ECDH hedge: protection from secp256k1 alone if ML-KEM-1024 is broken | — | not covered |
| recovering `ss` needs both secrets | — | not covered |
| schemeId 1 announcements are linkable, retroactively, by whoever computes discrete logarithms | — | not covered |
| the scheme protects the announcement layer only; spending stays secp256k1 ECDSA | — | not covered |
| ML-KEM-1024 as the category 5 parameter set and its margin (Why ML-KEM-1024) | — | not covered |
| `1601 = 33 + 1568` and `1634 = 33 + 33 + 1568` (Abstract table) | `Erc8441/Erc8441Concrete.lean:489 announcement_payload_length`; `Erc8441/Erc8441Concrete.lean:486 meta_length` | proved |

No Lean statement uses a hardness assumption on secp256k1, so the hedge and the "harder of the
two" claim have no counterpart: every bound in the repository is a reduction to ML-KEM-1024 terms
with the ECDH leg as a free rider. Spending, ECDSA and schemeId 1 are outside the development.
The two size rows are arithmetic identities, not statements about an encoder.

## Spec text with no Lean counterpart
- Section 2.5's "MAY reuse" permission, the dedup recommendation and the cost lower bound are
  operational or complexity statements with no Lean object.
- Section 2.6 and Section 2.8 beyond the V3-16 arithmetic: no recipient function, no ERC-5564
  method wrapper, no 96-byte tracking-key decoder, no fail-versus-`false` distinction.
- Section 2.7 row 12 and the "error, at encapsulation" half of row 11.
- The Motivation's ECDH hedge, the "harder of the two" sentence of "Why a hybrid", "Why ML-KEM-1024"
  and "Why these hash functions": no Lean statement.
