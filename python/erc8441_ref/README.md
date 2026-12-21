# erc8441_ref — second implementation conformance harness (python)

Independent reference implementation of **ERC-8441 schemeId 3** (ML-KEM-768
and secp256k1). The runner covers 29 published vector IDs and uses NIST ACVP
fixtures for KEM behavior. Its check count includes separate positive controls
and a local point-at-infinity regression; the secp256k1 self-test is reported
separately.

## Run

```sh
cd python/erc8441_ref
../.venv/bin/python run_vectors.py
```

## What the checks cover

- Keygen: 128-byte seed, scalar/length/equality validation, determinism
  against ACVP keygen tcId 26's `(d, z)` (V3-01/02/02a/09/10).
- Meta-address decoding: 1250 B, both points on secp256k1, tag 0x02/0x03
  only (V3-03/11/12).
- Combiner: `SHA3-256(DS ‖ ss_ec ‖ ss_pq ‖ epk ‖ ct ‖ viewing_pk_ec ‖ ek)`,
  DS first, every input bound (V3-05/06/06a/06b/07). `kyber_py` also
  reproduces NIST's ACVP encapsulation-26 `(k, c)` from the same `(ek, m)`
  (V3-06a internal check).
- ECDH: x-coordinate-only, identical on both sides (V3-04).
- Announcement wire: `epk ‖ ct` = 1121 B and view tag = metadata[0]
  (V3-08/08a); Lean replays V3-08's complete published `ephemeralPubKey`
  bytes through the concrete `Scheme3Wire` encoder.
- Scan: entry-point shape checks are skips, never errors; bad epk points
  skip at entry; view-tag mismatch skips but records ss/derived tag; wrong
  announced address skips; honest announcement matches to the derived
  address (V3-08a/14/14b/15/17/18). ACVP decapsulation rows (tcId 86/88,
  including implicit-rejection modified-ciphertext cases) drive the KEM
  side via the expanded-dk form with the FIPS 203 layout
  (`ek = dk[1152:2336]`, `K = SHA3-256(ek) = dk[2336:2368]`).
- Offset: `H(ss) = SHA256("pq-stealth/offset/v1" ‖ ss)`, big-endian, with
  the fail-not-reduce range check 0 < H < n (V1-01..05, section-1).
- View tag: `SHA256("pq-stealth/view-tag/v1" ‖ ss)[0]`, 1 byte (V1-07).
- Stealth key pair: `stealth_pk = spending_pk + H(ss)·G`, `stealth_sk =
  (spending_sk + H(ss)) mod n`, near-n spending keys included, and the
  pair self-consistency `stealth_sk·G = stealth_pk` (V3-16).
- Address: keccak of the uncompressed stealth point minus the 0x04 prefix,
  last 20 bytes, with EIP-55 checksum (V3-13).
- Encapsulation-key validation: the invalid fixture key is rejected and the
  valid fixture key produces an announcement (V3-19).

Matching these fixture expectations is evidence of interoperability for the
covered cases, not a proof of full ERC conformance.

Self-test: the pure-Python secp256k1 is cross-checked against coincurve
(libsecp256k1), including the observation that libsecp's
`ecdh` = SHA-256 over the 33-byte compressed shared point (SP 800-56A
compressed OtherInput). Probes that document intermediate derivations are
kept under `probes/`.
