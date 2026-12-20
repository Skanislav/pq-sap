# ERC-8441 Scheme 3 / ML-KEM-1024 reference profile (PR #25)

This isolated harness replays the frozen reference profile at merge
`9e9b3bd615f5ef73c672b1e6d24b58856c314853`. It is not the currently
published ERC draft profile (ML-KEM-768). The exact fixture provenance and
SHA-256 digests are in `data/HASHES.txt`; ACVP source revision is
`c719d09ba78c58c8a2083f0967c23fafb2e088bc`.

## Run

```sh
python run_vectors.py
python run_vectors.py --row V3-01 --row V3-20
python -m unittest -v test_profile
```

The full runner covers the frozen 30-row inventory only. It does not claim
coverage of all 167 NIST cases. `--row` can be repeated; requested order is
preserved, and unknown or duplicate IDs fail with exit 2 before fixture access.

## Scope

The active profile uses 128-byte input seeds; 1634-byte meta-addresses;
1601-byte `ephemeralPubKey` values; and ML-KEM-1024 EK, expanded DK, and
ciphertext sizes 1568, 3168, and 1568 bytes. The local harness claims only
byte-level agreement with the listed pinned vectors and the behavior exercised
by those rows. Fixture execution is not a security proof. Historical 768
vectors are not loaded or used as fallback. CCA claims are out of scope.

V3-20 uses the five seed-format cases (tcIds 85, 88, 90, 93, 98) from
FIPS 203-tr1 group 5 and checks their complete payment path. See the pinned
fixture manifest for upstream licensing and source details.
