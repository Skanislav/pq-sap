/*
 * C API of libpqstealth_ffi.so: the executable ERC-8441 schemeId-3 byte layer of
 * lean/PqStealth/, compiled through Lean's C backend. See PqStealth/Ffi/Exports.lean for the
 * wrapped definitions. The library is a test oracle, not a production implementation.
 *
 * Calling rules:
 *  - call pqs_init() first; it is idempotent;
 *  - all calls must come from the thread that called pqs_init();
 *  - initialising the Lean runtime may install Lean's own SIGSEGV handler;
 *  - ML-KEM is not executed: the caller supplies ek, ct and ss_pq.
 *
 * Every function but pqs_init returns PQS_OK with exactly the documented payload bytes written to
 * `out`, a positive status from the Lean model with `out` untouched, or a negative PQS_ERR_*.
 */
#ifndef PQSTEALTH_FFI_H
#define PQSTEALTH_FFI_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define PQS_API __attribute__((visibility("default")))

#define PQS_OK 0
#define PQS_REJECTED 1                 /* an Option-valued definition returned none */
#define PQS_ARGUMENT 100               /* an argument is outside the definition's argument type */
#define PQS_ERR_NOT_INITIALISED (-1)
#define PQS_ERR_BUFFER_TOO_SMALL (-2)
#define PQS_ERR_INIT_FAILED (-3)
#define PQS_ERR_INTERNAL (-4)

/* pqs_seed_split */
#define PQS_KEYGEN_SEED_LENGTH 1
#define PQS_KEYGEN_EQUAL_COMPONENT 2
#define PQS_KEYGEN_SPENDING_SCALAR 3
#define PQS_KEYGEN_VIEWING_SCALAR 4
/* pqs_generate_stealth_address, pqs_check_stealth_address, pqs_compute_stealth_key */
#define PQS_METHOD_VIEWING_KEY_SIZE 1
#define PQS_METHOD_VIEWING_SCALAR 2
#define PQS_METHOD_SPENDING_PUB_KEY 3
#define PQS_METHOD_SPENDING_SCALAR 4
#define PQS_METHOD_META_ADDRESS 5
#define PQS_METHOD_EK_REJECTED 6
#define PQS_METHOD_EPHEMERAL_SCALAR 7
#define PQS_METHOD_OFFSET_FAILED 8
#define PQS_METHOD_STEALTH_POINT 9
#define PQS_METHOD_EPHEMERAL_PUB_KEY 10
#define PQS_METHOD_ADDRESS_MISMATCH 11
/* pqs_scan payload byte */
#define PQS_SCAN_NOT_SCHEME3 0
#define PQS_SCAN_SKIP_ENTRY 1
#define PQS_SCAN_SKIP_TAG 2
#define PQS_SCAN_SKIP_OFFSET 3
#define PQS_SCAN_SKIP_ADDRESS 4
#define PQS_SCAN_MATCHED 5

#define PQS_HASH_BYTES 32
#define PQS_SCALAR_BYTES 32
#define PQS_POINT_BYTES 33
#define PQS_ADDRESS_BYTES 20
#define PQS_EK_BYTES 1568
#define PQS_CT_BYTES 1568
#define PQS_META_ADDRESS_BYTES 1634
#define PQS_EPHEMERAL_PUB_KEY_BYTES 1601
#define PQS_VIEWING_KEY_BYTES 96
#define PQS_SEED_BYTES 128
#define PQS_GENERATE_OUT_BYTES 1622    /* address 20, ephemeralPubKey 1601, view tag 1 */

PQS_API int pqs_init(void);

/* SHA-256. Payload: PQS_HASH_BYTES. */
PQS_API int pqs_sha256(const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_cap);

/* Decodes a compressed point and re-encodes it. Payload: PQS_POINT_BYTES. */
PQS_API int pqs_decode_point(const uint8_t *point, size_t point_len, uint8_t *out,
                             size_t out_cap);

/* Public key of a PQS_SCALAR_BYTES big-endian scalar. Payload: PQS_POINT_BYTES. */
PQS_API int pqs_public_key(const uint8_t *scalar, size_t scalar_len, uint8_t *out,
                           size_t out_cap);

/* Ethereum address of a compressed point. Payload: PQS_ADDRESS_BYTES. */
PQS_API int pqs_eth_address(const uint8_t *point, size_t point_len, uint8_t *out,
                            size_t out_cap);

/* Decodes a meta-address and re-encodes it. Payload: PQS_META_ADDRESS_BYTES. */
PQS_API int pqs_decode_meta_address(const uint8_t *meta_bytes, size_t meta_bytes_len,
                                    uint8_t *out, size_t out_cap);

/* FIPS 203 modulus check of a PQS_EK_BYTES key. Payload: 1 byte, 0 or 1. */
PQS_API int pqs_ek_check(const uint8_t *ek, size_t ek_len, uint8_t *out, size_t out_cap);

/* Splits a seed. Payload: PQS_SEED_BYTES, spending_sk, viewing_sk, d, z. */
PQS_API int pqs_seed_split(const uint8_t *seed, size_t seed_len, uint8_t *out, size_t out_cap);

/* The hybrid combiner under the ERC-8441 domain separator. Payload: PQS_HASH_BYTES. */
PQS_API int pqs_hybrid_combine(const uint8_t *ss_ec, size_t ss_ec_len, const uint8_t *ss_pq,
                               size_t ss_pq_len, const uint8_t *epk, size_t epk_len,
                               const uint8_t *ct, size_t ct_len, const uint8_t *viewing_pk_ec,
                               size_t viewing_pk_ec_len, const uint8_t *ek, size_t ek_len,
                               uint8_t *out, size_t out_cap);

/* The view tag of a shared secret. Payload: 1 byte. */
PQS_API int pqs_view_tag(const uint8_t *ss, size_t ss_len, uint8_t *out, size_t out_cap);

/* The offset scalar of a shared secret. Payload: PQS_SCALAR_BYTES. */
PQS_API int pqs_offset_scalar(const uint8_t *ss, size_t ss_len, uint8_t *out, size_t out_cap);

/* generateStealthAddress with a caller-supplied encapsulation. Payload: PQS_GENERATE_OUT_BYTES. */
PQS_API int pqs_generate_stealth_address(const uint8_t *meta_bytes, size_t meta_bytes_len,
                                         const uint8_t *esk, size_t esk_len, const uint8_t *ct,
                                         size_t ct_len, const uint8_t *ss_pq, size_t ss_pq_len,
                                         uint8_t *out, size_t out_cap);

/* checkStealthAddress with a caller-supplied ek and decapsulation. Payload: 1 byte, 0 or 1. */
PQS_API int pqs_check_stealth_address(const uint8_t *stealth_address, size_t stealth_address_len,
                                      const uint8_t *ephemeral_pub_key,
                                      size_t ephemeral_pub_key_len, const uint8_t *viewing_key,
                                      size_t viewing_key_len, const uint8_t *spending_pub_key,
                                      size_t spending_pub_key_len, const uint8_t *ek,
                                      size_t ek_len, const uint8_t *ss_pq, size_t ss_pq_len,
                                      uint8_t *out, size_t out_cap);

/* computeStealthKey with a caller-supplied ek and decapsulation. Payload: PQS_SCALAR_BYTES. */
PQS_API int pqs_compute_stealth_key(const uint8_t *stealth_address, size_t stealth_address_len,
                                    const uint8_t *ephemeral_pub_key,
                                    size_t ephemeral_pub_key_len, const uint8_t *viewing_key,
                                    size_t viewing_key_len, const uint8_t *spending_key,
                                    size_t spending_key_len, const uint8_t *ek, size_t ek_len,
                                    const uint8_t *ss_pq, size_t ss_pq_len, uint8_t *out,
                                    size_t out_cap);

/* The byte scanner. The recipient's own keys are checked whatever scheme_id is: PQS_REJECTED when
 * meta_bytes does not decode, PQS_ARGUMENT when viewing_sk is not below the group order. A zero
 * viewing_sk is not rejected. Payload: 1 byte, PQS_SCAN_*. */
PQS_API int pqs_scan(const uint8_t *viewing_sk, size_t viewing_sk_len, const uint8_t *meta_bytes,
                     size_t meta_bytes_len, uint64_t scheme_id, const uint8_t *stealth_address,
                     size_t stealth_address_len, const uint8_t *ephemeral_pub_key,
                     size_t ephemeral_pub_key_len, const uint8_t *metadata, size_t metadata_len,
                     const uint8_t *ss_pq, size_t ss_pq_len, uint8_t *out, size_t out_cap);

#ifdef __cplusplus
}
#endif

#endif /* PQSTEALTH_FFI_H */
