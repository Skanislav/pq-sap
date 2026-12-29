/*
 * Smoke test of libpqstealth_ffi.so, run by scripts/build_ffi.sh. No libc calls. The exit status
 * is the number of the first failed check, 0 when all pass.
 */
#include "pqstealth_ffi.h"

static const uint8_t abc[3] = {'a', 'b', 'c'};

/* SHA-256("abc") */
static const uint8_t abc_digest[PQS_HASH_BYTES] = {
    0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22,
    0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00,
    0x15, 0xad};

static const uint8_t zeros[PQS_META_ADDRESS_BYTES];

static uint8_t out[PQS_META_ADDRESS_BYTES];

int main(void) {
  if (pqs_sha256(abc, sizeof abc, out, PQS_HASH_BYTES) != PQS_ERR_NOT_INITIALISED) return 1;
  if (pqs_init() != PQS_OK) return 2;
  if (pqs_init() != PQS_OK) return 3;
  if (pqs_sha256(abc, sizeof abc, out, PQS_HASH_BYTES - 1) != PQS_ERR_BUFFER_TOO_SMALL) return 4;
  if (pqs_sha256(abc, sizeof abc, out, PQS_HASH_BYTES) != PQS_OK) return 5;
  for (int i = 0; i < PQS_HASH_BYTES; i++)
    if (out[i] != abc_digest[i]) return 5;
  /* All-zero bytes of the right length: the first point has no valid tag. */
  if (pqs_decode_meta_address(zeros, PQS_META_ADDRESS_BYTES, out, sizeof out) != PQS_REJECTED)
    return 6;
  if (pqs_ek_check(zeros, 10, out, sizeof out) != PQS_ARGUMENT) return 7;
  return 0;
}
