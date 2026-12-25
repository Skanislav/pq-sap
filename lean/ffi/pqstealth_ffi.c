/*
 * The shim between pqstealth_ffi.h and the `@[export]` functions of PqStealth/Ffi/Exports.lean.
 * The toolchain ships no libc headers, so this file uses builtins and the Lean runtime only.
 */
#include <lean/lean.h>

#include "pqstealth_ffi.h"

extern lean_object *initialize_PqStealth_PqStealth_Ffi_Exports(uint8_t builtin);

extern lean_object *pqstealth_lean_sha256(lean_obj_arg msg);
extern lean_object *pqstealth_lean_decode_point(lean_obj_arg point);
extern lean_object *pqstealth_lean_public_key(lean_obj_arg scalar);
extern lean_object *pqstealth_lean_eth_address(lean_obj_arg point);
extern lean_object *pqstealth_lean_decode_meta_address(lean_obj_arg meta_bytes);
extern lean_object *pqstealth_lean_ek_check(lean_obj_arg ek);
extern lean_object *pqstealth_lean_seed_split(lean_obj_arg seed);
extern lean_object *pqstealth_lean_hybrid_combine(lean_obj_arg ss_ec, lean_obj_arg ss_pq,
                                                  lean_obj_arg epk, lean_obj_arg ct,
                                                  lean_obj_arg viewing_pk_ec, lean_obj_arg ek);
extern lean_object *pqstealth_lean_view_tag(lean_obj_arg ss);
extern lean_object *pqstealth_lean_offset_scalar(lean_obj_arg ss);
extern lean_object *pqstealth_lean_generate_stealth_address(lean_obj_arg meta_bytes,
                                                            lean_obj_arg esk, lean_obj_arg ct,
                                                            lean_obj_arg ss_pq);
extern lean_object *pqstealth_lean_check_stealth_address(
    lean_obj_arg stealth_address, lean_obj_arg ephemeral_pub_key, lean_obj_arg viewing_key,
    lean_obj_arg spending_pub_key, lean_obj_arg ek, lean_obj_arg ss_pq);
extern lean_object *pqstealth_lean_compute_stealth_key(
    lean_obj_arg stealth_address, lean_obj_arg ephemeral_pub_key, lean_obj_arg viewing_key,
    lean_obj_arg spending_key, lean_obj_arg ek, lean_obj_arg ss_pq);
extern lean_object *pqstealth_lean_scan(lean_obj_arg viewing_sk, lean_obj_arg meta_bytes,
                                        uint64_t scheme_id, lean_obj_arg stealth_address,
                                        lean_obj_arg ephemeral_pub_key, lean_obj_arg metadata,
                                        lean_obj_arg ss_pq);

/*
 * VCVio's `@[extern]` symbols from Extern/Hashing.lean and Extern/MLKEM/FFI.lean. Its native
 * backends are not checked out, and no exported function reaches them; these definitions only
 * satisfy the linker.
 */
#define PQS_NATIVE_UNLINKED(name)                                                  \
  void name(void);                                                                 \
  void name(void) { lean_internal_panic("pqstealth_ffi: " #name " is not linked"); }

PQS_NATIVE_UNLINKED(lean_sha3_256)
PQS_NATIVE_UNLINKED(lean_sha3_512)
PQS_NATIVE_UNLINKED(lean_shake256)
PQS_NATIVE_UNLINKED(lean_shake128)
PQS_NATIVE_UNLINKED(lean_mlkem_keypair_derand)
PQS_NATIVE_UNLINKED(lean_mlkem_enc_derand)
PQS_NATIVE_UNLINKED(lean_mlkem_dec)
PQS_NATIVE_UNLINKED(lean_mlkem512_keypair_derand)
PQS_NATIVE_UNLINKED(lean_mlkem512_enc_derand)
PQS_NATIVE_UNLINKED(lean_mlkem512_dec)
PQS_NATIVE_UNLINKED(lean_mlkem1024_keypair_derand)
PQS_NATIVE_UNLINKED(lean_mlkem1024_enc_derand)
PQS_NATIVE_UNLINKED(lean_mlkem1024_dec)

static int g_state; /* 0 not initialised, 1 ready, -1 failed */

int pqs_init(void) {
  if (g_state != 0) return g_state == 1 ? PQS_OK : PQS_ERR_INIT_FAILED;
  lean_object *res = initialize_PqStealth_PqStealth_Ffi_Exports(1);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    g_state = 1;
    return PQS_OK;
  }
  lean_io_result_show_error(res);
  lean_dec_ref(res);
  g_state = -1;
  return PQS_ERR_INIT_FAILED;
}

/* A fresh Lean `ByteArray` holding a copy of `p[0..n]`. The export that receives it owns it. */
static lean_object *bytes_in(const uint8_t *p, size_t n) {
  lean_object *o = lean_alloc_sarray(1, n, n);
  if (n != 0) __builtin_memcpy(lean_sarray_cptr(o), p, n);
  return o;
}

/* Consumes `res`. `expect` is the payload size of a successful call. */
static int bytes_out(lean_object *res, size_t expect, uint8_t *out) {
  size_t n = lean_sarray_size(res);
  const uint8_t *d = lean_sarray_cptr(res);
  int rc;
  if (n == 0) {
    rc = PQS_ERR_INTERNAL;
  } else if (d[0] != 0) {
    rc = n == 1 ? (int)d[0] : PQS_ERR_INTERNAL;
  } else if (n != expect + 1) {
    rc = PQS_ERR_INTERNAL;
  } else {
    __builtin_memcpy(out, d + 1, expect);
    rc = PQS_OK;
  }
  lean_dec_ref(res);
  return rc;
}

#define PQS_ENTER(expect)                                              \
  do {                                                                 \
    if (g_state != 1) return PQS_ERR_NOT_INITIALISED;                  \
    if (out_cap < (expect)) return PQS_ERR_BUFFER_TOO_SMALL;           \
  } while (0)

/* The exports consume their arguments: each object made by `bytes_in` is passed on and never
 * released here. Only the result is released, in `bytes_out`. */
#define IN(x) bytes_in(x, x##_len)

int pqs_sha256(const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_HASH_BYTES);
  return bytes_out(pqstealth_lean_sha256(IN(msg)), PQS_HASH_BYTES, out);
}

int pqs_decode_point(const uint8_t *point, size_t point_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_POINT_BYTES);
  return bytes_out(pqstealth_lean_decode_point(IN(point)), PQS_POINT_BYTES, out);
}

int pqs_public_key(const uint8_t *scalar, size_t scalar_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_POINT_BYTES);
  return bytes_out(pqstealth_lean_public_key(IN(scalar)), PQS_POINT_BYTES, out);
}

int pqs_eth_address(const uint8_t *point, size_t point_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_ADDRESS_BYTES);
  return bytes_out(pqstealth_lean_eth_address(IN(point)), PQS_ADDRESS_BYTES, out);
}

int pqs_decode_meta_address(const uint8_t *meta_bytes, size_t meta_bytes_len, uint8_t *out,
                            size_t out_cap) {
  PQS_ENTER(PQS_META_ADDRESS_BYTES);
  return bytes_out(pqstealth_lean_decode_meta_address(IN(meta_bytes)), PQS_META_ADDRESS_BYTES,
                   out);
}

int pqs_ek_check(const uint8_t *ek, size_t ek_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(1);
  return bytes_out(pqstealth_lean_ek_check(IN(ek)), 1, out);
}

int pqs_seed_split(const uint8_t *seed, size_t seed_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_SEED_BYTES);
  return bytes_out(pqstealth_lean_seed_split(IN(seed)), PQS_SEED_BYTES, out);
}

int pqs_hybrid_combine(const uint8_t *ss_ec, size_t ss_ec_len, const uint8_t *ss_pq,
                       size_t ss_pq_len, const uint8_t *epk, size_t epk_len, const uint8_t *ct,
                       size_t ct_len, const uint8_t *viewing_pk_ec, size_t viewing_pk_ec_len,
                       const uint8_t *ek, size_t ek_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_HASH_BYTES);
  return bytes_out(pqstealth_lean_hybrid_combine(IN(ss_ec), IN(ss_pq), IN(epk), IN(ct),
                                                 IN(viewing_pk_ec), IN(ek)),
                   PQS_HASH_BYTES, out);
}

int pqs_view_tag(const uint8_t *ss, size_t ss_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(1);
  return bytes_out(pqstealth_lean_view_tag(IN(ss)), 1, out);
}

int pqs_offset_scalar(const uint8_t *ss, size_t ss_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_SCALAR_BYTES);
  return bytes_out(pqstealth_lean_offset_scalar(IN(ss)), PQS_SCALAR_BYTES, out);
}

int pqs_generate_stealth_address(const uint8_t *meta_bytes, size_t meta_bytes_len,
                                 const uint8_t *esk, size_t esk_len, const uint8_t *ct,
                                 size_t ct_len, const uint8_t *ss_pq, size_t ss_pq_len,
                                 uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_GENERATE_OUT_BYTES);
  return bytes_out(
      pqstealth_lean_generate_stealth_address(IN(meta_bytes), IN(esk), IN(ct), IN(ss_pq)),
      PQS_GENERATE_OUT_BYTES, out);
}

int pqs_check_stealth_address(const uint8_t *stealth_address, size_t stealth_address_len,
                              const uint8_t *ephemeral_pub_key, size_t ephemeral_pub_key_len,
                              const uint8_t *viewing_key, size_t viewing_key_len,
                              const uint8_t *spending_pub_key, size_t spending_pub_key_len,
                              const uint8_t *ek, size_t ek_len, const uint8_t *ss_pq,
                              size_t ss_pq_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(1);
  return bytes_out(pqstealth_lean_check_stealth_address(IN(stealth_address),
                                                        IN(ephemeral_pub_key), IN(viewing_key),
                                                        IN(spending_pub_key), IN(ek), IN(ss_pq)),
                   1, out);
}

int pqs_compute_stealth_key(const uint8_t *stealth_address, size_t stealth_address_len,
                            const uint8_t *ephemeral_pub_key, size_t ephemeral_pub_key_len,
                            const uint8_t *viewing_key, size_t viewing_key_len,
                            const uint8_t *spending_key, size_t spending_key_len,
                            const uint8_t *ek, size_t ek_len, const uint8_t *ss_pq,
                            size_t ss_pq_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(PQS_SCALAR_BYTES);
  return bytes_out(pqstealth_lean_compute_stealth_key(IN(stealth_address), IN(ephemeral_pub_key),
                                                      IN(viewing_key), IN(spending_key), IN(ek),
                                                      IN(ss_pq)),
                   PQS_SCALAR_BYTES, out);
}

int pqs_scan(const uint8_t *viewing_sk, size_t viewing_sk_len, const uint8_t *meta_bytes,
             size_t meta_bytes_len, uint64_t scheme_id, const uint8_t *stealth_address,
             size_t stealth_address_len, const uint8_t *ephemeral_pub_key,
             size_t ephemeral_pub_key_len, const uint8_t *metadata, size_t metadata_len,
             const uint8_t *ss_pq, size_t ss_pq_len, uint8_t *out, size_t out_cap) {
  PQS_ENTER(1);
  return bytes_out(pqstealth_lean_scan(IN(viewing_sk), IN(meta_bytes), scheme_id,
                                       IN(stealth_address), IN(ephemeral_pub_key), IN(metadata),
                                       IN(ss_pq)),
                   1, out);
}
