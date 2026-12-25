//! The C API of `libpqstealth_ffi.so`, hand-written from `lean/ffi/pqstealth_ffi.h`, in the
//! header's order. All calls must come from the thread that called [`pqs_init`]; the safe wrappers
//! of this crate do that.

use core::ffi::c_int;

unsafe extern "C" {
    pub fn pqs_init() -> c_int;

    pub fn pqs_sha256(msg: *const u8, msg_len: usize, out: *mut u8, out_cap: usize) -> c_int;

    pub fn pqs_decode_point(
        point: *const u8,
        point_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_public_key(
        scalar: *const u8,
        scalar_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_eth_address(
        point: *const u8,
        point_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_decode_meta_address(
        meta_bytes: *const u8,
        meta_bytes_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_ek_check(ek: *const u8, ek_len: usize, out: *mut u8, out_cap: usize) -> c_int;

    pub fn pqs_seed_split(seed: *const u8, seed_len: usize, out: *mut u8, out_cap: usize) -> c_int;

    pub fn pqs_hybrid_combine(
        ss_ec: *const u8,
        ss_ec_len: usize,
        ss_pq: *const u8,
        ss_pq_len: usize,
        epk: *const u8,
        epk_len: usize,
        ct: *const u8,
        ct_len: usize,
        viewing_pk_ec: *const u8,
        viewing_pk_ec_len: usize,
        ek: *const u8,
        ek_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_view_tag(ss: *const u8, ss_len: usize, out: *mut u8, out_cap: usize) -> c_int;

    pub fn pqs_offset_scalar(ss: *const u8, ss_len: usize, out: *mut u8, out_cap: usize) -> c_int;

    pub fn pqs_generate_stealth_address(
        meta_bytes: *const u8,
        meta_bytes_len: usize,
        esk: *const u8,
        esk_len: usize,
        ct: *const u8,
        ct_len: usize,
        ss_pq: *const u8,
        ss_pq_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_check_stealth_address(
        stealth_address: *const u8,
        stealth_address_len: usize,
        ephemeral_pub_key: *const u8,
        ephemeral_pub_key_len: usize,
        viewing_key: *const u8,
        viewing_key_len: usize,
        spending_pub_key: *const u8,
        spending_pub_key_len: usize,
        ek: *const u8,
        ek_len: usize,
        ss_pq: *const u8,
        ss_pq_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_compute_stealth_key(
        stealth_address: *const u8,
        stealth_address_len: usize,
        ephemeral_pub_key: *const u8,
        ephemeral_pub_key_len: usize,
        viewing_key: *const u8,
        viewing_key_len: usize,
        spending_key: *const u8,
        spending_key_len: usize,
        ek: *const u8,
        ek_len: usize,
        ss_pq: *const u8,
        ss_pq_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;

    pub fn pqs_scan(
        viewing_sk: *const u8,
        viewing_sk_len: usize,
        meta_bytes: *const u8,
        meta_bytes_len: usize,
        scheme_id: u64,
        stealth_address: *const u8,
        stealth_address_len: usize,
        ephemeral_pub_key: *const u8,
        ephemeral_pub_key_len: usize,
        metadata: *const u8,
        metadata_len: usize,
        ss_pq: *const u8,
        ss_pq_len: usize,
        out: *mut u8,
        out_cap: usize,
    ) -> c_int;
}
