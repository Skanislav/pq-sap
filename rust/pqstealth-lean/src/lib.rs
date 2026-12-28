//! Rust bindings to the Lean model of the ERC-8441 schemeId-3 byte layer (`lean/PqStealth/`),
//! compiled through Lean's C backend into `libpqstealth_ffi.so`.
//!
//! **Test oracle only.** Never link this into a release build. Running a Rust implementation
//! against these functions gives differential evidence on the sampled inputs, and replaying the
//! pinned vectors through them checks those rows; neither shows more than that.
//!
//! ML-KEM-1024 is not executed: the caller supplies `ek`, `ct` and `ss_pq`, as the Lean
//! definitions take ML-KEM as a parameter.
//!
//! Every call runs on one library-owned thread, so the functions may be called from any thread.

use core::ffi::c_int;

pub mod sys;

mod worker {
    use std::sync::{LazyLock, mpsc};

    type Job = Box<dyn FnOnce() + Send>;

    static TX: LazyLock<mpsc::Sender<Job>> = LazyLock::new(|| {
        let (tx, rx) = mpsc::channel::<Job>();
        std::thread::Builder::new()
            .name("pqstealth-lean".into())
            .stack_size(64 << 20)
            .spawn(move || {
                // SAFETY: the first call into the library, on the thread that makes all others.
                let rc = unsafe { crate::sys::pqs_init() };
                assert_eq!(rc, 0, "pqs_init failed with {rc}");
                for job in rx {
                    job();
                }
            })
            .expect("spawn the pqstealth-lean worker");
        tx
    });

    /// Runs `f` on the one thread that initialised the Lean runtime.
    pub fn run<R: Send + 'static>(f: impl FnOnce() -> R + Send + 'static) -> R {
        let (reply, result) = mpsc::sync_channel(1);
        TX.send(Box::new(move || {
            let _ = reply.send(f());
        }))
        .expect("the pqstealth-lean worker exited");
        result.recv().expect("the pqstealth-lean worker exited")
    }
}

/// Runs `f(out, out_cap)` on the worker with a zeroed buffer of `expect` bytes. `Err` carries a
/// status of the model; an error of the C API itself panics.
fn call(
    expect: usize,
    f: impl FnOnce(*mut u8, usize) -> c_int + Send + 'static,
) -> Result<Vec<u8>, u8> {
    let (rc, out) = worker::run(move || {
        let mut out = vec![0u8; expect];
        let rc = f(out.as_mut_ptr(), out.len());
        (rc, out)
    });
    match rc {
        0 => Ok(out),
        _ => match u8::try_from(rc) {
            Ok(status) => Err(status),
            Err(_) => panic!("pqstealth_ffi API error {rc}"),
        },
    }
}

fn unexpected(status: u8) -> ! {
    unreachable!("unexpected pqstealth_ffi status {status}")
}

fn fixed<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes.try_into().expect("payload has the requested size")
}

/// The payload of a call that has no rejection.
fn infallible<const N: usize>(result: Result<Vec<u8>, u8>) -> [u8; N] {
    match result {
        Ok(out) => fixed(&out),
        Err(status) => unexpected(status),
    }
}

/// The payload of a call of an `Option`-valued definition.
fn optional(result: Result<Vec<u8>, u8>) -> Option<Vec<u8>> {
    match result {
        Ok(out) => Some(out),
        Err(1) => None,
        Err(status) => unexpected(status),
    }
}

/// `PqStealth.Erc8441.KeygenError`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeygenError {
    SeedLength,
    EqualComponent,
    SpendingScalar,
    ViewingScalar,
}

impl KeygenError {
    fn from_status(status: u8) -> Self {
        match status {
            1 => Self::SeedLength,
            2 => Self::EqualComponent,
            3 => Self::SpendingScalar,
            4 => Self::ViewingScalar,
            _ => unexpected(status),
        }
    }
}

/// `PqStealth.Erc8441.MethodError`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MethodError {
    ViewingKeySize,
    ViewingScalar,
    SpendingPubKey,
    SpendingScalar,
    MetaAddress,
    EkRejected,
    EphemeralScalar,
    OffsetFailed,
    StealthPoint,
    EphemeralPubKey,
    AddressMismatch,
}

impl MethodError {
    fn from_status(status: u8) -> Self {
        match status {
            1 => Self::ViewingKeySize,
            2 => Self::ViewingScalar,
            3 => Self::SpendingPubKey,
            4 => Self::SpendingScalar,
            5 => Self::MetaAddress,
            6 => Self::EkRejected,
            7 => Self::EphemeralScalar,
            8 => Self::OffsetFailed,
            9 => Self::StealthPoint,
            10 => Self::EphemeralPubKey,
            11 => Self::AddressMismatch,
            _ => unexpected(status),
        }
    }
}

/// Why [`generate_stealth_address`] returned no announcement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GenerateError {
    /// The model's method error.
    Model(MethodError),
    /// `esk` is not below the group order, so the model's argument type has no value for it.
    EphemeralScalarNotBelowN,
}

/// Why [`scan`] returned no outcome. Both are faults of the recipient's own keys, reported
/// whatever the schemeId.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScanError {
    /// `meta` is not a valid meta-address.
    MetaAddress,
    /// `viewing_sk` is not below the group order, so the model's argument type has no value for
    /// it.
    ViewingScalarNotBelowN,
}

/// `PqStealth.Erc8441.ScanOutcome`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScanOutcome {
    NotScheme3,
    SkipEntry,
    SkipTag,
    SkipOffset,
    SkipAddress,
    Matched,
}

/// The parts of a keygen seed, the scalars big-endian.
pub struct Seeds {
    pub spending_sk: [u8; 32],
    pub viewing_sk: [u8; 32],
    pub d: [u8; 32],
    pub z: [u8; 32],
}

/// The wire announcement of schemeId 3.
pub struct Generated {
    pub stealth_address: [u8; 20],
    /// `epk ‖ ct`, 1601 bytes.
    pub ephemeral_pub_key: Vec<u8>,
    pub view_tag: u8,
}

/// SHA-256.
pub fn sha256(msg: &[u8]) -> [u8; 32] {
    let msg = msg.to_vec();
    infallible(call(32, move |out, cap| unsafe {
        sys::pqs_sha256(msg.as_ptr(), msg.len(), out, cap)
    }))
}

/// Decodes a compressed secp256k1 point and re-encodes it.
pub fn decode_point(point: &[u8]) -> Option<[u8; 33]> {
    let point = point.to_vec();
    optional(call(33, move |out, cap| unsafe {
        sys::pqs_decode_point(point.as_ptr(), point.len(), out, cap)
    }))
    .map(|p| fixed(&p))
}

/// The compressed public key of a scalar; `None` outside `[1, n − 1]`.
pub fn public_key(scalar: &[u8; 32]) -> Option<[u8; 33]> {
    let scalar = *scalar;
    optional(call(33, move |out, cap| unsafe {
        sys::pqs_public_key(scalar.as_ptr(), scalar.len(), out, cap)
    }))
    .map(|p| fixed(&p))
}

/// The Ethereum address of a compressed point.
pub fn eth_address(point: &[u8]) -> Option<[u8; 20]> {
    let point = point.to_vec();
    optional(call(20, move |out, cap| unsafe {
        sys::pqs_eth_address(point.as_ptr(), point.len(), out, cap)
    }))
    .map(|a| fixed(&a))
}

/// Decodes a meta-address and re-encodes it. Does not check `ek`; see [`ek_check`].
pub fn decode_meta_address(meta: &[u8]) -> Option<Vec<u8>> {
    let meta = meta.to_vec();
    optional(call(1634, move |out, cap| unsafe {
        sys::pqs_decode_meta_address(meta.as_ptr(), meta.len(), out, cap)
    }))
}

/// The FIPS 203 modulus check on an encapsulation key.
pub fn ek_check(ek: &[u8; 1568]) -> bool {
    let ek = *ek;
    let [accepted] = infallible(call(1, move |out, cap| unsafe {
        sys::pqs_ek_check(ek.as_ptr(), ek.len(), out, cap)
    }));
    accepted == 1
}

/// Splits a 128-byte keygen seed.
pub fn seed_split(seed: &[u8]) -> Result<Seeds, KeygenError> {
    let seed = seed.to_vec();
    let out = call(128, move |out, cap| unsafe {
        sys::pqs_seed_split(seed.as_ptr(), seed.len(), out, cap)
    })
    .map_err(KeygenError::from_status)?;
    Ok(Seeds {
        spending_sk: fixed(&out[..32]),
        viewing_sk: fixed(&out[32..64]),
        d: fixed(&out[64..96]),
        z: fixed(&out[96..]),
    })
}

/// The hybrid combiner under the ERC-8441 domain separator.
pub fn hybrid_combine(
    ss_ec: &[u8],
    ss_pq: &[u8],
    epk: &[u8],
    ct: &[u8],
    viewing_pk_ec: &[u8],
    ek: &[u8],
) -> [u8; 32] {
    let [ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek] =
        [ss_ec, ss_pq, epk, ct, viewing_pk_ec, ek].map(<[u8]>::to_vec);
    infallible(call(32, move |out, cap| unsafe {
        sys::pqs_hybrid_combine(
            ss_ec.as_ptr(),
            ss_ec.len(),
            ss_pq.as_ptr(),
            ss_pq.len(),
            epk.as_ptr(),
            epk.len(),
            ct.as_ptr(),
            ct.len(),
            viewing_pk_ec.as_ptr(),
            viewing_pk_ec.len(),
            ek.as_ptr(),
            ek.len(),
            out,
            cap,
        )
    }))
}

/// The view tag of a shared secret.
pub fn view_tag(ss: &[u8]) -> u8 {
    let ss = ss.to_vec();
    let [tag] = infallible(call(1, move |out, cap| unsafe {
        sys::pqs_view_tag(ss.as_ptr(), ss.len(), out, cap)
    }));
    tag
}

/// The offset scalar of a shared secret; `None` when the digest is `0` or not below `n`.
pub fn offset_scalar(ss: &[u8]) -> Option<[u8; 32]> {
    let ss = ss.to_vec();
    optional(call(32, move |out, cap| unsafe {
        sys::pqs_offset_scalar(ss.as_ptr(), ss.len(), out, cap)
    }))
    .map(|t| fixed(&t))
}

/// `generateStealthAddress` with the encapsulation `(ct_pq, ss_pq)` supplied by the caller.
pub fn generate_stealth_address(
    meta: &[u8],
    esk: &[u8; 32],
    ct_pq: &[u8; 1568],
    ss_pq: &[u8; 32],
) -> Result<Generated, GenerateError> {
    let meta = meta.to_vec();
    let (esk, ct_pq, ss_pq) = (*esk, *ct_pq, *ss_pq);
    let out = call(1622, move |out, cap| unsafe {
        sys::pqs_generate_stealth_address(
            meta.as_ptr(),
            meta.len(),
            esk.as_ptr(),
            esk.len(),
            ct_pq.as_ptr(),
            ct_pq.len(),
            ss_pq.as_ptr(),
            ss_pq.len(),
            out,
            cap,
        )
    })
    .map_err(|status| match status {
        100 => GenerateError::EphemeralScalarNotBelowN,
        _ => GenerateError::Model(MethodError::from_status(status)),
    })?;
    Ok(Generated {
        stealth_address: fixed(&out[..20]),
        ephemeral_pub_key: out[20..1621].to_vec(),
        view_tag: out[1621],
    })
}

/// `checkStealthAddress`, with `ek` and `ss_pq` standing for the expansion of the viewing key's
/// `(d, z)` and the decapsulation of the announced ciphertext.
pub fn check_stealth_address(
    stealth_address: &[u8],
    ephemeral_pub_key: &[u8],
    viewing_key: &[u8],
    spending_pub_key: &[u8],
    ek: &[u8; 1568],
    ss_pq: &[u8; 32],
) -> Result<bool, MethodError> {
    let [
        stealth_address,
        ephemeral_pub_key,
        viewing_key,
        spending_pub_key,
    ] = [
        stealth_address,
        ephemeral_pub_key,
        viewing_key,
        spending_pub_key,
    ]
    .map(<[u8]>::to_vec);
    let (ek, ss_pq) = (*ek, *ss_pq);
    let out = call(1, move |out, cap| unsafe {
        sys::pqs_check_stealth_address(
            stealth_address.as_ptr(),
            stealth_address.len(),
            ephemeral_pub_key.as_ptr(),
            ephemeral_pub_key.len(),
            viewing_key.as_ptr(),
            viewing_key.len(),
            spending_pub_key.as_ptr(),
            spending_pub_key.len(),
            ek.as_ptr(),
            ek.len(),
            ss_pq.as_ptr(),
            ss_pq.len(),
            out,
            cap,
        )
    })
    .map_err(MethodError::from_status)?;
    Ok(out[0] == 1)
}

/// `computeStealthKey`, with `ek` and `ss_pq` as for [`check_stealth_address`].
pub fn compute_stealth_key(
    stealth_address: &[u8],
    ephemeral_pub_key: &[u8],
    viewing_key: &[u8],
    spending_key: &[u8],
    ek: &[u8; 1568],
    ss_pq: &[u8; 32],
) -> Result<[u8; 32], MethodError> {
    let [
        stealth_address,
        ephemeral_pub_key,
        viewing_key,
        spending_key,
    ] = [
        stealth_address,
        ephemeral_pub_key,
        viewing_key,
        spending_key,
    ]
    .map(<[u8]>::to_vec);
    let (ek, ss_pq) = (*ek, *ss_pq);
    let out = call(32, move |out, cap| unsafe {
        sys::pqs_compute_stealth_key(
            stealth_address.as_ptr(),
            stealth_address.len(),
            ephemeral_pub_key.as_ptr(),
            ephemeral_pub_key.len(),
            viewing_key.as_ptr(),
            viewing_key.len(),
            spending_key.as_ptr(),
            spending_key.len(),
            ek.as_ptr(),
            ek.len(),
            ss_pq.as_ptr(),
            ss_pq.len(),
            out,
            cap,
        )
    })
    .map_err(MethodError::from_status)?;
    Ok(fixed(&out))
}

/// The byte scanner, with `ss_pq` standing for the decapsulation of the announced ciphertext.
/// A zero `viewing_sk` is not an error: the model's scanner accepts it.
pub fn scan(
    viewing_sk: &[u8; 32],
    meta: &[u8],
    scheme_id: u64,
    stealth_address: &[u8],
    ephemeral_pub_key: &[u8],
    metadata: &[u8],
    ss_pq: &[u8; 32],
) -> Result<ScanOutcome, ScanError> {
    let [meta, stealth_address, ephemeral_pub_key, metadata] =
        [meta, stealth_address, ephemeral_pub_key, metadata].map(<[u8]>::to_vec);
    let (viewing_sk, ss_pq) = (*viewing_sk, *ss_pq);
    let out = call(1, move |out, cap| unsafe {
        sys::pqs_scan(
            viewing_sk.as_ptr(),
            viewing_sk.len(),
            meta.as_ptr(),
            meta.len(),
            scheme_id,
            stealth_address.as_ptr(),
            stealth_address.len(),
            ephemeral_pub_key.as_ptr(),
            ephemeral_pub_key.len(),
            metadata.as_ptr(),
            metadata.len(),
            ss_pq.as_ptr(),
            ss_pq.len(),
            out,
            cap,
        )
    })
    .map_err(|status| match status {
        1 => ScanError::MetaAddress,
        100 => ScanError::ViewingScalarNotBelowN,
        _ => unexpected(status),
    })?;
    Ok(match out[0] {
        0 => ScanOutcome::NotScheme3,
        1 => ScanOutcome::SkipEntry,
        2 => ScanOutcome::SkipTag,
        3 => ScanOutcome::SkipOffset,
        4 => ScanOutcome::SkipAddress,
        5 => ScanOutcome::Matched,
        code => unreachable!("unexpected scan outcome {code}"),
    })
}
