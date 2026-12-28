//! `pqsa` (ML-KEM-1024) against the Lean model, on inputs from a seeded generator. Each negative
//! case carries one fault, because the two sides check in different orders. ML-KEM values are
//! computed by the Rust side and handed to the model.

use pqsa_core::{Bytes32, Error, ExportableSpendKey, StealthScheme};
use pqsa_kem::MlKem1024;
use pqsa_per_payment::erc5564::{check_stealth_address, compute_stealth_key};
use pqsa_per_payment::{
    Announcement, Master, MetaAddress, SchemeId3, Tracking, combine_secrets,
    derive_from_shared_secret, view_tag_of,
};
use pqstealth_lean::{
    self as lean, GenerateError, KeygenError, MethodError, ScanError, ScanOutcome,
};

const ACCOUNTS: usize = 4;
const ANNOUNCEMENTS: usize = 2;

/// The secp256k1 group order, big-endian.
const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

/// xorshift64*, so that every failure reproduces.
struct Rng(u64);

impl Rng {
    fn new() -> Self {
        Self(0x8441_0003_1024_0001)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        for chunk in out.chunks_mut(8) {
            chunk.copy_from_slice(&self.next_u64().to_le_bytes()[..chunk.len()]);
        }
        out
    }
}

fn array<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes.try_into().expect("the expected length")
}

struct Account {
    seed: [u8; 128],
    meta: MetaAddress,
    master: Master,
    tracking: Tracking,
    meta_bytes: Vec<u8>,
    announce_seeds: [[u8; 64]; ANNOUNCEMENTS],
}

impl Account {
    fn viewing_sk(&self) -> Bytes32 {
        **self
            .tracking
            .viewing_ec_seed
            .as_ref()
            .expect("a viewing seed")
    }

    fn spending_sk(&self) -> Bytes32 {
        *self.master.spending_seed
    }

    fn ek(&self) -> [u8; 1568] {
        array(self.meta.ek())
    }

    /// The 96-byte `viewingKey`, `viewing_ec ‖ d ‖ z`.
    fn viewing_key(&self) -> Vec<u8> {
        [&self.viewing_sk()[..], &self.tracking.kem_seed].concat()
    }

    fn decapsulate(&self, ann: &Announcement) -> Bytes32 {
        *MlKem1024::decapsulate(&self.tracking.kem_seed, ann.ct()).expect("decapsulation")
    }

    fn announce(&self, seed: &[u8; 64]) -> Announcement {
        SchemeId3::announce(&self.meta, seed).expect("announcement")
    }
}

fn accounts(rng: &mut Rng) -> Vec<Account> {
    (0..ACCOUNTS)
        .map(|_| {
            let seed = rng.bytes();
            let (meta, master, tracking) = SchemeId3::keygen(&seed).expect("keygen");
            let meta_bytes = SchemeId3::meta_to_bytes(&meta);
            let announce_seeds = std::array::from_fn(|_| rng.bytes());
            Account {
                seed,
                meta,
                master,
                tracking,
                meta_bytes,
                announce_seeds,
            }
        })
        .collect()
}

#[test]
fn keygen_agrees() {
    let accounts = accounts(&mut Rng::new());
    for account in &accounts {
        let seeds = lean::seed_split(&account.seed).expect("accepted seed");
        assert_eq!(seeds.spending_sk, account.spending_sk());
        assert_eq!(seeds.viewing_sk, account.viewing_sk());
        assert_eq!([seeds.d, seeds.z].concat(), account.tracking.kem_seed[..]);
        assert_eq!(
            lean::public_key(&seeds.spending_sk).as_ref(),
            Some(account.meta.spending.as_bytes())
        );
        assert_eq!(
            lean::public_key(&seeds.viewing_sk).as_ref(),
            Some(account.meta.viewing_ec.as_bytes())
        );
        assert_eq!(
            lean::decode_meta_address(&account.meta_bytes).as_ref(),
            Some(&account.meta_bytes)
        );
        assert!(lean::ek_check(&account.ek()));
    }

    let seed = accounts[0].seed;
    let rejected = |seed: &[u8], theirs: Error, ours: KeygenError| {
        assert_eq!(SchemeId3::keygen(seed).err(), Some(theirs), "{ours:?}");
        assert_eq!(lean::seed_split(seed).err(), Some(ours));
    };
    let with = |chunk: usize, value: &[u8]| {
        let mut bad = seed;
        bad[chunk * 32..(chunk + 1) * 32].copy_from_slice(value);
        bad
    };

    let long = [&seed[..], &[1]].concat();
    for bad in [&[][..], &seed[..127], &long] {
        rejected(bad, Error::Malformed, KeygenError::SeedLength);
    }
    for value in [[0; 32], ORDER] {
        rejected(
            &with(0, &value),
            Error::NoValidScalar,
            KeygenError::SpendingScalar,
        );
    }
    for value in [[0; 32], ORDER] {
        rejected(
            &with(1, &value),
            Error::NoValidScalar,
            KeygenError::ViewingScalar,
        );
    }
    for chunk in 1..4 {
        rejected(
            &with(chunk, &seed[..32]),
            Error::SpendingKeyDelegated,
            KeygenError::EqualComponent,
        );
    }
}

#[test]
fn meta_address_decoding_agrees() {
    let mut rng = Rng::new();
    let meta = accounts(&mut rng).swap_remove(0).meta_bytes;
    let edit = |edit: &dyn Fn(&mut Vec<u8>)| {
        let mut bytes = meta.clone();
        edit(&mut bytes);
        bytes
    };

    let mut mutations = vec![
        meta.clone(),
        meta[..meta.len() - 1].to_vec(),
        edit(&|b| b.push(0)),
        Vec::new(),
    ];
    for point in [0, 33] {
        for tag in [0x00, 0x01, 0x04, 0x05, 0x06, 0x07] {
            mutations.push(edit(&|b| b[point] = tag));
        }
    }
    mutations.push(edit(&|b| b[1..33].fill(0xff)));
    mutations.push(edit(&|b| {
        b[0] = 0x02;
        b[1..33].fill(0);
        b[32] = 5;
    }));
    mutations.push(edit(&|b| b[0] ^= 1));
    for _ in 0..64 {
        let position = (rng.next_u64() % 66) as usize;
        let flip = (rng.next_u64() % 255) as u8 + 1;
        mutations.push(edit(&|b| b[position] ^= flip));
    }
    mutations.push(edit(&|b| b[66..68].fill(0xff)));

    for (i, bytes) in mutations.iter().enumerate() {
        let theirs = SchemeId3::meta_from_bytes(bytes);
        let ours = lean::decode_meta_address(bytes);
        assert_eq!(theirs.is_some(), ours.is_some(), "mutation {i}");
        if let (Some(theirs), Some(ours)) = (theirs, ours) {
            assert_eq!(SchemeId3::meta_to_bytes(&theirs), ours, "mutation {i}");
        }
    }
}

#[test]
fn sender_agrees() {
    let accounts = accounts(&mut Rng::new());
    for account in &accounts {
        for s in &account.announce_seeds {
            let ann = account.announce(s);
            let (ct, ss_pq) =
                MlKem1024::encapsulate(account.meta.ek(), &s[32..]).expect("encapsulation");
            let ours = lean::generate_stealth_address(
                &account.meta_bytes,
                &array(&s[..32]),
                &array(&ct),
                &ss_pq,
            )
            .expect("announcement");
            let (address, ephemeral_pub_key, metadata) = SchemeId3::announcement_to_bytes(&ann);
            assert_eq!(ours.stealth_address, address);
            assert_eq!(ours.ephemeral_pub_key, ephemeral_pub_key);
            assert_eq!(vec![ours.view_tag], metadata);
        }
    }

    let account = &accounts[0];
    let seed = account.announce_seeds[0];
    for (esk, ours) in [
        ([0; 32], GenerateError::Model(MethodError::EphemeralScalar)),
        (ORDER, GenerateError::EphemeralScalarNotBelowN),
    ] {
        let mut bad = seed;
        bad[..32].copy_from_slice(&esk);
        assert_eq!(
            SchemeId3::announce(&account.meta, &bad).err(),
            Some(Error::SeedRejected)
        );
        assert_eq!(
            lean::generate_stealth_address(&account.meta_bytes, &esk, &[0; 1568], &[0; 32]).err(),
            Some(ours)
        );
    }

    let mut bad_ek = account.meta_bytes.clone();
    bad_ek[66..68].fill(0xff);
    let bad_meta = SchemeId3::meta_from_bytes(&bad_ek).expect("ek is checked at encapsulation");
    assert_eq!(
        SchemeId3::announce(&bad_meta, &seed).err(),
        Some(Error::Kem)
    );
    assert_eq!(
        lean::generate_stealth_address(&bad_ek, &array(&seed[..32]), &[0; 1568], &[0; 32]).err(),
        Some(GenerateError::Model(MethodError::EkRejected))
    );
}

#[test]
fn recipient_agrees() {
    let accounts = accounts(&mut Rng::new());
    for (i, account) in accounts.iter().enumerate() {
        let other = &accounts[(i + 1) % accounts.len()];
        let scanner = SchemeId3::bind(&account.tracking, &account.meta).expect("bind");
        let other_scanner = SchemeId3::bind(&other.tracking, &other.meta).expect("bind");
        for s in &account.announce_seeds {
            let ann = account.announce(s);
            let (address, epk_field, metadata) = SchemeId3::announcement_to_bytes(&ann);
            let ss_pq = account.decapsulate(&ann);
            let ek = account.ek();
            let viewing_key = account.viewing_key();
            let spending_sk = account.spending_sk();
            let spending_pub = account.meta.spending.as_bytes();

            let scan = |address: &[u8], epk_field: &[u8], metadata: &[u8], ss_pq: &Bytes32| {
                lean::scan(
                    &account.viewing_sk(),
                    &account.meta_bytes,
                    3,
                    address,
                    epk_field,
                    metadata,
                    ss_pq,
                )
            };
            let check = |address: &[u8; 20], epk_field: &[u8], ss_pq: &Bytes32| {
                (
                    check_stealth_address(address, epk_field, &viewing_key, spending_pub),
                    lean::check_stealth_address(
                        address,
                        epk_field,
                        &viewing_key,
                        spending_pub,
                        &ek,
                        ss_pq,
                    ),
                )
            };

            // The honest announcement.
            let m = SchemeId3::scan(&scanner, &ann).expect("our announcement");
            assert_eq!(
                scan(&address, &epk_field, &metadata, &ss_pq),
                Ok(ScanOutcome::Matched)
            );
            assert_eq!(
                vec![lean::view_tag(&*m.shared_secret)],
                ann.view_tag.to_vec()
            );
            let (offset, _) = derive_from_shared_secret(&m.shared_secret).expect("offset");
            assert_eq!(lean::offset_scalar(&*m.shared_secret), Some(*offset));
            let spend_key = SchemeId3::spend_key(&account.master, &m).expect("spend key");
            let spend_key = SchemeId3::spend_key_bytes(&spend_key);
            let computed = compute_stealth_key(&address, &epk_field, &viewing_key, &spending_sk)
                .expect("stealth key");
            assert_eq!(SchemeId3::spend_key_bytes(&computed), spend_key);
            let ours = lean::compute_stealth_key(
                &address,
                &epk_field,
                &viewing_key,
                &spending_sk,
                &ek,
                &ss_pq,
            );
            assert_eq!(ours.as_ref().map(|k| &k[..]), Ok(spend_key));
            assert_eq!(check(&address, &epk_field, &ss_pq), (Ok(true), Ok(true)));

            // Metadata byte flipped.
            let bad_metadata = [metadata[0] ^ 1];
            let bad = SchemeId3::announcement_from_bytes(&address, &epk_field, &bad_metadata)
                .expect("well-formed announcement");
            assert!(SchemeId3::scan(&scanner, &bad).is_none());
            assert_eq!(
                scan(&address, &epk_field, &bad_metadata, &ss_pq),
                Ok(ScanOutcome::SkipTag)
            );

            // Address byte flipped.
            let mut bad_address = address;
            bad_address[0] ^= 1;
            let bad = SchemeId3::announcement_from_bytes(&bad_address, &epk_field, &metadata)
                .expect("well-formed announcement");
            assert!(SchemeId3::scan(&scanner, &bad).is_none());
            assert_eq!(
                scan(&bad_address, &epk_field, &metadata, &ss_pq),
                Ok(ScanOutcome::SkipAddress)
            );
            assert_eq!(
                check(&bad_address, &epk_field, &ss_pq),
                (Ok(false), Ok(false))
            );

            // Another account's keys.
            assert!(SchemeId3::scan(&other_scanner, &ann).is_none());
            let outcome = lean::scan(
                &other.viewing_sk(),
                &other.meta_bytes,
                3,
                &address,
                &epk_field,
                &metadata,
                &other.decapsulate(&ann),
            );
            assert!(
                matches!(outcome, Ok(o) if o != ScanOutcome::Matched),
                "{outcome:?}"
            );

            // Malformed `ephemeralPubKey`: a skip for the scanner and `false` for the check, with
            // the honest `ss_pq`, so that the field is the only fault. `false` alone does not
            // show the entry check, because the raw bytes also enter the combiner; the error of
            // `computeStealthKey` does.
            let mut bad_tag = epk_field.clone();
            bad_tag[0] = 0x05;
            for bad in [&epk_field[..1600], &bad_tag] {
                assert!(SchemeId3::announcement_from_bytes(&address, bad, &metadata).is_none());
                assert_eq!(
                    scan(&address, bad, &metadata, &ss_pq),
                    Ok(ScanOutcome::SkipEntry)
                );
                assert_eq!(check(&address, bad, &ss_pq), (Ok(false), Ok(false)));
                assert_eq!(
                    compute_errors(account, &ss_pq, &address, bad, &viewing_key, &spending_sk),
                    (Some(Error::Malformed), Some(MethodError::EphemeralPubKey))
                );
            }

            // A malformed caller key is an error, not `false`.
            let mut zero_scalar = viewing_key.clone();
            zero_scalar[..32].fill(0);
            let mut bad_spending_pub = *spending_pub;
            bad_spending_pub[0] = 0x05;
            for (viewing_key, spending_pub, theirs, ours) in [
                (
                    &viewing_key[..95],
                    spending_pub,
                    Error::Malformed,
                    MethodError::ViewingKeySize,
                ),
                (
                    &zero_scalar,
                    spending_pub,
                    Error::NoValidScalar,
                    MethodError::ViewingScalar,
                ),
                (
                    &viewing_key,
                    &bad_spending_pub,
                    Error::Malformed,
                    MethodError::SpendingPubKey,
                ),
            ] {
                assert_eq!(
                    check_stealth_address(&address, &epk_field, viewing_key, spending_pub),
                    Err(theirs)
                );
                assert_eq!(
                    lean::check_stealth_address(
                        &address,
                        &epk_field,
                        viewing_key,
                        spending_pub,
                        &ek,
                        &ss_pq
                    ),
                    Err(ours)
                );
            }
        }
    }
}

#[test]
fn primitives_agree() {
    let mut rng = Rng::new();
    for account in &accounts(&mut rng) {
        for s in &account.announce_seeds {
            let ann = account.announce(s);
            let ss_ec = pqsa_ec::ecdh(&account.viewing_sk(), &ann.epk).expect("ecdh");
            let ss_pq = account.decapsulate(&ann);
            let theirs = combine_secrets(
                b"pq-stealth/hybrid-payment/v1",
                &ss_ec,
                &ss_pq,
                &ann.epk,
                ann.ct(),
                &account.meta.viewing_ec,
                account.meta.ek(),
            )
            .expect("combiner");
            let ours = lean::hybrid_combine(
                &*ss_ec,
                &ss_pq,
                ann.epk.as_bytes(),
                ann.ct(),
                account.meta.viewing_ec.as_bytes(),
                account.meta.ek(),
            );
            assert_eq!(ours, *theirs);
        }
    }

    for _ in 0..16 {
        let ss: Bytes32 = rng.bytes();
        assert_eq!(view_tag_of(&ss), [lean::view_tag(&ss)]);
    }

    for _ in 0..8 {
        let scalar: Bytes32 = rng.bytes();
        let theirs = pqsa_ec::public_point(&scalar).expect("a scalar below n");
        assert_eq!(lean::public_key(&scalar).as_ref(), Some(theirs.as_bytes()));
    }

    let mut points: Vec<[u8; 33]> = (0..64)
        .map(|_| {
            let mut point: [u8; 33] = rng.bytes();
            point[0] = 0x02 | (point[0] & 1);
            point
        })
        .collect();
    for tag in [0x00, 0x04, 0x05] {
        let mut point: [u8; 33] = rng.bytes();
        point[0] = tag;
        points.push(point);
    }
    let mut accepted = 0;
    for point in &points {
        let theirs = pqsa_ec::decode_point(point);
        let ours = lean::decode_point(point);
        assert_eq!(theirs.is_ok(), ours.is_some(), "{point:02x?}");
        if let Ok(theirs) = theirs {
            accepted += 1;
            assert_eq!(Some(pqsa_ec::address_of(&theirs)), lean::eth_address(point));
        }
    }
    // About half of all x coordinates are on the curve, so both answers are exercised.
    assert!(accepted > 0 && accepted < 64, "{accepted} of 64 decoded");
}

/// The errors of `computeStealthKey` on both sides, `None` where a key came back.
fn compute_errors(
    account: &Account,
    ss_pq: &Bytes32,
    address: &[u8; 20],
    epk_field: &[u8],
    viewing_key: &[u8],
    spending_key: &[u8],
) -> (Option<Error>, Option<MethodError>) {
    (
        compute_stealth_key(address, epk_field, viewing_key, spending_key).err(),
        lean::compute_stealth_key(
            address,
            epk_field,
            viewing_key,
            spending_key,
            &account.ek(),
            ss_pq,
        )
        .err(),
    )
}

/// `computeStealthKey` fails on both sides rather than return a key it should not. Each case
/// carries one fault.
#[test]
fn compute_stealth_key_rejections_agree() {
    let mut accounts = accounts(&mut Rng::new());
    let other_spending_sk = accounts[1].spending_sk();
    let account = accounts.swap_remove(0);
    let ann = account.announce(&account.announce_seeds[0]);
    let (address, epk_field, _) = SchemeId3::announcement_to_bytes(&ann);
    let viewing_key = account.viewing_key();
    let spending_sk = account.spending_sk();
    let ss_pq = account.decapsulate(&ann);
    let errors = |address: &[u8; 20], epk_field: &[u8], viewing_key: &[u8], spending_key: &[u8]| {
        compute_errors(
            &account,
            &ss_pq,
            address,
            epk_field,
            viewing_key,
            spending_key,
        )
    };

    // The positive control: with no fault both sides return a key.
    assert_eq!(
        errors(&address, &epk_field, &viewing_key, &spending_sk),
        (None, None)
    );

    // The derived key does not control the announced address.
    let mismatch = (
        Some(Error::MasterKeyMismatch),
        Some(MethodError::AddressMismatch),
    );
    let mut bad_address = address;
    bad_address[19] ^= 1;
    assert_eq!(
        errors(&bad_address, &epk_field, &viewing_key, &spending_sk),
        mismatch
    );
    assert_eq!(
        errors(&address, &epk_field, &viewing_key, &other_spending_sk),
        mismatch
    );

    // `spendingKey` of 32 bytes that is not a valid scalar.
    for bad in [[0; 32], ORDER, [0xff; 32]] {
        assert_eq!(
            errors(&address, &epk_field, &viewing_key, &bad),
            (
                Some(Error::NoValidScalar),
                Some(MethodError::SpendingScalar)
            )
        );
    }

    // `spendingKey` of another length. `00 ‖ spending_sk` encodes the same integer in 33 bytes,
    // so a reader of any length would return the key for it.
    let long = [&[0][..], &spending_sk].concat();
    for bad in [&long[..], &spending_sk[..31], &spending_sk[1..], &[]] {
        assert_eq!(
            errors(&address, &epk_field, &viewing_key, bad),
            (Some(Error::Malformed), Some(MethodError::SpendingScalar)),
            "spendingKey of {} bytes",
            bad.len()
        );
    }

    // A malformed `ephemeralPubKey` is an error here, where the scanner skips.
    let mut bad_tag = epk_field.clone();
    bad_tag[0] = 0x05;
    for bad in [&epk_field[..1600], &bad_tag, &[]] {
        assert_eq!(
            errors(&address, bad, &viewing_key, &spending_sk),
            (Some(Error::Malformed), Some(MethodError::EphemeralPubKey)),
            "ephemeralPubKey of {} bytes",
            bad.len()
        );
    }

    // `viewingKey` of another length, and one whose scalar is not valid.
    let long = [&viewing_key[..], &[0]].concat();
    for bad in [&viewing_key[..95], &long] {
        assert_eq!(
            errors(&address, &epk_field, bad, &spending_sk),
            (Some(Error::Malformed), Some(MethodError::ViewingKeySize)),
            "viewingKey of {} bytes",
            bad.len()
        );
    }
    for scalar in [[0; 32], ORDER] {
        let bad = [&scalar[..], &viewing_key[32..]].concat();
        assert_eq!(
            errors(&address, &epk_field, &bad, &spending_sk),
            (Some(Error::NoValidScalar), Some(MethodError::ViewingScalar))
        );
    }
}

/// The viewing scalar handed to the scanner. Neither side reduces a value that is not below `n`.
///
/// Zero is a known difference, pinned so that a change on either side is noticed: `pqsa` rejects
/// it when the scanner is bound, and Lean's `scanBytes` accepts it and skips (`scanSecret` in
/// `Scheme3Bytes.lean` says why). `checkStealthAddress` and `computeStealthKey` reject zero on
/// both sides.
#[test]
fn scanner_viewing_scalar_range() {
    let account = accounts(&mut Rng::new()).swap_remove(0);
    let ann = account.announce(&account.announce_seeds[0]);
    let (address, epk_field, metadata) = SchemeId3::announcement_to_bytes(&ann);
    let ss_pq = account.decapsulate(&ann);
    let theirs = |viewing_sk: Bytes32| {
        let mut tracking = account.tracking.clone();
        **tracking.viewing_ec_seed.as_mut().expect("a viewing seed") = viewing_sk;
        SchemeId3::bind(&tracking, &account.meta).err()
    };
    let ours = |viewing_sk: Bytes32| {
        lean::scan(
            &viewing_sk,
            &account.meta_bytes,
            3,
            &address,
            &epk_field,
            &metadata,
            &ss_pq,
        )
    };

    assert_eq!(theirs(account.viewing_sk()), None);
    assert_eq!(ours(account.viewing_sk()), Ok(ScanOutcome::Matched));
    for bad in [ORDER, [0xff; 32]] {
        assert_eq!(theirs(bad), Some(Error::NoValidScalar));
        assert_eq!(ours(bad), Err(ScanError::ViewingScalarNotBelowN));
    }

    assert_eq!(theirs([0; 32]), Some(Error::NoValidScalar));
    assert_eq!(ours([0; 32]), Ok(ScanOutcome::SkipTag));
}
