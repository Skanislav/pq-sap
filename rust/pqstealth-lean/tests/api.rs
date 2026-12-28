//! Behaviour of the bindings themselves: a known answer, lengths, schemeId dispatch, faults of the
//! recipient's keys in `scan`, and calls from several threads.

use pqstealth_lean::{self as lean, KeygenError, MethodError, ScanError, ScanOutcome};

mod common;

/// The secp256k1 group order, big-endian.
const ORDER: [u8; 32] = [
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe,
    0xba, 0xae, 0xdc, 0xe6, 0xaf, 0x48, 0xa0, 0x3b, 0xbf, 0xd2, 0x5e, 0x8c, 0xd0, 0x36, 0x41, 0x41,
];

/// Payment 85 of fixture row V3-20: a recipient and an announcement that matches it.
struct Payment {
    meta: Vec<u8>,
    /// `viewing_sk ‖ d ‖ z`, 96 bytes.
    tracking: Vec<u8>,
    address: Vec<u8>,
    ephemeral_pub_key: Vec<u8>,
    metadata: Vec<u8>,
    ss_pq: [u8; 32],
}

impl Payment {
    fn load() -> Self {
        let row = common::vector(2, "V3-20");
        let case = &row["expect"]["85"];
        let ann = &case["announcement"];
        Self {
            meta: common::bytes(&case["meta_address"]),
            tracking: common::bytes(&case["tracking"]),
            address: common::bytes(&ann["stealthAddress"]),
            ephemeral_pub_key: common::bytes(&ann["ephemeralPubKey"]),
            metadata: common::bytes(&ann["metadata"]),
            ss_pq: common::array(&common::bytes(&case["ss_pq"])),
        }
    }

    fn viewing_sk(&self) -> [u8; 32] {
        common::array(&self.tracking[..32])
    }

    fn scan(
        &self,
        viewing_sk: &[u8; 32],
        meta: &[u8],
        scheme_id: u64,
        ephemeral_pub_key: &[u8],
        metadata: &[u8],
    ) -> Result<ScanOutcome, ScanError> {
        lean::scan(
            viewing_sk,
            meta,
            scheme_id,
            &self.address,
            ephemeral_pub_key,
            metadata,
            &self.ss_pq,
        )
    }
}

#[test]
fn sha256_known_answer() {
    assert_eq!(
        hex::encode(lean::sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

/// Each rejected input is an accepted one cut or padded by a byte, so the length is its only
/// fault.
#[test]
fn wrong_lengths_are_rejections() {
    let p = Payment::load();

    assert_eq!(lean::decode_meta_address(&p.meta), Some(p.meta.clone()));
    let long = [&p.meta[..], &[0]].concat();
    for bad in [&[][..], &p.meta[..1633], &long] {
        assert_eq!(
            lean::decode_meta_address(bad),
            None,
            "meta-address of {} bytes",
            bad.len()
        );
    }

    assert!(lean::decode_point(&p.meta[..33]).is_some());
    for bad in [&p.meta[..32], &p.meta[..34]] {
        assert_eq!(
            lean::decode_point(bad),
            None,
            "point of {} bytes",
            bad.len()
        );
    }

    assert_eq!(
        lean::seed_split(&[1; 127]).err(),
        Some(KeygenError::SeedLength)
    );

    let check = |viewing_key: &[u8]| {
        lean::check_stealth_address(
            &p.address,
            &p.ephemeral_pub_key,
            viewing_key,
            &p.meta[..33],
            &common::array(&p.meta[66..]),
            &p.ss_pq,
        )
    };
    assert_eq!(check(&p.tracking), Ok(true));
    let long = [&p.tracking[..], &[0]].concat();
    for bad in [&p.tracking[..95], &long] {
        assert_eq!(
            check(bad),
            Err(MethodError::ViewingKeySize),
            "viewing key of {} bytes",
            bad.len()
        );
    }
}

/// An announcement that fails every entry check is a skip at schemeId 3 and is not read under
/// any other schemeId.
#[test]
fn scan_dispatches_on_the_scheme_id_before_parsing() {
    let p = Payment::load();
    let viewing_sk = p.viewing_sk();
    let scan = |scheme_id: u64, ephemeral_pub_key: &[u8], metadata: &[u8]| {
        p.scan(&viewing_sk, &p.meta, scheme_id, ephemeral_pub_key, metadata)
    };

    assert_eq!(
        scan(3, &p.ephemeral_pub_key, &p.metadata),
        Ok(ScanOutcome::Matched)
    );
    assert_eq!(scan(3, &[], &[]), Ok(ScanOutcome::SkipEntry));
    for scheme_id in [0, 1, 2, 4, u64::MAX] {
        assert_eq!(
            scan(scheme_id, &[], &[]),
            Ok(ScanOutcome::NotScheme3),
            "schemeId {scheme_id}"
        );
        assert_eq!(
            scan(scheme_id, &p.ephemeral_pub_key, &p.metadata),
            Ok(ScanOutcome::NotScheme3),
            "schemeId {scheme_id}"
        );
    }
}

/// The meta-address and the viewing scalar are the recipient's own keys, not announcement data:
/// a fault in one is an error at every schemeId.
#[test]
fn scan_reports_faults_of_the_recipients_keys() {
    let p = Payment::load();
    let viewing_sk = p.viewing_sk();
    let scan = |viewing_sk: &[u8; 32], meta: &[u8], scheme_id: u64| {
        p.scan(
            viewing_sk,
            meta,
            scheme_id,
            &p.ephemeral_pub_key,
            &p.metadata,
        )
    };

    for scheme_id in [2, 3] {
        assert_eq!(
            scan(&viewing_sk, &p.meta[..1633], scheme_id),
            Err(ScanError::MetaAddress),
            "schemeId {scheme_id}"
        );
        for bad in [ORDER, [0xff; 32]] {
            assert_eq!(
                scan(&bad, &p.meta, scheme_id),
                Err(ScanError::ViewingScalarNotBelowN),
                "schemeId {scheme_id}"
            );
        }
    }

    // `n − 1` is a value of the argument type: the scan runs, and skips another's announcement.
    let mut below = ORDER;
    below[31] -= 1;
    let outcome = scan(&below, &p.meta, 3);
    assert!(
        matches!(outcome, Ok(o) if o != ScanOutcome::Matched),
        "{outcome:?}"
    );
}

#[test]
fn calls_from_many_threads() {
    let inputs: Vec<(Vec<u8>, [u8; 32])> = (0..8u8)
        .map(|i| {
            let input = vec![i; 1024];
            let digest = lean::sha256(&input);
            (input, digest)
        })
        .collect();
    std::thread::scope(|scope| {
        for (input, digest) in &inputs {
            scope.spawn(move || {
                for _ in 0..50 {
                    assert_eq!(lean::sha256(input), *digest);
                }
            });
        }
    });
}
