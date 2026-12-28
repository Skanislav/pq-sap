//! Replay of rows of the pinned fixtures `python/erc8441_ref/data/1024/section-{1,2}.json`
//! through the Lean model. ML-KEM values are the fixtures'.

use pqstealth_lean::{
    self as lean, GenerateError, KeygenError, MethodError, ScanError, ScanOutcome,
};

mod common;
use common::{array, bytes, vector};

#[test]
fn v1_01_offset_scalar() {
    let row = vector(1, "V1-01");
    assert_eq!(
        lean::offset_scalar(&bytes(&row["given"]["ss"])),
        Some(array(&bytes(&row["expect"]["offset"])))
    );
}

#[test]
fn v1_07_view_tag() {
    let row = vector(1, "V1-07");
    assert_eq!(
        vec![lean::view_tag(&bytes(&row["given"]["ss"]))],
        bytes(&row["expect"]["view_tag"])
    );
}

#[test]
fn v3_01_seed_length() {
    let row = vector(2, "V3-01");
    let split = |len: &str| lean::seed_split(&bytes(&row["given"]["seeds"][len])).map(drop);
    assert_eq!(split("128"), Ok(()));
    assert_eq!(split("96"), Err(KeygenError::SeedLength));
    assert_eq!(split("127"), Err(KeygenError::SeedLength));
}

#[test]
fn v3_06_hybrid_combine() {
    let row = vector(2, "V3-06");
    let part = |name: &str| bytes(&row["given"]["parts"][name]);
    let ss = lean::hybrid_combine(
        &part("ss_ec"),
        &part("ss_pq"),
        &part("epk"),
        &part("ct"),
        &part("viewing_pk_ec"),
        &part("ek"),
    );
    assert_eq!(ss.to_vec(), bytes(&row["expect"]["ss"]));
}

#[test]
fn v3_09_keygen() {
    let row = vector(2, "V3-09");
    let expect = &row["expect"];
    let seeds = lean::seed_split(&bytes(&row["given"]["keygen_seed"])).expect("accepted seed");
    assert_eq!(seeds.spending_sk.to_vec(), bytes(&expect["master"]));
    assert_eq!(
        [seeds.viewing_sk, seeds.d, seeds.z].concat(),
        bytes(&expect["tracking"])
    );
    assert_eq!(
        lean::public_key(&seeds.spending_sk),
        Some(array(&bytes(&expect["spending_pk"])))
    );
    assert_eq!(
        lean::public_key(&seeds.viewing_sk),
        Some(array(&bytes(&expect["viewing_pk_ec"])))
    );
}

#[test]
fn v3_10_seed_scalars() {
    let row = vector(2, "V3-10");
    let split = |name: &str| lean::seed_split(&bytes(&row["given"]["seeds"][name])).map(drop);
    assert_eq!(split("spending_seed_0"), Err(KeygenError::SpendingScalar));
    assert_eq!(split("spending_seed_n"), Err(KeygenError::SpendingScalar));
    assert_eq!(split("spending_seed_n_minus_1"), Ok(()));
    assert_eq!(split("viewing_ec_seed_0"), Err(KeygenError::ViewingScalar));
}

#[test]
fn v3_11_meta_address_length() {
    let row = vector(2, "V3-11");
    let meta = |len: &str| bytes(&row["given"]["meta_addresses"][len]);
    assert_eq!(lean::decode_meta_address(&meta("1633")), None);
    assert_eq!(lean::decode_meta_address(&meta("1634")), Some(meta("1634")));
    assert_eq!(lean::decode_meta_address(&meta("1635")), None);
}

#[test]
fn v3_12_meta_address_points() {
    let row = vector(2, "V3-12");
    let nonpoint = bytes(&row["given"]["meta_address_nonpoint"]);
    let valid = bytes(&row["given"]["meta_address_valid"]);
    assert_eq!(lean::decode_meta_address(&nonpoint), None);
    assert_eq!(lean::decode_meta_address(&valid), Some(valid.clone()));
}

#[test]
fn v3_13_eth_address() {
    let row = vector(2, "V3-13");
    assert_eq!(
        lean::eth_address(&bytes(&row["given"]["stealth_pk_compressed"])),
        Some(array(&bytes(&row["expect"]["address"])))
    );
}

/// The recipient of rows V3-14 and V3-17 and the fixed parts of the scan.
struct Recipient {
    viewing_sk: [u8; 32],
    meta: Vec<u8>,
    ephemeral_pub_key: Vec<u8>,
    ss_pq: [u8; 32],
}

impl Recipient {
    fn of(row: &serde_json::Value) -> Self {
        let given = &row["given"];
        Self {
            viewing_sk: array(&bytes(&given["viewing_ec"])),
            meta: [
                bytes(&given["spending_pk"]),
                bytes(&given["viewing_pk_ec"]),
                bytes(&given["ek"]),
            ]
            .concat(),
            ephemeral_pub_key: bytes(&given["announcement"]["ephemeralPubKey"]),
            ss_pq: array(&bytes(&row["expect"]["ss_pq"])),
        }
    }

    fn scan(&self, stealth_address: &[u8], metadata: &[u8]) -> Result<ScanOutcome, ScanError> {
        self.scan_field(stealth_address, &self.ephemeral_pub_key, metadata)
    }

    /// The scan of another `ephemeralPubKey` field for this recipient.
    fn scan_field(
        &self,
        stealth_address: &[u8],
        ephemeral_pub_key: &[u8],
        metadata: &[u8],
    ) -> Result<ScanOutcome, ScanError> {
        lean::scan(
            &self.viewing_sk,
            &self.meta,
            3,
            stealth_address,
            ephemeral_pub_key,
            metadata,
            &self.ss_pq,
        )
    }
}

#[test]
fn v3_14_view_tag_mismatch() {
    let row = vector(2, "V3-14");
    let recipient = Recipient::of(&row);
    let ann = &row["given"]["announcement"];
    let address = bytes(&ann["stealthAddress"]);
    assert_eq!(
        recipient.scan(&address, &bytes(&ann["metadata"])),
        Ok(ScanOutcome::SkipTag)
    );
    assert_eq!(
        recipient.scan(&address, &bytes(&row["expect"]["derived_view_tag"])),
        Ok(ScanOutcome::Matched)
    );
}

#[test]
fn v3_17_address_decides() {
    let row = vector(2, "V3-17");
    let recipient = Recipient::of(&row);
    let given = &row["given"];
    let metadata = bytes(&given["announcement"]["metadata"]);
    assert_eq!(
        recipient.scan(&bytes(&given["stealthAddress_honest"]), &metadata),
        Ok(ScanOutcome::Matched)
    );
    assert_eq!(
        recipient.scan(&bytes(&given["stealthAddress_lie"]), &metadata),
        Ok(ScanOutcome::SkipAddress)
    );
}

/// The row names no recipient, since a skip at entry does not depend on one. V3-17's stands in.
#[test]
fn v3_18_bad_ephemeral_points() {
    let row = vector(2, "V3-18");
    let given = &row["given"];
    let other = vector(2, "V3-17");
    let recipient = Recipient::of(&other);
    let address = bytes(&other["given"]["stealthAddress_honest"]);
    let metadata = bytes(&given["metadata"]);
    let keys = given["ephemeralPubKeys"].as_object().expect("an object");
    assert_eq!(keys.len(), 5);
    for (name, key) in keys {
        let field = bytes(key);
        assert_eq!(field.len(), 1601, "{name}");
        assert_eq!(lean::decode_point(&field[..33]), None, "{name}");
        assert_eq!(
            recipient.scan_field(&address, &field, &metadata),
            Ok(ScanOutcome::SkipEntry),
            "{name}"
        );
    }
    let honest = bytes(&given["honest_ephemeralPubKey"]);
    assert!(lean::decode_point(&honest[..33]).is_some());
    // Processed: it passes the entry stage. A later stage skips it, the recipient being another's.
    let outcome = recipient.scan_field(&address, &honest, &metadata);
    assert!(
        matches!(
            outcome,
            Ok(ScanOutcome::SkipTag | ScanOutcome::SkipOffset | ScanOutcome::SkipAddress)
        ),
        "{outcome:?}"
    );
}

#[test]
fn v3_19_ek_check() {
    let row = vector(2, "V3-19");
    let invalid = bytes(&row["given"]["meta_address_invalid_ek"]);
    let valid = bytes(&row["given"]["meta_address_valid_ek"]);
    for (meta, accepted) in [(&invalid, false), (&valid, true)] {
        assert_eq!(lean::decode_meta_address(meta).as_ref(), Some(meta));
        assert_eq!(lean::ek_check(&array(&meta[66..])), accepted);
    }
    assert_eq!(
        lean::generate_stealth_address(&invalid, &[0x22; 32], &[0; 1568], &[0; 32]).map(drop),
        Err(GenerateError::Model(MethodError::EkRejected))
    );
}

#[test]
fn v3_20_announcements() {
    let row = vector(2, "V3-20");
    for tc in ["85", "88", "90", "93", "98"] {
        let given = &row["given"][tc];
        let expect = &row["expect"][tc];
        let ann = &expect["announcement"];
        let meta = bytes(&expect["meta_address"]);
        let ek: [u8; 1568] = array(&meta[66..]);
        let address = bytes(&ann["stealthAddress"]);
        let ephemeral_pub_key = bytes(&ann["ephemeralPubKey"]);
        let metadata = bytes(&ann["metadata"]);
        let ct: [u8; 1568] = array(&ephemeral_pub_key[33..]);
        let ss_pq: [u8; 32] = array(&bytes(&expect["ss_pq"]));
        let tracking = bytes(&expect["tracking"]);
        let master = bytes(&expect["master"]);

        let seeds = lean::seed_split(&bytes(&given["keygen_seed"])).expect("accepted seed");
        assert_eq!(seeds.spending_sk.to_vec(), master, "{tc}");
        assert_eq!(
            [seeds.viewing_sk, seeds.d, seeds.z].concat(),
            tracking,
            "{tc}"
        );
        assert_eq!(
            lean::public_key(&seeds.spending_sk),
            Some(array(&meta[..33])),
            "{tc}"
        );
        assert_eq!(
            lean::public_key(&seeds.viewing_sk),
            Some(array(&meta[33..66])),
            "{tc}"
        );
        assert_eq!(lean::decode_meta_address(&meta), Some(meta.clone()), "{tc}");
        assert!(lean::ek_check(&ek), "{tc}");

        let esk: [u8; 32] = array(&bytes(&given["announce_seed"])[..32]);
        let generated =
            lean::generate_stealth_address(&meta, &esk, &ct, &ss_pq).expect("announcement");
        assert_eq!(generated.stealth_address.to_vec(), address, "{tc}");
        assert_eq!(generated.ephemeral_pub_key, ephemeral_pub_key, "{tc}");
        assert_eq!(generated.view_tag, metadata[0], "{tc}");

        assert_eq!(lean::view_tag(&bytes(&expect["ss"])), metadata[0], "{tc}");
        assert_eq!(
            lean::scan(
                &seeds.viewing_sk,
                &meta,
                3,
                &address,
                &ephemeral_pub_key,
                &metadata,
                &ss_pq
            ),
            Ok(ScanOutcome::Matched),
            "{tc}"
        );
        assert_eq!(
            lean::check_stealth_address(
                &address,
                &ephemeral_pub_key,
                &tracking,
                &meta[..33],
                &ek,
                &ss_pq
            ),
            Ok(true),
            "{tc}"
        );
        assert_eq!(
            lean::compute_stealth_key(
                &address,
                &ephemeral_pub_key,
                &tracking,
                &master,
                &ek,
                &ss_pq
            ),
            Ok(array(&bytes(&expect["stealth_sk"]))),
            "{tc}"
        );
    }
}
