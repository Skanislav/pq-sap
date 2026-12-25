//! Behaviour of the bindings themselves: a known answer, malformed lengths, schemeId dispatch and
//! calls from several threads.

use pqstealth_lean as lean;

mod common;

#[test]
fn sha256_known_answer() {
    assert_eq!(
        hex::encode(lean::sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
}

#[test]
fn wrong_lengths_are_rejections() {
    for len in [0, 1633, 1635] {
        assert_eq!(
            lean::decode_meta_address(&vec![0; len]),
            None,
            "length {len}"
        );
    }
    assert_eq!(lean::decode_point(&[2; 32]), None);
    assert_eq!(
        lean::seed_split(&[1; 127]).err(),
        Some(lean::KeygenError::SeedLength)
    );
    assert_eq!(
        lean::check_stealth_address(
            &[0; 20], &[0; 1601], &[0; 95], &[0; 33], &[0; 1568], &[0; 32]
        ),
        Err(lean::MethodError::ViewingKeySize)
    );
}

#[test]
fn scan_dispatches_on_the_scheme_id_first() {
    let row = common::vector(2, "V3-20");
    let case = &row["expect"]["85"];
    let ann = &case["announcement"];
    let viewing_sk: [u8; 32] = common::array(&common::bytes(&case["tracking"])[..32]);
    let outcome = lean::scan(
        &viewing_sk,
        &common::bytes(&case["meta_address"]),
        2,
        &common::bytes(&ann["stealthAddress"]),
        &common::bytes(&ann["ephemeralPubKey"]),
        &common::bytes(&ann["metadata"]),
        &common::array(&common::bytes(&case["ss_pq"])),
    );
    assert_eq!(outcome, Some(lean::ScanOutcome::NotScheme3));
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
