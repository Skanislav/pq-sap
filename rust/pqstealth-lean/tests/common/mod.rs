//! Readers for the pinned ERC-8441 fixtures. Values are hex strings without `0x`.

use serde_json::Value;

/// Row `id` of `python/erc8441_ref/data/1024/section-{section}.json`.
pub fn vector(section: u8, id: &str) -> Value {
    let path = format!(
        "{}/../../python/erc8441_ref/data/1024/section-{section}.json",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let mut file: Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{path}: {e}"));
    let row = file["vectors"][id].take();
    assert!(!row.is_null(), "{path} has no row {id}");
    row
}

pub fn bytes(value: &Value) -> Vec<u8> {
    let text = value
        .as_str()
        .unwrap_or_else(|| panic!("not a hex string: {value}"));
    hex::decode(text).unwrap_or_else(|e| panic!("{e}: {text}"))
}

pub fn array<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes
        .try_into()
        .unwrap_or_else(|_| panic!("expected {N} bytes, got {}", bytes.len()))
}
