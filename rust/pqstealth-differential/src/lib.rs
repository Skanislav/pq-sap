//! Differential tests of the Rust ERC-8441 schemeId-3 implementation against the Lean model
//! (`pqstealth-lean`). The tests are in `tests/`; this crate exports nothing.
//!
//! The implementation under test is the `pqsa-*` crates of
//! `namnc/pq-stealth-scheme3-public` at commit `8b28d49add7d9fc510ee67ad40272ef5448cdcea`
//! (ML-KEM-1024). `kohaku-stealth` in kohaku-rs re-exports these crates, at an ML-KEM-768
//! revision; the dependency switches to `kohaku-stealth` once kohaku-rs pins an ML-KEM-1024
//! revision.
//!
//! What the tests give is differential evidence on sampled inputs: the two sides agree on the
//! inputs tried. ML-KEM values are computed by the Rust side and handed to the model.
