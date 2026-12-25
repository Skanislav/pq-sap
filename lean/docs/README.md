# Lean proof and maintenance documentation

Start with the [Lean package overview](../README.md) for the module map and verification commands. The repository-level [README](../../README.md) is the authoritative summary of proved results and limitations.

## Specification map

- [`spec/map/`](spec/map/) — ERC-8441 (`c5fab622`, pinned in [`spec/erc-8441.md`](spec/erc-8441.md)) clause by clause against the Lean development: what is proved, what holds only in the typed model, what is replayed on the pinned vectors, what has no Lean counterpart, and what is out of scope for a Lean statement. One TOML file per section; each row quotes the ERC text it covers and cites declarations by file and name. `python3 lean/scripts/build_spec_page.py` validates the rows and writes `spec/erc8441.html` (not tracked), the ERC text with every mapped passage linked to its rows and Lean statements. CI publishes the page built from `main` as the [annotated ERC-8441](https://skanislav.github.io/pq-sap/erc8441.html) and attaches it to every run as the `erc8441-annotated` artifact.

## Proof explanations

These notes explain results represented in the Lean development. The results remain conditional where their stated assumptions require it.

- [`proofs/erc8441-byte-layer-link.md`](proofs/erc8441-byte-layer-link.md) — byte layer, scanner and byte-to-game bridges; not full wire conformance.
- [`proofs/sec2-and-kernel-evidence.md`](proofs/sec2-and-kernel-evidence.md) — secp256k1 primality, point count and annihilation; kernel-checked vector rows and the remaining `native_decide` rows.
- [`proofs/erc-sender-scanner-timing.md`](proofs/erc-sender-scanner-timing.md) — ERC rejection sampler, attempt count, ERC scanner and the scan-stage timing model.
- [`proofs/rom-passive-closure.md`](proofs/rom-passive-closure.md) — scheme 3 with random-oracle hashes: the unlinkability bound of the retrying sender, false positives on honest announcements, and the key-collision term.
- [`proofs/kem-generic-security.md`](proofs/kem-generic-security.md) — KEM-generic security layer and scope.
- [`proofs/spr-two-hop.md`](proofs/spr-two-hop.md) — SPR and two-hop MLWE anonymity reduction, including assumptions and gaps.
- [`proofs/unintended-key-bound.md`](proofs/unintended-key-bound.md) — unintended-key reduction and remaining assumptions.

## Active security

These documents state the active-security results and their remaining ML-KEM-1024 terms.

- [`active-security/fo-anonymity-lift.md`](active-security/fo-anonymity-lift.md) — design analysis of CCA-context SPR terms.
- [`active-security/match-oracle-threat-model.md`](active-security/match-oracle-threat-model.md) — match-oracle model and its bound through hybrid ANO-CCA.
- [`active-security/cca-hybrid-anonymity.md`](active-security/cca-hybrid-anonymity.md) — proof structure of hybrid CCA anonymity.
- [`active-security/cca-hybrid-statement.md`](active-security/cca-hybrid-statement.md) — the proved hybrid ANO-CCA statement and its open ML-KEM-1024 terms.

## Review handoff

- [`handoff/review-handoff.md`](handoff/review-handoff.md) — reviewer-oriented summary of scope, status, and limitations.

## Maintenance and history

- [`maintenance/tooling.md`](maintenance/tooling.md) — Lean tooling and local verification entry points.
- [`maintenance/spec-page.md`](maintenance/spec-page.md) — updating the annotated ERC-8441 page: map rows, quotes, a new ERC revision, publishing from a fork.
- [`maintenance/vcvio-pin.md`](maintenance/vcvio-pin.md) — pinned VCVio revision and reviewed upgrade procedure.
- [`maintenance/ethlib-pin.md`](maintenance/ethlib-pin.md) — pinned EthLib revision, what PqStealth imports from it, what it does not and why, and the bump procedure.
- [`maintenance/vcvio-upstream.md`](maintenance/vcvio-upstream.md) — upstream gap/status notes scoped to the pinned revision.
- [`maintenance/migration-notes-vcvio-1f43ff5.md`](maintenance/migration-notes-vcvio-1f43ff5.md) — dated migration record; historical context, not current guidance.

## Contributing

- [`CONTRIBUTING.md`](../../CONTRIBUTING.md) — contribution requirements.
- [`docs/contributing/docstrings.md`](../../docs/contributing/docstrings.md) — Lean docstring layout.
