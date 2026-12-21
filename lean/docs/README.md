# Lean proof and maintenance documentation

Start with the [Lean package overview](../README.md) for the module map and verification commands. The repository-level [README](../../README.md) is the authoritative summary of proved results and limitations.

## Proof explanations

These notes explain results represented in the Lean development. The results remain conditional where their stated assumptions require it.

- [`proofs/erc8441-byte-layer-link.md`](proofs/erc8441-byte-layer-link.md) — byte-combiner link and its restricted-domain boundary; not an end-to-end wire-to-game correspondence.
- [`proofs/kem-generic-security.md`](proofs/kem-generic-security.md) — KEM-generic security layer and scope.
- [`proofs/spr-two-hop.md`](proofs/spr-two-hop.md) — SPR and two-hop MLWE anonymity reduction, including assumptions and gaps.
- [`proofs/unintended-key-bound.md`](proofs/unintended-key-bound.md) — unintended-key reduction and remaining assumptions.

## Active-security design and open gaps

These documents analyze limits and candidate directions; they do not establish the missing active-security bounds.

- [`active-security/fo-anonymity-lift.md`](active-security/fo-anonymity-lift.md) — design analysis of CCA-context SPR terms.
- [`active-security/match-oracle-threat-model.md`](active-security/match-oracle-threat-model.md) — match-oracle model and residual active-security threat.
- [`active-security/cca-hybrid-anonymity.md`](active-security/cca-hybrid-anonymity.md) — parked analysis of hybrid CCA anonymity.
- [`active-security/cca-hybrid-statement.md`](active-security/cca-hybrid-statement.md) — provisional statement; its main inequality is unfinished and outside the compiled proof set.

## Review handoff

- [`handoff/review-handoff.md`](handoff/review-handoff.md) — reviewer-oriented summary of scope, status, and limitations.

## Maintenance and history

- [`maintenance/tooling.md`](maintenance/tooling.md) — Lean tooling and local verification entry points.
- [`maintenance/vcvio-pin.md`](maintenance/vcvio-pin.md) — pinned VCVio revision and reviewed upgrade procedure.
- [`maintenance/vcvio-upstream.md`](maintenance/vcvio-upstream.md) — upstream gap/status notes scoped to the pinned revision.
- [`maintenance/migration-notes-vcvio-1f43ff5.md`](maintenance/migration-notes-vcvio-1f43ff5.md) — dated migration record; historical context, not current guidance.
