# Research and design notes

This tree contains supporting design material for the ERC-8441 scheme-3 work, and the contributor guides in `contributing/`. The repository-level [`README.md`](../README.md) is authoritative for what the formal development proves and does not prove; these notes do not change that status.

## Design and review

- [`design/flexible-kem-schema.md`](design/flexible-kem-schema.md) — proposed KEM-generic receiving-side schema and its proof boundaries.
- [`design/swappable-kem-review.md`](design/swappable-kem-review.md) — external-review notes on the KEM-generic unlinkability layer and hybrid results.

## Research record

- [`research/kem-agility.md`](research/kem-agility.md) — KEM profile reuse and agility considerations.
- [`research/pairwise-mode.md`](research/pairwise-mode.md) — design analysis of pairwise-mode randomness reuse.
- [`research/xwing-hybrid-kem.md`](research/xwing-hybrid-kem.md) — dated X-Wing comparison and design decision.
- [`research/vcvio-mlkem-gap-analysis.md`](research/vcvio-mlkem-gap-analysis.md) — dated VCVio/ML-KEM gap snapshot; historical analysis, not a current status authority.

Research notes may be dated or superseded. For current proof claims and gaps, use the root README and the Lean documentation index.

## Contributing

- [`contributing/writing.md`](contributing/writing.md) — writing guide for docs, comments, commits and pull request text.
- [`contributing/docstrings.md`](contributing/docstrings.md) — Lean module and declaration docstring layout.
- [`contributing/vocabulary.md`](contributing/vocabulary.md) — project terms and words to avoid.
