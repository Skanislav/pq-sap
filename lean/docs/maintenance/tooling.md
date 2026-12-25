# Lean tooling and maintainer workflow

This material supports the proof library. It is not part of the ERC wire
specification and does not add ERC conformance requirements. For the review
path, start with the [top-level README](../../../README.md).

| Material | Purpose |
| --- | --- |
| [Lean overview](../../README.md) | Current module classification and build checks |
| [VCVio pin](vcvio-pin.md) | Dependency upgrade procedure and historical validation records |
| [EthLib pin](ethlib-pin.md) | Pinned EthLib revision, imported modules, missing bridges and bump procedure |
| [Upstream notes](vcvio-upstream.md) | Framework gaps and proposed contributions |
| `scripts/check_citations.py` | Resolves supported source-range citations |
| `scripts/check_writing.py` | Advisory wording suggestions from PolyFun's pinned writing checker; see the [writing guide](../../../docs/contributing/writing.md#the-checker) |
| `scripts/spec_map.py` | Validates the ERC-8441 clause map: pinned ERC hash, every quote found once, every cited declaration present |
| `scripts/build_spec_page.py` | Validates the map and writes the annotated ERC page (`docs/spec/erc8441.html`, git-ignored); CI publishes it from `main` to GitHub Pages and attaches it to every run as an artifact. See [updating the page](spec-page.md) |
