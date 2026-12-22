# PQ stealth addresses: ERC-8441 proofs

The active target is ERC-8441 schemeId 3 → ML-KEM-1024, as updated in ethereum/ERCs
`c5fab622` (2026-12-22), which moves schemeId 3 to ML-KEM-1024. This checkout
does not establish wire conformance or deployed ML-KEM-1024 behavior.

ML-KEM-768 is retained only as legacy/reference evidence. Dispatch is explicit:
schemeId 3 selects the 1024 profile; unknown IDs and wrong-profile payloads
fail closed, without parsing-based inference.

Repository: <https://github.com/Skanislav/pq-sap>

This repository began as a different design, a scheme-2 ML-KEM-only proposal
with a commitment meta-address. That work, and its decision log, have been
removed from the tree and remain in git history (see `c8aa14f`).

## What is here

| Path | What |
| --- | --- |
| [`lean/`](lean/) | Lean 4 / [VCVio](https://github.com/Verified-zkEVM/VCVio) development: active ML-KEM-1024 schemeId-3 target, legacy 768 evidence, and typed Scheme 3/Scheme 5 scanner and adapter models |
| [`docs/`](docs/) | Design and research notes, indexed by topic |
| [`lean/docs/`](lean/docs/) | Proof explanations, active-security gaps, review handoff, and maintenance notes |

The typed models are described in the [Lean module map](lean/README.md) and
[composable-model design note](lean/docs/composable-scheme-models.md). They do
not claim full ERC wire conformance or prescribe a data carrier for Scheme 3.

## Existing proof results

Every statement is checked by `lake build`; `lean/PqStealth/Axioms.lean` freezes
the axioms of the headline theorems, so a `sorry` or a new axiom fails the build.

- **KEM anonymity (CPA).** Games and advantages for ciphertext anonymity, and the
  unlinkability reduction (`Games`, `KEMAnonymity`).
- **ML-KEM-1024.** Active schemeId-3 target: `MLKEM`, `SPRTwoHop`, and
  `HybridMLKEM` provide 1024-specific two-hop and three-MLWE SPR decompositions,
  plus a conditional passive parallel-hybrid capstone. Honest K-PKE key generation
  and encryption, and internal keygen/encapsulation constructors, have proved
  encoded component sizes 1536 + 32 and 1408 + 160 bytes respectively (1568 bytes
  each). This is not full wire conformance or a byte-to-game bridge. Primitive
  idealizations and simulator residuals remain assumptions; there is no KEM
  IND-CPA-to-MLWE reduction or concrete 1024 security/failure bound.
- **Closed passive unlinkability.** `ClosedUnlinkability` proves
  `mlkem1024_unlinkAdvantage_le_three_mlwe_compressed` conditionally, with both
  shared-secret-hiding terms, auxiliary-key independence, six seeded-MLWE
  advantages, and explicit primitive/key-idealization residuals. The
  compressed-uniform ciphertext makes encoding regularity zero. This is an
  ML-KEM-only result (`StealthScheme.ofKEMFull mlkem1024KEM auxGen`), not the
  ECDH/ML-KEM scheme-3 hybrid: the shared-secret-hiding terms are unreduced KEM
  IND-CPA advantages and `auxKeyIndependence` is unbounded for arbitrary `auxGen`.
  It is not a concrete bound, ANO-CCA result, byte-to-game bridge, or
  wire-conformance claim.
  `HybridCombineLink` separately gives a typed secp256k1/ML-KEM-1024 scheme-3
  bound that reduces only the ciphertext-anonymity term (the secp256k1 leg enters
  solely as a ciphertext free rider); both hybrid shared-secret-hiding terms and
  auxiliary-key independence stay unreduced in that theorem (the `_blinding` corollary below
  replaces it), and no secp256k1 hardness assumption
  or combiner property is used. SEC 2 hypotheses, the ECDH map,
  key-reconstruction functions, and fixed-width packers remain inputs.
- **Address blinding.** `AddressBlinding` bounds `auxKeyIndependence` for an address of the
  ERC-8441 shape `addrOf (P + h(k)·G)` with a total `h` and honest spending keys `s·G`
  (`secp256k1_scheme3_auxKeyIndependence_le`). The bound is the sum of the two
  adversary-dependent `blindingAdvantage` terms, the advantage of a named reduction in
  distinguishing `(viewTag k, h k)` from `(viewTag k, uniform)`. Translation invariance of
  the uniform scalar removes the spending key exactly. This adds no assumption beyond the
  SEC 2 hypotheses (`Nat.Prime p`, annihilation by `n`) that already define the scalar action;
  `Nat.Prime n` is used only by the `HonestSpendingKeys` witness
  (`honestSpendingKeys_spendingPubOfScalar`). The capstone corollary
  `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding` substitutes it for the
  `auxKeyIndependence` term of the active 1024 bound, keeping both shared-secret-hiding terms and
  both ML-KEM idealization hypotheses. It is a conditional reduction to the hash term, not a
  closure of the unlinkability gap.

- **Legacy ML-KEM-768.** Retained only as reference/vector evidence; no longer
  the active schemeId-3 binding.

## Not proved

- **Passive versus active anonymity.** The unlinkability adversary gets no
  decapsulation oracle. Its anonymity term needs only ciphertext-only ANO-CPA.
  The ANO-CCA expression in Lean is exactly the same advantage for the named
  adversary that never queries decapsulation
  (`KEM.anonAdvantage_eq_anoCcaAdvantage_unlinkToANO`).
  No concrete ANO-CCA guarantee is established for the active ML-KEM-1024
  profile or hybrid ANO-CCA. `mlkem768_ANO_CCA_Advantage_le_SPR_CCA` remains
  legacy and is an active decomposition, not a bound on the remaining terms.
  The [match-oracle model](lean/docs/active-security/match-oracle-threat-model.md) likewise
  gives an embedding, not an active security bound.
- **ML-KEM-1024 proof boundary.** Treat correctness/failure probability and
  any unsupported reduction as hypotheses, not established bounds. No
  parameter migration or vector replay by itself proves security, ANO-CCA,
  active detection, byte-to-game correspondence, or wire conformance. The
  ERC now specifies ML-KEM-1024 (ethereum/ERCs `c5fab622`); this checkout does
  not establish wire conformance or deployed 1024 behavior.
- **Packing.** `CombinerPackers.InjOn` with `combinerPackers1024_injOn_witness` (active ML-KEM-1024: `t̂ ‖ ρ` = 1536 + 32 B and `u ‖ v` = 1408 + 160 B, each 1568 B) and `combinerPackers_injOn_witness` (legacy 768) gives injectivity only on size-correct domains; `keygenInternal_mlkem1024_mem` and `encapsInternal_mlkem1024_mem` show honest 1024 outputs lie in them. Off that domain the packers are not injective: a 1535-byte `t̂` and a 1536-byte `t̂` with shifted `ρ` pack to the same 1568 bytes, so the game must reject malformed inputs. A compressed-point codec and a byte-to-game bridge are not proved, and no security bound uses the 1024 witness.
- **Completeness.** `scheme3_completeWithin` bounds missed detections by the hybrid decapsulation
  failure `δ`; component composition gives `δ = δ₁ + δ₂`, and the ECDH leg's `δ₁ = 0`. The
  ML-KEM-1024 failure-probability value is an independent hypothesis; no
  concrete value is asserted here.
- **Detection.** `scheme3_falsePositiveRate_le` bounds false positives by named SPR-CCA,
  SSMT-CCA smoothness, and auxiliary-collision terms. These are formal conditional bounds, not
  vacuous ones. No concrete bound for these terms is established for the legacy
  ML-KEM-768 hybrid; existing ciphertext-only decompositions do not cover the
  active profile's key-including term. `falsePositiveRate_le_of_mlkem1024Reference` gives the same
  conditional shape for the active ML-KEM-1024 adapter, with the sampler, auxiliary collision and
  named advantages left as hypotheses.
- **Blinding indistinguishability.** `AddressBlinding` removes the spending-key dependence of
  `auxKeyIndependence` for the address `addrOf (P + h(k)·G)` but leaves `blindingAdvantage`
  unbounded: the adversary-dependent advantage of telling `(viewTag k, h k)` from
  `(viewTag k, uniform)`. It is a computational term and no numeric estimate is established.
  It cannot be a statistical-distance term: `h` is deterministic on `|K|` secrets and the ideal
  space has about `|ViewTag| · n` points, so the statistical distance is near one. The address
  hash `addrOf` and the point encoding are not modelled. The ERC's partial offset is handled by
  a retry bridge (next bullet), not by the total `h` alone.
- **Offset rejection.** `OffsetRetry` models the ERC's failing `offsetScalar` (zero or `≥ n`
  hash) as a retrying announcement (`KEM.withRetry`, any fuel). The retrying scheme's
  unlinkability advantage is at most the plain scheme's plus `2 * pBad`
  (`unlinkAdvantage_withRetry_le`), where `pBad` bounds the chance that one encapsulation yields
  an invalid offset, for every honest key (`hbad`). `secp256k1_concrete_scheme3_mlkem1024_unlinkAdvantage_le_blinding_retry`
  combines this with the address-blinding capstone, taking the total scalar `offsetTotal`. `pBad`
  is a hypothesis; no value is proved. `2^256 − n + 1` of the `2^256` digests fail, and the ERC
  itself says "below 2^-127" for a uniformly random digest, which `hbad` does not establish for
  SHA-256 on honest shared secrets, for every honest key. If every attempt fails, the model
  publishes the last one with offset `0`, which is the address of the registered spending key; the
  ERC never publishes that, and the bound covers it. The ERC's unbounded redraw is not modelled.
- **Legacy SPR results.** Explicit ML-KEM-768 results remain conditional on
  their named assumptions; they do not prove an active concrete-to-ROM bridge
  or bound the active detection theorem's key-including SPR-CCA term.
- **Byte-to-game correspondence.** The byte combiner is a deterministic SHA3-256 function. The
  proof that the preimage determines inputs on the restricted witness domain does not establish
  injectivity for all queries or a byte-to-tuple oracle game equivalence. No end-to-end
  wire-to-game transfer or live concrete-to-ROM bridge is proved.
- **secp256k1.** `Nat.Prime p`, `Nat.Prime n` and annihilation by `n` remain explicit
  hypotheses. Key generation and encapsulation sample nonzero scalars, and decapsulation
  rejects identity ciphertexts. The proof does not implement compressed-point decoding.
- Timing and other side channels are not modeled.

## Build and check

```sh
cd lean
lake exe cache get      # Mathlib oleans only; VCVio compiles from source
lake build              # a cold build takes hours
python3 scripts/check_citations.py
```

For local checkouts with the worktree-cache devcontainer setup, run `pqbuild`
from your Git worktree instead of building on the host bind mount. This
devcontainer setup is not included in the repository. Rebuild and recreate
your local devcontainer once to attach the shared Lake cache volume. The first
build with an empty cache can still be cold; later worktrees on the same
Docker engine reuse matching proof and dependency artifacts. Each worktree
keeps its own staged sources and build directory, including its own copy of
the prebuilt Mathlib seed when it uses the image's pins.

Use `pqbuild` or `pqsync lake …` for commands that use this cache: these
entrypoints serialize cache access across worktrees. For a worktree with a
different dependency pin, run `pqsync lake exe cache get` first if its
Mathlib artifacts are not already available.

CI runs `lake build` and rejects any `sorry` or warning under `lean/PqStealth/`.
Never `lake update` casually: the pin is reviewed; see
[`lean/docs/maintenance/vcvio-pin.md`](lean/docs/maintenance/vcvio-pin.md).

Contributor and agent conventions are in [`AGENTS.md`](AGENTS.md).
