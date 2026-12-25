# VCVio upstream gaps and status

> Status checked against this repository's pinned VCVio revision `0607939f`
> (2026-12-25; Lean `v4.36.0`), from the pinned source. Pull request and issue
> states are as of 2026-12-25. This is not a claim about VCVio `main` after the
> pin. See [`vcvio-pin.md`](vcvio-pin.md) for the pin and bump procedure.
>
> Names such as `DKSAP`, `BlindingROM`, `MultiUnlink`, `Soundness` and
> `ROMUpToBad` may refer to scheme-2 modules removed from this tree. Those are
> historical records, not active dependencies.

This ledger records last-known and verified claims: work available upstream,
work still carried locally, and historical asks that no longer apply to the
current scheme-3 development. Item numbers are stable, so they are not
consecutive within a section. Upstream line numbers refer to the pin.

## Still carried locally at the pin

**1. Concrete ML-KEM `DecidableEq` instances: supplied upstream, local copies
still carried.** `LatticeCrypto/MLKEM/Concrete/Encoding.lean:1080,1084,1088`
gives the instances for `EncodedTHat`, `EncodedU` and `EncodedV` of
`concreteEncoding params`, for every parameter set (VCVio
[#583](https://github.com/Verified-zkEVM/VCVio/pull/583), merged). The ML-KEM-768 and
ML-KEM-1024 copies at `PqStealth/MLKEM/MLKEM.lean:50-70` duplicate them. No build
has checked the tree without the local copies.

**3. Concrete polynomial-ring sampling instances: supplied upstream, local
copies still carried.** `LatticeCrypto/Ring/Sampling.lean:44,50` gives
`SampleableType` for the polynomial and transform-domain carriers, and
`LatticeCrypto/MLKEM/Arithmetic.lean:49` gives `NeZero modulus` (VCVio
[#582](https://github.com/Verified-zkEVM/VCVio/pull/582), merged). The local
instances for the modulus, `Rq` and `Tq` are at `MLKEM/MLKEM.lean:151,155,159`.
They are built differently: the local `Rq` instance samples the coefficient
vector directly, and upstream transports a uniform coefficient function through
`PolyBackend.equivPi`. No build has checked the tree without the local copies.

**4. Decision-MLWE advantage bridge and hybrid probability lemmas.** Upstream has
`NoisyLearning.advantage_eq_boolDist`, stated in `ℝ≥0∞`, at
`VCVio/CryptoFoundations/HardnessAssumptions/NoisyLearning.lean:158`. The local
`LearningWithErrors.advantage_eq_boolDistAdvantage` at
`MLKEM/SPRTwoHop/Hops.lean:57` is its `.toReal` form and is proved from it. The
real-valued `boolDistAdvantage` and `boolBiasAdvantage` in
`Foundations/Advantage.lean` and the uniform-branch lemma in `KEM/Games.lean`
remain local.

**5. KEM-level ML-KEM IND-CPA reduction.** The pin has no KEM-level ML-KEM
security theorem:

- `LatticeCrypto/MLKEM/Security.lean` declares only `prfJ` and `foKEMScheme`.
- `LatticeCrypto/MLKEM/SecurityINDCPA.lean` bounds the IND-CPA advantage of
  `idealKPKE`, which has a uniform matrix and directly sampled noise. It does not
  cover the seed-expanded K-PKE of FIPS 203.
- The generic T-transform OW-PCVA bound is available
  (`TTransform.OW_PCVA_Advantage_le`), but no U-transform or composed
  Fujisaki–Okamoto security bound is.

Open pull requests [#1602](https://github.com/Verified-zkEVM/VCVio/pull/1602) and
[#1609](https://github.com/Verified-zkEVM/VCVio/pull/1609) bound the IND-CPA and
PR-CPA advantages of the seed-expanded K-PKE. Open issue
[#785](https://github.com/Verified-zkEVM/VCVio/issues/785) tracks the
Fujisaki–Okamoto bounds and ML-KEM IND-CCA.

`MLKEM/MLKEM.lean` records the target statement as prose, not as a theorem. The
seeded-on-`rho` hop shapes in `MLKEM/SPRTwoHop/` remain relevant input, because a
reduction needs to construct a real encapsulation key. This gap prevents closing
a concrete ML-KEM unlinkability bound from the two-hop result. The active 1024
SPR/MLWE capstones are conditional, not a KEM reduction.

**7. Uniform projection from a byte vector.** The old one-byte view-tag
hypothesis belonged to scheme-2 `Soundness.lean`, which is gone. It is not
an outstanding requirement of the current scheme-3 proof tree; do not file
the old request without a new consumer and a checked pin-level repro.

**8. Axiom-guard/linter interaction.** The pin notes a known interaction
between the mathlib-standard-set `style.commandStart` warning and multiline
`#guard_msgs in #print axioms`; the current workaround is one-line guard
commands if that linter is enabled. This is a tooling observation, not a
missing crypto API. Recheck only if VCVio or mathlib linter configuration
changes.

## Resolved at the pin

**2. Public `byteEncode_size`.** The pin exports `byteEncode_size` and
`concreteEncoding_byteEncodeDV_size`, and `MLKEM/MLKEM.lean` proves the 160-byte
`v` component from the latter (`size_byteEncodeDV_mlkem1024`). No byte count is
taken from FIPS 203.

**6. Random-oracle imports.** `VCVio.lean` imports
`OracleComp.QueryTracking.RandomOracle.Basic` (line 605) and `DeferredSampling`
(line 616), so both modules are reachable from the root import. Current proofs
import them directly. `ROMUpToBad.lean` is not in this tree, so its custom
uniform-forwarding programmed-RO bridge and residual lemma requests are
historical scheme-2 work, not an active scheme-3 dependency.

**9. KEM anonymity (ANO-CPA / ANO-CCA).** The pin includes VCVio
[#1187](https://github.com/Verified-zkEVM/VCVio/pull/1187), merged 2026-11-24 as
`1f43ff5b4`, which adds the key-revealing ANO interface in
`VCVio/CryptoFoundations/KeyEncapMech/ANO.lean`. That file declares every
upstream ANO name that `KEM/UpstreamANO.lean` uses. Keep the bridge: local
ciphertext-only adversaries embed into the broader key-revealing class by
ignoring the revealed key.

## Last-known upstream status

**10. Programming-oracle identical-until-bad support: core bridge last
verified at the prior pin record.** VCVio has the generic programming-
oracle bridge and collision-bound machinery recorded in the historical
entry. Scheme-2 code instantiated it but restated a private per-step
lemma. Whether a generalized uniform-forwarding variant or symmetric
theorem was subsequently added is not established by this worktree.
Treat those as unverified follow-ups, not current blockers.

## Historical / not currently actionable

The original inventory was written against older VCVio revisions and scheme-2
proofs. In particular, its concrete `unifSpec + hashSpec` up-to-bad application
and first-byte uniformity request were for modules removed from the current
tree. Keep these records only as context for a future consumer; do not present
them as current filing priorities.

The former suggested filing order (small API issues first, then KEM security,
then import/linter issues) is withdrawn. Before proposing any upstream issue,
check the exact upstream source at the revision under discussion, confirm a
live downstream use, and include a minimal failing snippet as required by the
contribution guidance in [`.claude/skills/vcvio/references/contributing.md`](../../../.claude/skills/vcvio/references/contributing.md).

## Recheck at the next pin bump

- Items 1 and 3: whether the tree builds on the upstream instances with the local
  copies removed. Do not remove the copies until that build is green.
- Item 5: whether #1602, #1609 or the work tracked by #785 is in the new pin.
- Item 10: whether upstream has a generalized uniform-forwarding variant or a
  symmetric theorem.

The definitive local list of pin-sensitive code is in
[`vcvio-pin.md`](vcvio-pin.md).
