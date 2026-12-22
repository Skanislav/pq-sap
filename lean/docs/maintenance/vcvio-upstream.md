# VCVio upstream gaps and status

> Status checked against this repository's pinned VCVio revision `17fee88a`
> (2026-12-17; Lean `v4.36.0`), using the pin record and current downstream
> sources. The VCVio package checkout is not present in this worktree, so claims
> about upstream source are limited to those recorded in `vcvio-pin.md` and the
> existing local integration. This is not a claim about VCVio `main` after the
> pin. See [`vcvio-pin.md`](vcvio-pin.md) for the pin and bump procedure.
>
> Names such as `DKSAP`, `BlindingROM`, `MultiUnlink`, `Soundness` and
> `ROMUpToBad` may refer to scheme-2 modules removed from this tree. Those are
> historical records, not active dependencies.

This ledger records last-known and verified claims: work reported merged
upstream, work still carried locally, and historical asks that no longer apply
to the current scheme-3 development.

## Still carried locally at the pin

1. **Concrete ML-KEM `DecidableEq` instances.** The active ML-KEM-1024 adapter
   and retained legacy ML-KEM-768 adapter in `PqStealth/MLKEM/MLKEM.lean` derive
   instances for encoded types. The pin record says the concrete encoding does
   not expose these instances. Remove local copies only after a pin whose API
   supplies them has been checked.

2. **Public `byteEncode_size`.** The local ML-KEM byte-layout argument still
   takes the `v`-component byte count from FIPS 203 because the pin's
   `byteEncode_size` is private. The downstream note identifies this as the
   remaining non-cryptographic assumption in `MLKEM/MLKEM.lean`. Upstream action:
   export this theorem or a public corollary.

3. **Concrete polynomial-ring sampling instances.** `MLKEM/SPRTwoHop/` carries
   `SampleableType` instances for the ML-KEM `Rq` and `Tq` rings and the
   corresponding modulus nonzero instance. No evidence in the current pin
   record says these have moved upstream. Recheck the concrete arithmetic
   module at the next bump.

4. **Decision-MLWE advantage bridge and hybrid probability lemmas.** The
   downstream tree still defines `LearningWithErrors.advantage_eq_boolDistAdvantage`
   and the local `boolDistAdvantage`/uniform-branch helpers in `MLKEM/SPRTwoHop/`,
   `KEM/Games.lean`, and `Foundations/Advantage.lean`. These are reusable framework lemmas;
   no upstream landing is recorded here. Candidate upstream homes remain
   `LatticeCrypto/HardnessAssumptions/LearningWithErrors.lean` and
   `CryptoFoundations/SecExp.lean`.

5. **KEM-level ML-KEM IND-CPA reduction.** `MLKEM/MLKEM.lean` still records the
   elaborating target statement as prose, not a theorem. The pin record says
   the KEM-level reduction is absent; the earlier K-PKE placeholders are not
   a substitute. The missing step is the Fujisaki–Okamoto T-transform. The
   seeded-on-`rho` hop shapes in `MLKEM/SPRTwoHop/` remain relevant input: a
   reduction needs to construct a real encapsulation key. This gap prevents
   closing a concrete ML-KEM unlinkability bound from the two-hop result;
   the active 1024 SPR/MLWE capstones are conditional, not a KEM reduction.

6. **Random-oracle imports and related bridge APIs.** Current proofs directly
   import `OracleComp.QueryTracking.RandomOracle.Basic` and `DeferredSampling`;
   the pin notes these modules are not reached by VCVio's root import.
   `ROMUpToBad.lean` is no longer in this tree, so its custom uniform-forwarding
   programmed-RO bridge and residual lemma requests are historical scheme-2
   work, not an active scheme-3 dependency. Reassess the import graph and any
   need for a public pre-populated-cache programming API at the next bump.

7. **Uniform projection from a byte vector.** The old one-byte view-tag
   hypothesis belonged to scheme-2 `Soundness.lean`, which is gone. It is not
   an outstanding requirement of the current scheme-3 proof tree; do not file
   the old request without a new consumer and a checked pin-level repro.

8. **Axiom-guard/linter interaction.** The pin notes a known interaction
   between the mathlib-standard-set `style.commandStart` warning and multiline
   `#guard_msgs in #print axioms`; the current workaround is one-line guard
   commands if that linter is enabled. This is a tooling observation, not a
   missing crypto API. Recheck only if VCVio or mathlib linter configuration
   changes.

## Last-known upstream status

9. **KEM anonymity (ANO-CPA / ANO-CCA): last verified at `1f43ff5`; current
   pin inclusion unverified.** VCVio issue [#1187](https://github.com/Verified-zkEVM/VCVio/issues/1187)
   was recorded as merged 2026-11-24, adding the key-revealing ANO interface
   in `KeyEncapMech/ANO.lean` at that revision. The current pin is `17fee88a`,
   but the VCVio checkout is absent here and the pin record describes the
   pre-ANO state; it does not establish that #1187 is included at `17fee88a`.
   The local `KEM/UpstreamANO.lean` bridge and import are present, but that is not
   proof of the pinned upstream API. Confirm against the exact pinned source
   before treating this as available. If present, keep the bridge: local
   ciphertext-only adversaries embed into the broader key-revealing class by
   ignoring the revealed key.

10. **Programming-oracle identical-until-bad support: core bridge last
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

Compare the concrete ML-KEM encoding and `Security.lean` for items 1–3 and 5;
check probability lemmas for item 4; check the RandomOracle root/import surface
for item 6; and confirm the ANO API against `KEM/UpstreamANO.lean` for item 9.
Do not remove downstream workarounds until the bumped tree builds with those
uses migrated. The definitive local list of pin-sensitive code is in
[`vcvio-pin.md`](vcvio-pin.md).

