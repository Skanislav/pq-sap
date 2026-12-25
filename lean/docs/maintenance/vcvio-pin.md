# Tracking the VCVio pin

> Entries below that name `DKSAP`, `DKSAPOracle`, `BlindingROM`, `BlindingEntropy`, `ConstructionA`,
> `Ownership`, `MultiUnlink`, `MultiRecipient`, `Controls`, `Demo`, `Soundness` or `ROMUpToBad` refer to
> modules of the earlier scheme-2 design, which are no longer in this repository (see git history
> before `c8aa14f`). They stay as validation records.

Standing checklist for issue #21 in `improvements.md`. VCVio is young and the
plan's rule is "pin a commit and don't float on main", so a bump is a
deliberate, reviewed act — not something a `lake update` should do behind our
backs.

## The current pin

| | |
|---|---|
| Package | `Verified-zkEVM/VCVio` |
| Revision | `0607939f61b5814eb6d2d74d7f22695e04ad5911` |
| Upstream date | 2026-12-25 (VCVio `main`, "test(GroupModel): a discrete-log relation from four elements of ZMod 3 with no group operation (#1641)") |
| Toolchain | `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`, unchanged by this bump) |
| Validated | 2026-12-25: full `pqbuild` green, no `sorry` or warning in `PqStealth/` |
| Transitive deps | frozen in `lake-manifest.json` (mathlib `fc4f59e5`, PolyFun `3004f89b`, …) |

`lakefile.toml` also sets `autoImplicit = false`, `relaxedAutoImplicit = false`
and `linter.missingDocs = true` package-wide (issue #14), matching VCVio's own
package options.

## Bump procedure

1. **Edit the pin.** Change `rev` in `lean/lakefile.toml`. Leave the comment
   above it in place and update the date it quotes.
2. `lake update VCVio` — refreshes `lake-manifest.json`. Check the diff: a
   VCVio bump usually drags mathlib and the toolchain with it. If
   `lean-toolchain` moves, install the new toolchain first. Check that the `EthLib` entry did not
   move; [`ethlib-pin.md`](ethlib-pin.md) has its own procedure.
3. `lake exe cache get` — mathlib oleans. VCVio itself is **not** in the cache
   and compiles from source; a cold build is hours, not minutes.
4. `lake build` — must be green with no `warning:` or `error:` from
   `PqStealth/`.
5. **The axiom guard re-runs itself.** There is no separate command: the
   `#guard_msgs (whitespace := lax) in #print axioms …` blocks in
   `PqStealth/Axioms.lean` are part of the build, and a changed axiom list or a
   `sorry` anywhere in a headline theorem's dependency cone is a compile error.
   If a guard fails, do not edit the expected list to make it pass until you
   understand which upstream change moved it.
6. **Compare upstream APIs against the status ledger.** See
   [`vcvio-upstream.md`](vcvio-upstream.md) for what remains locally carried,
   what is historical, and what is not verified at this pin. In particular,
   check the ML-KEM security surface. ANO #1187 is included in the pin (merge
   commit `1f43ff5b4`); check its names in `KeyEncapMech/ANO.lean` before
   changing the local bridge.
7. Record the new pin and validation date in the table above and in the bump log.

## Bump log

- **2026-12-25: `17fee88a` → `0607939f`.** `lake update VCVio` moved VCVio only;
  mathlib (`fc4f59e5`), PolyFun (`3004f89b`), EthLib (`d766ac56`) and the
  toolchain did not move. Upstream changes checked against our tree:
  - #1585 standardizes query accounting on charge functions. `IsQueryBoundP` is
    now defined as a charge bound, and its `iff` lemmas keep their statements.
    No proof needed a change: `Hybrid/CCAHybridSim.lean` already rewrites with
    `isQueryBoundP_query_bind_iff`.
  - #1538 makes the native bindings return `Option` when the backend fails.
    `MLKEM/MLKEM.lean` reaches `Extern/MLKEM/FFI.lean` only through
    `Extern.MLKEM.Instance`, and `PqStealth/` calls no binding directly.
  - #1544 (split δ-correctness and the T-transform decryption-error bound),
    #1545 (the T-transform OW-CPA reduction and game hop) and #1546 (the
    T-transform OW-PCVA bound) extend `FujisakiOkamoto`, which `PqStealth/` does
    not use. #1544 redefines `AsymmEncAlg.ExplicitCoins.deltaCorrect` as the
    HHK17 worst case over messages averaged over keys (the old per-message form
    is `deltaCorrectPerMessage`); `active-security/fo-anonymity-lift.md` cites it
    and now says so.

  The only `PqStealth/` file changed is `lean/PqStealth/MLKEM/MLKEM.lean`, in doc
  comments only. Two doc citations into `FujisakiOkamoto/Defs.lean` moved lines.
  No `Axioms.lean` guard moved.
- **2026-12-17: `de1c84d6` → `17fee88a`.** `lake update VCVio` also moved PolyFun
  `7f64d8b2` → `3004f89b`; mathlib (`fc4f59e5`) and the toolchain did not move.
  Upstream API change that touched three files: the second summand of
  `HasQuery.toQueryImpl + f` must now be a `QueryImpl` structure, not a bare
  function. Fixed by wrapping the handler as `⟨fun … ⟩` with an explicit
  `QueryImpl` type ascription in `KEM/KEMAnonymity/` (`anoPreChallengeImpl`,
  `anoPostChallengeImpl`), `KEM/MatchOracle.lean` (`pcoOfDecaps`, now returns a
  `QueryImpl`; `pcaToCcaImpl`), and `Hybrid/HybridRO.lean` (`fixedCombinerImpl`). No
  theorem statement changed and no `Axioms.lean` guard moved.

**Cadence:** once a month, or when upstream announces relevant KEM anonymity
or ML-KEM security work. Treat announcements as a trigger to inspect the exact
revision, not as evidence that the current pin contains the change.

## Upstream status

The current dependency checkout is needed to verify API availability. The
status ledger in [`vcvio-upstream.md`](vcvio-upstream.md) is the authoritative
list of known local workarounds and historical asks. The pin includes ANO #1187
(merge commit `1f43ff5b4`). The local bridge `KEM/UpstreamANO.lean` stays; see
ledger item 9.

## What in our tree is sensitive to a bump

Ordered by how loudly it fails.

- **Every `HasQuery.toQueryImpl + f` handler — `KEM/KEMAnonymity/`, `KEM/MatchOracle.lean`,
  `Hybrid/HybridRO.lean`.** The second summand must be a `QueryImpl` structure (see the bump log
  above). A bump that changes this again fails at these three definitions first.
- **`PqStealth/Axioms.lean` — frozen `#print axioms` guard blocks.** Failing
  loudly is the whole point, but note the *shape* is fragile too: the blocks use
  a 3-line form with `#print axioms` indented onto a continuation line. That is
  structurally incompatible with mathlib's `style.commandStart` linter — with
  `weak.linter.mathlibStandardSet = true` the linter's own warning is captured
  by `#guard_msgs` and turns every block into an error. Verified on this
  toolchain; that is why the lakefile enables `linter.missingDocs` but not the
  mathlib standard set. If a bump turns those linters on by default, reformat
  `Axioms.lean` to one-line commands rather than suppressing the linter.
- **`PqStealth/ROMUpToBad.lean` and `MLKEM/SPRTwoHop/` — the round-4 VCVio reach.**
  `ROMUpToBad` builds on `ProgramLogic/Relational/ProgrammingOracle.lean`
  (`QueryImpl.withProgramming`, `withCachingTrackingPolicy`, the engine
  `tvDist_simulateQ_run_le_probEvent_output_bad`, `relTriple_simulateQ_run'`)
  and re-proves upstream's `private` per-step agreement lemma; its `simp only`
  lists name `withProgramming_apply`, `withCachingTrackingPolicy_apply`,
  `StateT.run_mk`, `QueryImpl.withCaching_apply`. `SPRTwoHop` imports
  `VCVio.ProgramLogic.Tactics` and uses `by_equiv` / `rvcstep swap left` /
  `rvcgen` for the branch reorder — the only tactic-layer use in the tree, so a
  tactic-surface change upstream shows up there first.
- **Three VCVio modules that entered the cone in round 3.**
  `OracleComp/QueryTracking/RandomOracle/Basic.lean` (`OracleSpec.randomOracle`,
  used by `BlindingROM.lean`) and
  `OracleComp/QueryTracking/RandomOracle/DeferredSampling.lean` (+ its import
  `ProbeEps.lean`; `evalDist_bind_const_neverFails`, used by
  `MultiRecipient.lean`). `VCVio.lean` imports both `RandomOracle.Basic` (line 605)
  and `DeferredSampling` (line 616) at `0607939f`. `PqStealth/` also imports them
  directly, so a bump that moves or renames them fails at *import resolution*, not at a lemma
  name. `dksapRomImpl` (and `BlindingROM.romImpl`) mirror VCVio's `PRF.prfIdealQueryImpl` line for line —
  if that handler's shape changes, copy the change across.
- **`PqStealth/Demo.lean` — 8 `#guard_msgs` around `#eval`.** Frozen numeric
  output. Only breaks if `ZMod 23` arithmetic or `Repr` output changes.
- **The pinned `simp only` lists (issue #18).** After the round-2 pass there is
  no bare `simp` left in `PqStealth/`, so every list is explicit and a rename
  upstream is a named-lemma error rather than a silent proof change. The
  exposed ones are the VCVio-internal names: `probOutput_bind_const`,
  `probFailure_of_liftM_PMF`, `probOutput_map_const`, `bind_map_left` in
  `dksap_perfectlyComplete` (`DKSAP.lean`), and `support_bind` /
  `probFailure_bind_eq_zero_iff` / `bind_map_left` in `Controls.lean`.
- **`PqStealth/KEM/SharedSecretHiding.lean` — the `evalDist` normal-form proofs.**
  `evalDist_uniformSample_bind_const`, `evalDist_bind_pull_front`,
  `indCpaGame_eq_evalDist_normalForm`, `evalDist_rorGame_eq_normalForm` reorder
  independent samples underneath `evalDist` using
  `evalDist_bind_bind_swap` / `evalDist_bind_congr'`. These are the deepest
  reach into VCVio's monadic API in the tree; if the `evalDist` API or the
  `OracleComp` bind normal form is reworked upstream, this file is where the
  work is.
- **`PqStealth/MLKEM/MLKEM.lean` — everything that names concrete ML-KEM-1024 internals.**
  The local `DecidableEq` instances duplicate the ones upstream ships at
  `LatticeCrypto/MLKEM/Concrete/Encoding.lean:1080,1084,1088` (VCVio #583) and are
  still carried (ledger item 1); the `Ciphertext` infiniteness
  argument depends on the encoded types staying `ByteArray`; the active 1568-byte
  simulator depends on the FIPS 203 layout VCVio implements.
- **Reduction lemmas that name VCVio hypotheses:**
  `probOutput_bind_bijective_uniform_cross` (`DKSAP.lean`),
  `probOutput_bind_add_right_uniform` (`ConstructionA.lean`),
  `KEMScheme.PerfectlyCorrect ProbCompRuntime.probComp`
  (`perfectlyComplete_ofKEMFull`), `SIS.matrixProblem` (`Ownership.lean`).
- **Known lint findings we do not act on** (they resurface if the linter set
  widens): mathlib's non-default `explicitVarsOfIff` wants `ownership_iff_signing`
  and `ownershipValid_mldsaShort_iff_isSigningKey` to take implicit binders — we
  keep them explicit because both are headline statements cited from `docs/`;
  and `linter.unusedSectionVars` flags `[DecidableEq G]` on the three DKSAP
  soundness theorems in `Soundness.lean`, whose fix would be an `omit`, which the
  tree deliberately does not use.